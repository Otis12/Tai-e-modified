package pascal.taie.analysis.pta.core.solver;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.plugin.container.ContainerAccessHandler;
import pascal.taie.analysis.pta.plugin.container.ContainerConfig;
import pascal.taie.analysis.pta.plugin.field.ParameterIndex;
import pascal.taie.analysis.pta.core.cs.CSCallGraph;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.container.HostMap.HostList;
import pascal.taie.analysis.pta.plugin.container.HostMap.HostSet;
import pascal.taie.analysis.pta.plugin.container.HostMap.HostSetFactory;
import pascal.taie.analysis.pta.plugin.reflection.ReflectiveCallEdge;
import pascal.taie.analysis.pta.plugin.taint.TypedTaintFilter;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import static pascal.taie.analysis.pta.plugin.container.ClassAndTypeClassifier.isHashtableClass;
import static pascal.taie.analysis.pta.plugin.container.ClassAndTypeClassifier.isVectorClass;
import static pascal.taie.analysis.pta.plugin.dumper.HostListDumper.dumpHostLists;

public class CutShortcutSolver extends DefaultSolver {

    private static final Logger logger = LogManager.getLogger(CutShortcutSolver.class);

    private ContainerConfig containerConfig;

    private HostSetFactory hostSetFactory;

    private final Set<Var> specialHandledReturnVars = Sets.newSet();

    private final Set<StoreField> ignoredStoreFields = Sets.newSet();

    private final Set<Invoke> recoveredCallSites = Sets.newSet();

    private final Set<JMethod> selectedMethods = Sets.newSet();

    /**
     * Taint-soundness recovery (2026-09-18): the cut/skip machinery below
     * deletes propagation edges (RETURN edges of container-access methods,
     * INSTANCE_STORE edges of innermost setters) and compensates real heap
     * objects through the HostSet channel — but the taint analysis injects
     * *synthetic* objects that never enter the host bookkeeping, so taint
     * riding those edges silently disappeared (jeecg V3 ablation: empty cut
     * list still lost 2 CVEs; ShenYu cutshortcut recall 1/6). The fix keeps
     * the cut for real objects (the speedup) and lazily re-creates the
     * deleted edge as soon as a taint object reaches its source pointer:
     * under-approximation is repaired exactly where it mattered, at taint
     * objects' rarity cost.
     */
    private final MultiMap<CSVar, Pointer> pendingCutReturns = Maps.newMultiMap();

    private record PendingCutStore(CSVar from, CSVar base) {
    }

    private final MultiMap<CSVar, PendingCutStore> pendingCutStores = Maps.newMultiMap();

    /** TEMP-COUNTERS: how often the taint recovery actually fired. */
    private final java.util.concurrent.atomic.AtomicInteger recoveredReturnEdges =
            new java.util.concurrent.atomic.AtomicInteger();
    private final java.util.concurrent.atomic.AtomicInteger recoveredStoreEdges =
            new java.util.concurrent.atomic.AtomicInteger();

    public int recoveredReturnEdgeCount() {
        return recoveredReturnEdges.get();
    }

    public int recoveredStoreEdgeCount() {
        return recoveredStoreEdges.get();
    }

    private static boolean isTaintObj(Obj obj) {
        return obj instanceof MockObj mockObj
                // typed-taint-filter：精确 equals 放宽为描述串前缀匹配
                // （"TaintObj" / "TaintObj[<TAG>]"）；无标签污点下逐字节同官方。
                && TypedTaintFilter.isTaintDescriptor(
                        mockObj.getDescriptor().toString());
    }

    private static boolean containsTaint(PointsToSet pts) {
        for (CSObj csObj : pts) {
            if (isTaintObj(csObj.getObject())) {
                return true;
            }
        }
        return false;
    }

    /**
     * When non-null, RETURN-edge cutting applies ONLY to these caller-visible
     * callees instead of every container-access method. CutShortcut's built-in
     * categorization over-kills on real projects (jeecg: 4 flows left of 25,
     * 2 CVEs lost — legitimate taint passing through fastjson/Map access got
     * cut), so the PM layer drives the cut set from taint-hub attribution.
     */
    private Set<JMethod> presetCutMethods;

    public void presetCutMethods(Set<JMethod> methods) {
        this.presetCutMethods = methods;
    }

    private boolean shouldCutReturnEdge(Invoke callSite, JMethod callee) {
        if (presetCutMethods != null) {
            return presetCutMethods.contains(callee);
        }
        return ContainerAccessHandler.CutReturnEdge(callSite, callee);
    }

    public CutShortcutSolver(AnalysisOptions options, HeapModel heapModel,
                             ContextSelector contextSelector, CSManager csManager) {
        super(options, heapModel, contextSelector, csManager);
        callGraph = new CSCallGraph(csManager);
    }

    // ---------- solver logic starts ----------

    /**
     * Initializes pointer analysis.
     */
    @Override
    protected void initialize() {
        containerConfig = ContainerConfig.config;
        hostSetFactory = new HostSetFactory(containerConfig.getHostIndexer());
        callGraph = new CSCallGraph(getCSManager());
        pointerFlowGraph = new PointerFlowGraph(getCSManager());
        workList = new WorkList();
        reachableMethods = Sets.newSet();
        initializedClasses = Sets.newSet();
        ignoredMethods = Sets.newSet();
        stmtProcessor = new StmtProcessor();
        plugin.onStart();
    }

    /**
     * Processes worklist entries until the worklist is empty.
     */

    @Override
    protected void analyze() {
        while (!workList.isEmpty()) {
                WorkList.Entry entry = workList.pollEntry();
                if (entry instanceof WorkList.PointerEntry pEntry) {
                    Pointer p = pEntry.pointer();
                    PointsToSet pts = pEntry.pointsToSet();
                    PointsToSet diff = propagate(p, pts);
                    if (!diff.isEmpty() && p instanceof CSVar v) {
                        processInstanceStore(v, diff);
                        processInstanceLoad(v, diff);
                        processArrayStore(v, diff);
                        processArrayLoad(v, diff);
                        processCall(v, diff);
                        plugin.onNewPointsToSet(v, diff);
                    }
                }
                else if (entry instanceof WorkList.CallEdgeEntry eEntry) {
                    processCallEdge(eEntry.edge());
                }
                else if (entry instanceof WorkList.SetStmtEntry sEntry) {
                    plugin.onNewSetStatement(sEntry.method(), sEntry.fieldRef(), sEntry.baseIndex(), sEntry.rhsIndex());
                }
                else if (entry instanceof WorkList.GetStmtEntry gEntry) {
                    plugin.onNewGetStatement(gEntry.method(), gEntry.lhsIndex(), gEntry.baseIndex(), gEntry.fieldRef());
                }
                else if (entry instanceof WorkList.HostEntry hEntry) {
                    Pointer p = hEntry.pointer();
                    HostSet diff = processHostEntry(hEntry);
                    if (p instanceof CSVar csVar && !diff.isEmpty()) {
                        plugin.onNewHostEntry(csVar, hEntry.kind(), diff);
                    }
                }
        }
        plugin.onFinish();
    }


    String[] stopSigns = new String[]{"iterator(", "entrySet()", "keySet()", "values()", "Entry(", "Iterator("};

    public boolean needPropagateHost(Pointer source, PointerFlowEdge.Kind kind) {
        if (kind == PointerFlowEdge.Kind.RETURN) {
            CSVar csSource = (CSVar) source;
            Var sourceVar = csSource.getVar();
            JClass container = sourceVar.getMethod().getDeclaringClass();
            String methodString = sourceVar.getMethod().toString();
            if (containerConfig.isRealHostClass(container)) {
                for (String stopSign : stopSigns) {
                    if (methodString.contains(stopSign))
                        return false;
                }
                if (isHashtableClass(container) && (methodString.contains("elements()") || methodString.contains("keys()"))) return false;
                return !isVectorClass(container) || !methodString.contains("elements()");
            }
            return true;
        }
        return true;
    }

    @Override
    public HostSet getEmptyHostSet() {
        return hostSetFactory.make();
    }

    private HostSet processHostEntry(WorkList.HostEntry entry) {
        Pointer pointer = entry.pointer();
        HostSet hostSet = entry.hostSet();
        HostList.Kind kind = entry.kind();
        HostSet diff = pointer.getHostList().addAllDiff(kind, hostSet);
        if (!diff.isEmpty()) {
            pointerFlowGraph.getOutEdgesOf(pointer).forEach(edge -> {
                if (needPropagateHost(edge.getSource(), edge.getKind())) {
                    Pointer target = edge.getTarget();
                    workList.addHostEntry(target, kind, diff);
                }
            });
        }
        return diff;
    }

    public void addIgnoredStoreField(StoreField set) { // 需要跳过的StoreField，位于最内层（你应该知道最内层的含义）的set方法
        ignoredStoreFields.add(set);
    }

    protected void processInstanceStore(CSVar baseVar, PointsToSet pts) {
        Context context = baseVar.getContext();
        Var var = baseVar.getVar();
        CSManager csManager = getCSManager();
        for (StoreField store : var.getStoreFields()) {
            // for StoreFields that are recognized as a setStatement, we skip the process
            if (ignoredStoreFields.contains(store)) {
                // Taint-soundness: remember the skipped store so a taint object
                // reaching the stored value can restore the field edge later.
                Var fromVar0 = store.getRValue();
                if (isConcerned(fromVar0)) {
                    pendingCutStores.put(csManager.getCSVar(context, fromVar0),
                            new PendingCutStore(csManager.getCSVar(context, fromVar0), baseVar));
                }
                continue;
            }
            Var fromVar = store.getRValue();
            if (isConcerned(fromVar)) {
                CSVar from = csManager.getCSVar(context, fromVar);
                pts.forEach(baseObj -> {
                    JField field = store.getFieldRef().resolve();
                    InstanceField instField = csManager.getInstanceField(
                            baseObj, field);
                    addPFGEdge(from, instField, PointerFlowEdge.Kind.INSTANCE_STORE, field.getType()
                    );
                });
            }
        }
    }

    @Override
    public void addPointsTo(Pointer pointer, PointsToSet pts) {
        super.addPointsTo(pointer, pts);
        if (!(pointer instanceof CSVar csVar) || !containsTaint(pts)) {
            return;
        }
        // A taint object arrived at a pointer whose outgoing edges may have
        // been cut for speed — restore them so taint propagates like any
        // real object would have through the uncut analysis.
        if (!pendingCutReturns.get(csVar).isEmpty()) {
            List<Pointer> targets = new ArrayList<>(pendingCutReturns.get(csVar));
            pendingCutReturns.removeAll(csVar);
            recoveredReturnEdges.addAndGet(targets.size());
            logger.info("[taint-recovery] RETURN edges restored at {} ({} targets)",
                    csVar.getVar(), targets.size());
            for (Pointer target : targets) {
                addPFGEdge(csVar, target, PointerFlowEdge.Kind.RETURN);
            }
        }
        if (!pendingCutStores.get(csVar).isEmpty()) {
            CSManager csManager = getCSManager();
            List<PendingCutStore> stores = new ArrayList<>(pendingCutStores.get(csVar));
            pendingCutStores.removeAll(csVar);
            recoveredStoreEdges.addAndGet(stores.size());
            for (PendingCutStore pending : stores) {
                // un-ignore the store so later base-pts arrivals process it,
                // and cover the objects the base already has now.
                StoreField matched = null;
                for (StoreField store : pending.base().getVar().getStoreFields()) {
                    if (ignoredStoreFields.contains(store)
                            && store.getRValue().equals(pending.from().getVar())) {
                        matched = store;
                        break;
                    }
                }
                if (matched == null) {
                    continue;
                }
                ignoredStoreFields.remove(matched);
                processInstanceStore(pending.base(),
                        getPointsToSetOf(csManager.getCSVar(pending.base().getContext(), pending.base().getVar())));
            }
        }
    }

    protected void processInstanceLoad(CSVar baseVar, PointsToSet pts) {
        Context context = baseVar.getContext();
        Var var = baseVar.getVar();
        CSManager csManager = getCSManager();
        for (LoadField load : var.getLoadFields()) {
            Var toVar = load.getLValue();
            JField field = load.getFieldRef().resolveNullable();
            if (isConcerned(toVar) && field != null) {
                CSVar to = csManager.getCSVar(context, toVar);
                pts.forEach(baseObj -> {
                    InstanceField instField = csManager.getInstanceField(
                            baseObj, field);
                    addPFGEdge(instField, to, //toVar.getType(),
                            load.isNonRelay() ? PointerFlowEdge.Kind.NON_RELAY_GET : PointerFlowEdge.Kind.INSTANCE_LOAD);
                });
            }
        }
    }

    public boolean addRecoveredCallSite(Invoke callSite) {
        return recoveredCallSites.add(callSite);
    }

    public boolean isRecoveredCallSite(Invoke callSite) {
        return recoveredCallSites.contains(callSite);
    }

    @Override
    public void processCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (callGraph.addEdge(edge)) {
            if (edge instanceof ReflectiveCallEdge reflEdge) {
                reflEdge.setVirtualArg();
            }
            // process new call edge
            CSMethod csCallee = edge.getCallee();
            addCSMethod(csCallee);
            if (edge.getKind() != CallKind.OTHER &&
                    !isIgnored(csCallee.getMethod())) {
                CSManager csManager = getCSManager();
                Context callerCtx = edge.getCallSite().getContext();
                Invoke callSite = edge.getCallSite().getCallSite();
                Context calleeCtx = csCallee.getContext();
                JMethod callee = csCallee.getMethod();
                InvokeExp invokeExp = callSite.getInvokeExp();
                // pass arguments to parameters
                for (int i = 0; i < invokeExp.getArgCount(); ++i) {
                    Var arg = invokeExp.getArg(i);
                    if (isConcerned(arg)) {
                        Var param = callee.getIR().getParam(i);
                        CSVar argVar = csManager.getCSVar(callerCtx, arg);
                        CSVar paramVar = csManager.getCSVar(calleeCtx, param);
                        addPFGEdge(argVar, paramVar, PointerFlowEdge.Kind.PARAMETER_PASSING);
                    }
                }
                // pass results to LHS variable
                if (!shouldCutReturnEdge(callSite, callee) || recoveredCallSites.contains(callSite)) {
                    Var lhs = callSite.getResult();
                    if (lhs != null && isConcerned(lhs)) {
                        CSVar csLHS = csManager.getCSVar(callerCtx, lhs);
                        for (Var ret : callee.getIR().getReturnVars()) {
                            if (isConcerned(ret)) {
                                if (specialHandledReturnVars.contains(ret)) {
                                    // v4: these are re-routed by FieldAccessHandler's
                                    // in-edge redirection, which excludes NON_RELAY_GET
                                    // edges and only sees edges existing at reroute
                                    // time — record them so a late-arriving taint can
                                    // still restore the direct RETURN edge.
                                    pendingCutReturns.put(
                                            csManager.getCSVar(calleeCtx, ret), csLHS);
                                } else {
                                    CSVar csRet = csManager.getCSVar(calleeCtx, ret);
                                    addPFGEdge(csRet, csLHS, PointerFlowEdge.Kind.RETURN);
                                }
                            }
                        }
                    }
                } else {
                    // Edge deleted for speed; remember it so a taint object
                    // reaching the return var can restore the propagation.
                    Var lhs = callSite.getResult();
                    if (lhs != null && isConcerned(lhs)) {
                        CSVar csLHS = csManager.getCSVar(callerCtx, lhs);
                        for (Var ret : callee.getIR().getReturnVars()) {
                            if (isConcerned(ret)) {
                                CSVar csRet = csManager.getCSVar(calleeCtx, ret);
                                pendingCutReturns.put(csRet, csLHS);
                            }
                        }
                    }
                }
            }
            plugin.onNewCallEdge(edge);
        }
    }

    @Override
    public void addPFGEdge(Pointer source, Pointer target, PointerFlowEdge.Kind kind, Transfer transfer) {
        PointerFlowEdge edge = new PointerFlowEdge(kind, source, target, transfer);
        if (pointerFlowGraph.addDirectEdge(edge)) {
            PointsToSet targetSet = transfer.apply(edge, getPointsToSetOf(source));
            if (!targetSet.isEmpty()) {
                addPointsTo(target, targetSet);
            }
            plugin.onNewPFGEdge(edge);
        }
    }

    public void addSetStmtEntry(JMethod method, FieldRef fieldRef, ParameterIndex baseIndex, ParameterIndex rhsIndex) {
        workList.addSetStmtEntry(method, fieldRef, baseIndex, rhsIndex);
    }

    public void addGetStmtEntry(JMethod method, int lhsIndex, ParameterIndex baseIndex, FieldRef fieldRef) {
        workList.addGetStmtEntry(method, lhsIndex, baseIndex, fieldRef);
    }

    public void addHostEntry(Pointer pointer, HostList.Kind kind, HostSet hostSet) {
        workList.addHostEntry(pointer, kind, hostSet);
    }

    public void addSpecialHandledRetVar(Var ret) {
        specialHandledReturnVars.add(ret);
    }

    public void addSelectedMethod(JMethod method) {
        selectedMethods.add(method);
    }

    public Set<JMethod> getInvolvedMethods() {
        return selectedMethods;
    }

}
