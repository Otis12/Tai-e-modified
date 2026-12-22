/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.pta.plugin.taint;

import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.plugin.util.KeyFieldCells;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.MultiMapCollector;
import pascal.taie.util.collection.Pair;
import pascal.taie.util.collection.Sets;

import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * Handles sinks in taint analysis.
 */
public class SinkHandler extends Handler {

    private List<Sink> sinks;
    private List<PhantomSink> phantomSinks;

    /**
     * typed-taint-filter 开关（默认关）：关时 sink 端类型过滤整体旁路
     * （即使 sink 条目带 taint-type）= 官方行为面。见 TypedTaintFilter。
     */
    private final boolean typedTaintFilter;

    /**
     * provenance-sink-filter（2026-11-12，默认关）：非 null 时对每条
     * (taint, sink) 流做链语义过滤——链不含 sink 相关签名即抑制（只在
     * 本收集点过滤，传播面零改动）。null = 关 = 官方行为面。见
     * SinkFilterPlugin。
     */
    private final SinkFilterPlugin provenanceSinkFilter;

    public SinkHandler(HandlerContext context) {
        super(context);
        sinks = context.config().sinks();
        phantomSinks = context.config().phantomSinks();
        typedTaintFilter = TypedTaintFilter.enabled(solver.getOptions());
        provenanceSinkFilter = SinkFilterPlugin.fromOptions(solver.getOptions());
    }


    public void setSinks(List<Sink> sinks){
        this.sinks = sinks;
    }

    public Set<TaintFlow> addTaintFlow(){
        Set<TaintFlow> taintFlows = new HashSet<>();
        PointerAnalysisResult result = solver.getResult();
        List<JClass> classList = World.get().getClassHierarchy().applicationClasses().toList();
        for(PhantomSink phantomSink: phantomSinks){
            MockJMethod mockJMethod = phantomSink.method();
            IndexRef indexRef = phantomSink.indexRef();

            Invoke invoke = mockJMethod.getInvoke();
            Sink sink = new Sink(mockJMethod,indexRef);
            SinkPoint sinkPoint = new SinkPoint(invoke, indexRef, sink);
            Var var = InvokeUtils.getVar(invoke,indexRef.index());
            Set<Obj> objs = csManager.getCSVarsOf(var)
                    .stream()
                    .flatMap(Pointer::objects)
                    .map(CSObj::getObject)
                    .collect(Collectors.toUnmodifiableSet());
            taintFlows.addAll(objs.stream()
                    .filter(manager::isTaint)
                    .filter(obj -> passesProvenance(sink, obj))
                    .map(manager::getSourcePoint)
                    .map(sourcePoint -> new TaintFlow(sourcePoint, sinkPoint))
                    .collect(Collectors.toSet()));

//            if(index < invoke.getInvokeExp().getArgCount()){
//
//            }
//            else{
//                System.out.println("PhantomSink:" + " wrong index!\n" + "< " + mockJMethod.toString() + ">" + " index:" + index);
//            }
        }
//        for(JClass jClass: classList){
//            if(jClass.isPhantom()){
//                continue;
//            }
//            for(JMethod jMethod: jClass.getDeclaredMethods()){
//                if(jMethod.isAbstract()){
//                    continue;
//                }
//                IR methodIR = jMethod.getIR();
//                List<Stmt> stmts = methodIR.getStmts();
//                stmts.parallelStream().forEach(stmt -> {
//                    if (stmt instanceof Invoke il) {
//                        if (il.getInvokeExp()  instanceof InvokeDynamic)
//                            return;
//                        MockJMethod mockJMethod = new MockJMethod(il.getInvokeExp().getMethodRef(),new HashSet<>());
//                        String stmtMethodSignature = il.getInvokeExp().getMethodRef().getSubsignature().toString();
//                        for(Pair<Object,Object> pair : phantomSinks){
//                            String methodSig = pair.first().toString();
//                            int index = Integer.parseInt(pair.second().toString());
//                            if(methodSig.contains(stmtMethodSignature)){
//                                Sink sink = new Sink(mockJMethod,new IndexRef(IndexRef.Kind.VAR,index,null));
//                                SinkPoint sinkPoint = new SinkPoint(il, new IndexRef(IndexRef.Kind.VAR,index,null), sink);
//                                if(index < il.getInvokeExp().getArgCount()){
//                                    Var var = il.getInvokeExp().getArg(index);
////                                        TaintManager taintManager = new TaintManager(solver.getHeapModel()) ;
////                                        taintManager.isTaint(var);
//                                    Set<Obj> objs = csManager.getCSVarsOf(var)
//                                            .stream()
//                                            .flatMap(Pointer::objects)
//                                            .map(CSObj::getObject)
//                                            .collect(Collectors.toUnmodifiableSet());
//                                    taintFlows.addAll(objs.stream()
//                                            .filter(manager::isTaint)
//                                            .map(manager::getSourcePoint)
//                                            .map(sourcePoint -> new TaintFlow(sourcePoint, sinkPoint))
//                                            .collect(Collectors.toSet()));
//                                }
//                                else{
//                                    System.out.println("PhantomSink:" + " wrong index!\n" + methodSig + " index:" + index);
//                                }
//                            }
//                        }
//
//                    }
//                });
//            }
//        }
        return taintFlows;
    }

    /**
     * Optional per-sink modeling filters (default off): the sink argument's
     * static type must be a subtype of {@code valueType}, and/or the call
     * site's container must be application code.
     */
    private boolean passesSiteFilters(Invoke sinkCall, Type valueType,
                                      boolean appContainerOnly, int index) {
        if (valueType == null && !appContainerOnly) {
            return true;
        }
        if (appContainerOnly) {
            JMethod container = sinkCall.getContainer();
            if (container == null || !container.isApplication()) {
                return false;
            }
        }
        if (valueType != null) {
            Var arg = InvokeUtils.getVar(sinkCall, index);
            if (arg == null || !World.get().getTypeSystem().isSubtype(valueType, arg.getType())) {
                return false;
            }
        }
        return true;
    }

    public Set<TaintFlow> collectTaintFlows() {
        PointerAnalysisResult result = solver.getResult();
        Set<TaintFlow> taintFlows = Sets.newOrderedSet();
        for (Sink sink : sinks) {
            result.getCallGraph()
                    .edgesInTo(sink.method())
                    // TODO: handle other call edges
                    .filter(e -> e.getKind() != CallKind.OTHER)
                    .map(Edge::getCallSite)
                    .map(sinkCall -> collectTaintFlows(sinkCall, sink))
                    .forEach(taintFlows::addAll);
        }
        if (callSiteMode) {
            MultiMap<JMethod, Sink> sinkMap = sinks.stream()
                    .collect(MultiMapCollector.get(Sink::method, s -> s));
            // scan all reachable call sites to search sink calls
            result.getCallGraph()
                    .reachableMethods()
                    .flatMap(m -> m.getIR().invokes(false))
                    .forEach(callSite -> {
                        JMethod callee = callSite.getMethodRef().resolveNullable();
                        if (callee != null) {
                            for (Sink sink : sinkMap.get(callee)) {
                                taintFlows.addAll(collectTaintFlows(callSite, sink));
                            }
                        }
                    });
        }
        taintFlows.addAll(addTaintFlow());
        return taintFlows;
    }

    private Set<TaintFlow> collectTaintFlows(
            Invoke sinkCall, Sink sink) {
        IndexRef indexRef = sink.indexRef();
        if (!passesSiteFilters(sinkCall, sink.valueType(), sink.appContainerOnly(), indexRef.index())) {
            return Set.of();
        }
        Var arg = InvokeUtils.getVar(sinkCall, indexRef.index());
        SinkPoint sinkPoint = new SinkPoint(sinkCall, indexRef, sink);
        // obtain objects to check for different IndexRef.Kind
        Set<Obj> objs = switch (indexRef.kind()) {
            case VAR -> {
                Set<Obj> direct = new HashSet<>();
                boolean containerArg = isContainerTypedVar(arg);
                csManager.getCSVarsOf(arg).stream()
                        .flatMap(Pointer::objects)
                        .forEach(cso -> {
                            direct.add(cso.getObject());
                            if (containerArg) {
                                direct.addAll(KeyFieldCells.getContainerElementTaints(solver, cso));
                            }
                        });
                yield direct;
            }
            case ARRAY, ELEMENT -> {
                Set<Obj> elemObjs = new HashSet<>();
                csManager.getCSVarsOf(arg).stream()
                        .flatMap(Pointer::objects)
                        .forEach(cso -> {
                            csManager.getArrayIndex(cso).objects()
                                    .map(CSObj::getObject)
                                    .forEach(elemObjs::add);
                            if (indexRef.kind() == IndexRef.Kind.ELEMENT) {
                                elemObjs.addAll(KeyFieldCells.getContainerElementTaints(solver, cso));
                            }
                        });
                yield elemObjs;
            }
            case FIELD -> csManager.getCSVarsOf(arg)
                    .stream()
                    .flatMap(Pointer::objects)
                    .map(o -> csManager.getInstanceField(o, indexRef.field()))
                    .flatMap(InstanceField::objects)
                    .map(CSObj::getObject)
                    .collect(Collectors.toUnmodifiableSet());
        };
        return objs.stream()
                .filter(manager::isTaint)
                .filter(obj -> passesTaintType(sink, obj))
                .filter(obj -> passesProvenance(sink, obj))
                .peek(obj -> TaintProvenanceDebug.logSink(sinkCall, sink, obj))
                .map(manager::getSourcePoint)
                .map(sourcePoint -> new TaintFlow(sourcePoint, sinkPoint))
                .collect(Collectors.toSet());
    }

    private boolean isContainerTypedVar(Var arg) {
        if (arg == null || arg.getType() == null) {
            return false;
        }
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass clz = hierarchy.getClass(arg.getType().getName());
        if (clz == null) {
            return false;
        }
        JClass col = hierarchy.getClass("java.util.Collection");
        JClass map = hierarchy.getClass("java.util.Map");
        JClass iter = hierarchy.getClass("java.lang.Iterable");
        return (col != null && hierarchy.isSubclass(col, clz))
                || (map != null && hierarchy.isSubclass(map, clz))
                || (iter != null && hierarchy.isSubclass(iter, clz));
    }

    /**
     * typed-taint-filter（2026-11-12）sink 端类型过滤：开关关 / sink 未声明
     * taint-type = 全通过（官方行为）；开关开且 sink 声明 taint-type 时，
     * 只放行 description 标签在接受集内的 TaintObj（严格语义：无标签污点
     * 不通过 typed sink）。见 TypedTaintFilter。
     */
    private boolean passesTaintType(Sink sink, Obj obj) {
        if (sink.taintTypes() == null || !typedTaintFilter) {
            return true;
        }
        boolean passes = TypedTaintFilter.passes(obj, sink.taintTypes());
        if (!passes) {
            TypedTaintFilter.logDrop(sink.method().toString(), obj,
                    TypedTaintFilter.taintTagOf(obj), sink.taintTypes());
        }
        return passes;
    }

    /**
     * provenance-sink-filter（2026-11-12）sink 端链过滤：null = 关 = 全通过
     * （官方行为）；开时链中不含 sink 相关签名的污点流被抑制（判定依据 =
     * 方法名域语义规则，fail-safe：无规则命中的 sink 全通过）。见
     * SinkFilterPlugin。
     */
    private boolean passesProvenance(Sink sink, Obj obj) {
        if (provenanceSinkFilter == null) {
            return true;
        }
        return provenanceSinkFilter.passes(obj, sink, sink.method().getSignature());
    }

    /**
     * @return the sink-side provenance filter bound at construction
     * ({@code null} = switch off), exposed so {@link TaintAnalysis} can dump
     * its suppressed/passed accounting together with the chain statistics.
     */
    public SinkFilterPlugin getProvenanceSinkFilter() {
        return provenanceSinkFilter;
    }
}
