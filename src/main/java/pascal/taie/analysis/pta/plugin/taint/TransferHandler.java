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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.plugin.util.KeyFieldCells;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Handles taint transfers in taint analysis.
 */
public class TransferHandler extends OnFlyHandler {

    public static final Logger logger = LogManager.getLogger(TransferHandler.class);

    public final Context emptyContext;

    /**
     * Map from method (which causes taint transfer) to set of relevant
     * {@link TaintTransfer}.
     */
    public final MultiMap<JMethod, TaintTransfer> transfers = Maps.newMultiMap();

    public final Map<Type, Transfer> transferFunctions = Maps.newHybridMap();

    public enum Kind {
        VAR_TO_ARRAY, VAR_TO_FIELD, ARRAY_TO_VAR, FIELD_TO_VAR,
        /**
         * key-aware cell read: for each object o in the base variable's
         * pts, deliver from the per-(o, literal key) cell instead of the
         * base variable itself ({@code key-aware-transfer}, default off).
         */
        CELL_TO_VAR
    }

    /**
     * @param cellKey literal key of the cell to read; only set for
     *                {@link Kind#CELL_TO_VAR}, {@code null} otherwise.
     */
    public record TransferInfo(Kind kind, Var var, TaintTransfer transfer,
                               String cellKey) {
    }

    public final MultiMap<Var, TransferInfo> transferInfos = Maps.newMultiMap();

    /**
     * Map from a method to {@link Invoke} statements in the method
     * which matches any transfer method.
     * This map matters only when call-site mode is enabled.
     */
    public final MultiMap<JMethod, Invoke> callSiteTransfers = Maps.newMultiMap();

    /**
     * Option key for transfer call-site ignition (probe switch, default off).
     */
    public static final String IGNITION_OPTION = "transfer-callsite-ignition";

    /**
     * Whether transfer call-site ignition is enabled.
     * <p>
     * When a callee's body is skipped by the solver (ignored, e.g., after
     * 摘体 via {@code ignored-methods-file}), the propagation that used to
     * run inside that body disappears. If the taint config registers a
     * transfer for the signature, this switch lets the handler deliver the
     * transfer directly at call sites, bypassing the call-edge dependency:
     * <ul>
     *     <li>edge level: on a call edge to an ignored callee, also fire the
     *     transfers registered on the call site's <em>declared</em> signature
     *     (bridges interface-declared rules like {@code Map.get} whose
     *     dispatch target {@code HashMap.get} is the ignored one);</li>
     *     <li>call-site level: for call sites whose declared callee is both
     *     transfer-registered and ignored, fire at the moment the container
     *     becomes reachable, even if no call edge is ever created (e.g.,
     *     receivers holding only taint objects dispatch to nothing).</li>
     * </ul>
     * Default off = byte-identical with the official jar.
     */
    public final boolean callsiteIgnition;

    /**
     * Call sites whose declared resolved callee is both transfer-registered
     * and body-skipped. Matters only when {@link #callsiteIgnition} is on.
     */
    public final MultiMap<JMethod, Invoke> ignitionCallSites = Maps.newMultiMap();

    /**
     * Option key for the selective ignition whitelist file (probe, default
     * absent = blanket ignition over every registered signature).
     * <p>
     * Value = path to a yml file ({@code methods:} / {@code methods-scoped:} /
     * {@code containers:} sections, see
     * {@link PointerAnalysis#loadIgnitionWhitelistFile}). When the file loads
     * at least one resolvable signature, ignition (both edge-level and
     * call-site-level) fires <em>only</em> transfers whose registered
     * signature is whitelisted ({@code methods-scoped:} entries only at call
     * sites inside the listed {@code containers:}); every other registered
     * transfer keeps its pre-ignition firing face (edge-resolved lookups are
     * untouched). Blanket arms (no option / unreadable file / zero resolvable
     * signatures) keep the all-signatures behavior of the ignition probe jars.
     */
    public static final String IGNITION_FILE_OPTION = "transfer-ignition-file";

    /**
     * Selective ignition policy; {@link PointerAnalysis.IgnitionWhitelist#BLANKET}
     * = ignite every registered signature.
     */
    public final PointerAnalysis.IgnitionWhitelist ignitionWhitelist;

    /**
     * Dedup set for the ignition accounting log (one line per event shape).
     */
    private final Set<String> ignitionLogged = Sets.newHybridSet();

    /**
     * scoped transfer（de-st 轮, 2026-11-16）：带条目级调用点作用域
     * （{@code callsites} 白名单 / {@code exclude-callsites} 黑名单，
     * caller 签名集，与 CallSource 的 callsites 键同型）的注册条目数。
     * 0 = 机制不在场 = 每条 transfer 全局点火（官方行为，逐字节不变）。
     */
    private final long scopedTransfers;

    /**
     * 语句级作用域开关（粒度四件套④, 2026-11-16，{@code transfer-stmt-scope}，
     * 缺省关）：开时条目的 {@code callsite-stmts} / {@code exclude-callsite-stmts}
     * 键在容器级判定之后按语句求值（(method, stmt/callsite) 作用域）；
     * 关时两组键整体惰性（解析在场、求值跳过 = de-st dcd933e8 面逐字节同，
     * 即使配置带键）。
     */
    public static final String STMT_SCOPE_OPTION = "transfer-stmt-scope";

    public final boolean stmtScopeEnabled;

    /**
     * Dedup set for the scoped-transfer accounting log
     * (one line per entry x skipped call site shape).
     */
    private final Set<String> scopedSkipLogged = Sets.newHybridSet();

    private final AtomicLong scopedSkips = new AtomicLong();

    /**
     * Option key for key-aware taint transfer delivery (probe switch,
     * default off).
     */
    public static final String KEY_AWARE_OPTION = KeyFieldCells.KEY_AWARE_OPTION;

    /**
     * Whether BASE-&gt;RESULT transfers fire key-aware on literal-key
     * Map.get sites: instead of delivering from the base variable (which
     * paints the result with <em>every</em> taint the container object
     * carries, regardless of which key was requested), the delivery reads
     * the per-(object, key) cell wired by
     * {@code org.fudan.secsys.plugins.ContainerKeyFieldPlugin}. Only taint
     * put under the <em>matching</em> key reaches the result — the taint
     * channel aligns with the pointer channel's per-key separation
     * (容器型 FP 载体②, 2026-11-11).
     * <p>
     * Requires {@code synthetic-key-fields} (the cell wiring); when that is
     * off the cells are empty and the switch stays dormant (default
     * delivery preserved, one warn line at startup).
     */
    public final boolean keyAwareTransfer;

    /**
     * When {@code synthetic-fine-cells} (FineCellsPlugin) is active, suppress
     * coarse whole-container {@code Map.put(k,v)->base} and
     * {@code Map.get(k) base->result} transfer rules in application methods so
     * they do not bypass key-sensitive container isolation.
     */
    public final boolean fineCellsSuppressMap;

    private final JClass mapClass;

    private final JClass collectionClass;

    private final JClass iterableClass;

    private final AtomicLong fineCellsMapSkips = new AtomicLong();

    private final ClassHierarchy hierarchy;

    private final TypeSystem typeSystem;

    private final AtomicLong keyAwareFired = new AtomicLong();

    /**
     * Dedup set for the key-aware accounting log (one line per
     * call site x key).
     */
    private final Set<String> keyAwareLogged = Sets.newHybridSet();

    /**
     * typed-taint-filter 开关（默认关）：开时换型 transfer（getTransferFunction
     * 的类型改写路径）重制 taint 时保留源条目的类型标签——标签经 SourcePoint
     * → Source 读回；关时恒传 null = 官方对象身份。
     */
    public final boolean typedTaintFilter;

    /**
     * Whether enable taint back propagation to handle aliases about
     * tainted mutable objects, e.g., char[].
     */
    public final boolean enableBackPropagate = true;

    /**
     * Cache statements generated for back propagation.
     */
    public final Map<Var, List<Stmt>> backPropStmts = Maps.newMap();

    /**
     * Counter for generating temporary variables.
     */
    public int counter = 0;

    public TransferHandler(HandlerContext context) {
        super(context);
        emptyContext = solver.getContextSelector().getEmptyContext();
        context.config().transfers()
                .forEach(t -> this.transfers.put(t.method(), t));
        this.hierarchy = World.get().getClassHierarchy();
        this.typeSystem = solver.getTypeSystem();
        // typed-taint-filter 开关（默认关）：关时换型 transfer 重制的 taint
        // 恒走官方无标签形态（TAINT_DESC 身份逐字节同官方）。见 TypedTaintFilter。
        this.typedTaintFilter = TypedTaintFilter.enabled(solver.getOptions());
        // Defensive parse: the option may arrive as Boolean (yml default) or
        // String (detector string), depending on the option parser path.
        Object flag = solver.getOptions().has(IGNITION_OPTION)
                ? solver.getOptions().get(IGNITION_OPTION) : null;
        this.callsiteIgnition = flag != null
                && Boolean.parseBoolean(String.valueOf(flag));
        Object fileFlag = solver.getOptions().has(IGNITION_FILE_OPTION)
                ? solver.getOptions().get(IGNITION_FILE_OPTION) : null;
        String ignitionFile = fileFlag == null
                ? null : String.valueOf(fileFlag);
        PointerAnalysis.IgnitionWhitelist whitelist =
                PointerAnalysis.IgnitionWhitelist.BLANKET;
        if (callsiteIgnition && ignitionFile != null
                && !ignitionFile.isBlank()) {
            whitelist = PointerAnalysis.loadIgnitionWhitelistFile(ignitionFile);
            if (whitelist.isBlanket()) {
                logger.warn("[transfer-ignition] whitelist file '{}' loaded "
                        + "0 resolvable signatures - falling back to blanket "
                        + "ignition", ignitionFile);
            } else {
                logger.info("[transfer-ignition] selective mode: {} global + "
                        + "{} container-scoped signatures (of {} registered)",
                        whitelist.global().size(),
                        whitelist.scoped().size(), transfers.size());
            }
        }
        this.ignitionWhitelist = whitelist;
        if (callsiteIgnition) {
            logger.info("[transfer-ignition] enabled: transfers on "
                    + "body-skipped callees fire at call sites "
                    + "({} registered signatures)", transfers.size());
        }
        // key-aware delivery (default off = official base-variable
        // delivery, byte-identical behavior face). Same defensive parse as
        // the ignition switch.
        Object awareFlag = solver.getOptions().has(KEY_AWARE_OPTION)
                ? solver.getOptions().get(KEY_AWARE_OPTION) : null;
        boolean awareRequested = awareFlag != null
                && Boolean.parseBoolean(String.valueOf(awareFlag));
        boolean awareEnabled = false;
        if (awareRequested) {
            // The delivery reads cells wired by ContainerKeyFieldPlugin
            // (synthetic-key-fields). Same dormant-parse semantics as the
            // plugin: absent/null/"false" = off. Without the plugin the
            // cells carry nothing, so honor the request only when the
            // wiring is active — otherwise stay on the default channel
            // (召回零损 guard; the mismatch is logged for forensics).
            Object kfFlag = solver.getOptions().has(KeyFieldCells.OPTION_KEY)
                    ? solver.getOptions().get(KeyFieldCells.OPTION_KEY) : null;
            boolean kfOn = kfFlag != null
                    && !"false".equalsIgnoreCase(String.valueOf(kfFlag));
            if (kfOn) {
                awareEnabled = true;
                logger.info("[key-aware-transfer] enabled: BASE->RESULT "
                        + "transfers on literal-key Map.get sites deliver "
                        + "from the per-(object,key) cell instead of the "
                        + "base variable");
            } else {
                logger.warn("[key-aware-transfer] requested but {} is off "
                        + "- cells are not wired, staying on the default "
                        + "base-variable delivery", KeyFieldCells.OPTION_KEY);
            }
        }
        this.keyAwareTransfer = awareEnabled;
        Object fcFlag = solver.getOptions().has("synthetic-fine-cells")
                ? solver.getOptions().get("synthetic-fine-cells") : null;
        this.fineCellsSuppressMap = fcFlag != null
                && !"false".equalsIgnoreCase(String.valueOf(fcFlag).trim())
                && !String.valueOf(fcFlag).trim().isEmpty();
        this.mapClass = this.fineCellsSuppressMap ? hierarchy.getClass("java.util.Map") : null;
        this.collectionClass = this.fineCellsSuppressMap ? hierarchy.getClass("java.util.Collection") : null;
        this.iterableClass = this.fineCellsSuppressMap ? hierarchy.getClass("java.lang.Iterable") : null;
        if (this.fineCellsSuppressMap) {
            logger.info("[transfer-fine-cells] synthetic-fine-cells on: suppressing coarse Map/Collection write transfers in app methods");
        }
        // 语句级作用域开关（粒度四件套④，默认关 = 语句级键惰性）。防御式
        // 解析（r3 教训：选项可能 Boolean 或 String；has() 先于 get()——
        // 旧 jar 的 tai-e-analyses.yml 未登记本键时 get 抛 ConfigException）。
        Object stmtFlag = solver.getOptions().has(STMT_SCOPE_OPTION)
                ? solver.getOptions().get(STMT_SCOPE_OPTION) : null;
        this.stmtScopeEnabled = stmtFlag != null
                && Boolean.parseBoolean(String.valueOf(stmtFlag));
        // scoped transfer 记账：仅当条目带作用域键时才在日志面出场
        // （机制缺省零输出，taie.log 与机制关面逐字节可比）。语句级条目
        // 只在开关开时计入计数（关面 = 配置带键也不在日志面出场）。
        this.scopedTransfers = context.config().transfers().stream()
                .filter(t -> t.callsites() != null || t.excludeCallsites() != null
                        || (stmtScopeEnabled
                        && (t.callsiteStmts() != null
                        || t.excludeCallsiteStmts() != null)))
                .count();
        if (scopedTransfers > 0) {
            logger.info("[scoped-transfer] {} scoped transfer entries "
                            + "(of {} registered) - whitelist/blacklist caller "
                            + "scopes active{}", scopedTransfers, transfers.size(),
                    stmtScopeEnabled ? " + statement-level scopes" : "");
        }
    }

    public void processTransfer(Context context, Invoke callSite, TaintTransfer transfer) {
        // scoped transfer：条目级调用点作用域单点求值——四条点火路径
        // (call edge / call-site-mode / ignition-edge / ignition-callsite)
        // 全部汇于本方法，此处一票否决即全覆盖。无作用域条目恒放行
        // （两次 null 比较，官方路径零行为差）。语句级键随
        // transfer-stmt-scope 开关求值（关 = 惰性 = dcd933e8 面）。
        if (!transfer.matchesCallSite(callSite, stmtScopeEnabled)) {
            scopedSkips.incrementAndGet();
            logScopedSkip(callSite, transfer);
            return;
        }
        if (keyAwareTransfer && tryKeyAwareDelivery(context, callSite, transfer)) {
            return; // key-aware cell delivery replaced the default one
        }
        if (fineCellsSuppressMap && isCoarseMapTransferReplacedByFineCells(callSite, transfer)) {
            fineCellsMapSkips.incrementAndGet();
            return; // FineCellsPlugin handles Map put/get per-(obj, key) and tainted-Map receiver reads
        }
        IndexRef from = transfer.from();
        IndexRef to = transfer.to();
        Var toVar = InvokeUtils.getVar(callSite, to.index());
        if (toVar == null) {
            return;
        }
        Var fromVar = InvokeUtils.getVar(callSite, from.index());
        // handle null when the index is out of bounds
        if (fromVar == null) {
            logger.debug("Transfer rule mismatch: callSite={}, " +
                    "transfer.from.index={}, argCount={}", 
                    callSite, from.index(), callSite.getInvokeExp().getArgCount());
            return;
        }
        CSVar csFrom = csManager.getCSVar(context, fromVar);
        CSVar csTo = csManager.getCSVar(context, toVar);
        logDirectTransfer(callSite, transfer, csFrom, csTo);
        if (from.kind() == IndexRef.Kind.VAR) { // Var -> Var/Array/Field
            Kind kind = switch (to.kind()) {
                case VAR -> {
                    Transfer tf = getTransferFunction(transfer.type());
                    solver.addPFGEdge(
                            new TaintTransferEdge(csFrom, csTo, transfer, callSite),
                            tf);
                    // Java varargs / reference-array parameters (e.g., foo(Object...))
                    // store tainted arguments in the array element slot arr[*] via aastore
                    // rather than tainting the array reference itself; read arr[*] too.
                    if (fromVar.getType() instanceof ArrayType arrType
                            && !(arrType.elementType() instanceof PrimitiveType)) {
                        TransferInfo arrInfo = new TransferInfo(
                                Kind.ARRAY_TO_VAR, toVar, transfer, null);
                        transferInfos.put(fromVar, arrInfo);
                        transferTaint(solver.getPointsToSetOf(csFrom), context, arrInfo);
                    }
                    // When FineCells replaces coarse Map/Collection writes, external
                    // container-consuming transfers (e.g., ProcessBuilder.<init>(List),
                    // String.join(sep, Iterable)) read per-instance container elements.
                    if (fineCellsSuppressMap
                            && !isMapOrCollectionMethod(transfer.method())
                            && mayHoldContainerVar(fromVar)) {
                        KeyFieldCells.registerContainerConsumer(solver, csFrom, csTo, tf);
                    }
                    yield null;
                }
                // ELEMENT reuses the array mechanics: the transfer writes into
                // the per-object pseudo element node (array index) of every
                // object in pts(toVar), regardless of whether that object is
                // an array or a container (content-level transfer).
                case ARRAY, ELEMENT -> Kind.VAR_TO_ARRAY;
                case FIELD -> Kind.VAR_TO_FIELD;
            };
            if (kind != null) {
                TransferInfo info = new TransferInfo(kind, fromVar, transfer, null);
                transferInfos.put(toVar, info);
                transferTaint(solver.getPointsToSetOf(csTo), context, info);
            }
        } else if (to.kind() == IndexRef.Kind.VAR) { // Array/Field -> Var
            Kind kind = switch (from.kind()) {
                // ELEMENT read: taints in the pseudo element node (array
                // index) of every object in pts(fromVar) flow to the result
                // variable — container content semantics.
                case ARRAY, ELEMENT -> Kind.ARRAY_TO_VAR;
                case FIELD -> Kind.FIELD_TO_VAR;
                default -> throw new AnalysisException(); // unreachable
            };
            TransferInfo info = new TransferInfo(kind, toVar, transfer, null);
            transferInfos.put(fromVar, info);
            transferTaint(solver.getPointsToSetOf(csFrom), context, info);
            if (fineCellsSuppressMap
                    && from.kind() == IndexRef.Kind.ELEMENT
                    && !isMapOrCollectionMethod(transfer.method())) {
                KeyFieldCells.registerContainerConsumer(
                        solver, csFrom, csTo, getTransferFunction(transfer.type()));
            }
        } else { // ignore other cases
            logger.warn("TaintTransfer {} -> {} (in {}) is not supported",
                    transfer, from.kind(), to.kind());
        }

        // If the taint is transferred to base or argument, it means
        // that the objects pointed to by "to" were mutated
        // by the invocation. For such cases, we need to propagate the
        // taint to the pointers aliased with "to". The pointers
        // whose objects come from "to" will be naturally handled by
        // pointer analysis, and we just need to specially handle the
        // pointers whose objects flow to "to", i.e., back propagation.
        if (enableBackPropagate
                && to.index() != InvokeUtils.RESULT
                && to.kind() == IndexRef.Kind.VAR
                && !(to.index() == InvokeUtils.BASE
                && transfer.method().isConstructor())) {
            backPropagateTaint(toVar, context);
        }
    }

    /**
     * Key-aware delivery ({@code key-aware-transfer}, default off).
     * <p>
     * Intercepts exactly the whole-object delivery shape —
     * {@code from = BASE (VAR), to = RESULT (VAR)} — on call sites that
     * ContainerKeyFieldPlugin has taken over (literal-key Map.get; the
     * predicate is single-sourced in {@link KeyFieldCells#literalMapGetKey},
     * so the two channels can never disagree about a site). On such sites
     * the taint no longer flows from the base variable (which smears every
     * taint the container object carries onto the result regardless of the
     * requested key); instead each object o in the base's pts contributes
     * its per-(o, key) cell as the source — only taint put under the
     * matching key reaches the result.
     * <p>
     * Wiring mirrors the FIELD_TO_VAR mechanics: the info hangs off the
     * base variable so {@link #onNewPointsToSet} wires each newly
     * discovered (o, key) cell incrementally — the call-site ignition
     * moment may see an empty base pts and must not miss later objects.
     *
     * @return true when this call site is key-aware and the default
     * delivery must be skipped; false = fall through unchanged.
     */
    private boolean isCoarseMapTransferReplacedByFineCells(Invoke callSite, TaintTransfer transfer) {
        if (!KeyFieldCells.hasContainerBridge(solver)) {
            return false;
        }
        if (!callSite.getContainer().getDeclaringClass().isApplication()) {
            return false;
        }
        JMethod m = transfer.method();
        JClass decl = m.getDeclaringClass();
        String name = m.getName();
        IndexRef to = transfer.to();
        boolean targetsBase = (to.kind() == IndexRef.Kind.VAR || to.kind() == IndexRef.Kind.ELEMENT)
                && to.index() == InvokeUtils.BASE;
        if (!targetsBase) {
            return false;
        }
        // Suppress coarse Map writes (-> base / base[*]) in app methods so normal Maps stay key-isolated
        // (FineCellsPlugin handles per-(obj, key) put/putAll/copy; world-boundary Map.get reads remain sound).
        if (mapClass != null && hierarchy.isSubclass(mapClass, decl)) {
            if ("put".equals(name) || "putIfAbsent".equals(name) || "putAll".equals(name)
                    || "merge".equals(name) || "computeIfAbsent".equals(name)
                    || ("<init>".equals(name) && m.getParamCount() == 1)) {
                return true;
            }
        }
        // Suppress coarse Collection/List/Set writes (-> base / base[*]) in app methods so
        // FineCellsPlugin owns per-instance container elements (eliminating cross-caller
        // mixing on shared/singleton collections); external consumers & sinks read FineCells
        // elements via KeyFieldCells.ContainerBridge.
        if (collectionClass != null && hierarchy.isSubclass(collectionClass, decl)) {
            if ("add".equals(name) || "addAll".equals(name) || "addFirst".equals(name)
                    || "addLast".equals(name) || "set".equals(name) || "push".equals(name)
                    || "offer".equals(name) || "offerFirst".equals(name) || "offerLast".equals(name)
                    || "put".equals(name) || "putFirst".equals(name) || "putLast".equals(name)
                    || "addElement".equals(name)
                    || ("<init>".equals(name) && m.getParamCount() == 1)) {
                return true;
            }
        }
        return false;
    }

    private boolean isMapOrCollectionMethod(JMethod m) {
        JClass decl = m.getDeclaringClass();
        return (mapClass != null && hierarchy.isSubclass(mapClass, decl))
                || (collectionClass != null && hierarchy.isSubclass(collectionClass, decl));
    }

    private boolean mayHoldContainerVar(Var var) {
        if (var == null || var.getType() == null) {
            return false;
        }
        String typeName = var.getType().getName();
        JClass clz = hierarchy.getClass(typeName);
        if (clz == null) {
            return false;
        }
        return (collectionClass != null && hierarchy.isSubclass(collectionClass, clz))
                || (mapClass != null && hierarchy.isSubclass(mapClass, clz))
                || (iterableClass != null && hierarchy.isSubclass(iterableClass, clz));
    }

    private boolean tryKeyAwareDelivery(Context context, Invoke callSite,
                                        TaintTransfer transfer) {
        IndexRef from = transfer.from();
        IndexRef to = transfer.to();
        if (from.kind() != IndexRef.Kind.VAR
                || from.index() != InvokeUtils.BASE
                || to.kind() != IndexRef.Kind.VAR
                || to.index() != InvokeUtils.RESULT) {
            return false; // only the whole-object BASE->RESULT shape is keyed
        }
        String key = KeyFieldCells.literalMapGetKey(callSite, hierarchy);
        if (key == null) {
            return false; // not a key-field site: default delivery stands
        }
        Var fromVar = InvokeUtils.getVar(callSite, from.index());
        Var toVar = InvokeUtils.getVar(callSite, to.index());
        if (fromVar == null || toVar == null) {
            return false;
        }
        CSVar csFrom = csManager.getCSVar(context, fromVar);
        TransferInfo info = new TransferInfo(Kind.CELL_TO_VAR, toVar,
                transfer, key);
        transferInfos.put(fromVar, info);
        keyAwareFired.incrementAndGet();
        logKeyAware(callSite, key);
        transferTaint(solver.getPointsToSetOf(csFrom), context, info);
        return true;
    }

    /**
     * One accounting line per (call site, key), tagged
     * {@code [key-aware-transfer]} for run-log forensics.
     */
    private void logKeyAware(Invoke callSite, String key) {
        if (keyAwareLogged.add(callSite + "|" + key)) {
            logger.info("[key-aware-transfer] cell delivery: key=\"{}\" @ {}",
                    key, callSite);
        }
    }

    public void transferTaint(PointsToSet baseObjs, Context ctx, TransferInfo info) {
        CSVar csVar = csManager.getCSVar(ctx, info.var());
        Transfer tf = getTransferFunction(info.transfer().type());
        switch (info.kind()) {
            case VAR_TO_ARRAY -> {
                baseObjs.objects()
                        .filter(o -> !manager.isTaint(o.getObject()))
                        .map(csManager::getArrayIndex)
                        .forEach(arrayIndex ->
                                solver.addPFGEdge(
                                        new TaintTransferEdge(csVar, arrayIndex,
                                                info.transfer(), null),
                                        tf));
            }
            case VAR_TO_FIELD -> {
                JField f = info.transfer().to().field();
                baseObjs.objects()
                        .filter(o -> !manager.isTaint(o.getObject()))
                        .map(o -> csManager.getInstanceField(o, f))
                        .forEach(oDotF ->
                                solver.addPFGEdge(
                                        new TaintTransferEdge(csVar, oDotF,
                                                info.transfer(), null),
                                        tf));
            }
            case ARRAY_TO_VAR -> {
                baseObjs.objects()
                        .filter(o -> !manager.isTaint(o.getObject()))
                        .map(csManager::getArrayIndex)
                        .forEach(arrayIndex ->
                                solver.addPFGEdge(
                                        new TaintTransferEdge(arrayIndex, csVar,
                                                info.transfer(), null),
                                        tf));
            }
            case FIELD_TO_VAR -> {
                JField f = info.transfer().from().field();
                baseObjs.objects()
                        .filter(o -> !manager.isTaint(o.getObject()))
                        .map(o -> csManager.getInstanceField(o, f))
                        .forEach(oDotF ->
                                solver.addPFGEdge(
                                        new TaintTransferEdge(oDotF, csVar,
                                                info.transfer(), null),
                                        tf));
            }
            case CELL_TO_VAR -> {
                // Read side of the key-field channel: each base object's
                // cell (o, literal key) feeds the result. Shares the exact
                // MockPointer the plugin wired (KeyFieldCells memoization),
                // so put("k", taint) under the same key is the only taint
                // route. On edges already carrying the plugin's identity
                // load, the taint-reforging transfer joins the edge's
                // transfer set (PointerFlowEdge.addTransfer) rather than
                // duplicating the edge.
                String key = info.cellKey();
                baseObjs.objects()
                        .filter(o -> !manager.isTaint(o.getObject()))
                        .forEach(o -> {
                            MockPointer cell =
                                    KeyFieldCells.cellOf(csManager, typeSystem, o, key);
                            solver.addPFGEdge(
                                    new PointerFlowEdge(FlowKind.OTHER, cell, csVar),
                                    tf);
                        });
            }
        }
    }

    public Transfer getTransferFunction(Type toType) {
        return transferFunctions.computeIfAbsent(toType, type -> {
            Map<Obj, CSObj> reforgeCache = Maps.newMap();
            return (edge, input) -> {
                PointsToSet newTaints = solver.makePointsToSet();
                for (CSObj csObj : input) {
                    Obj obj = csObj.getObject();
                    if (!manager.isTaint(obj)) {
                        continue;
                    }
                    if (!typedTaintFilter
                            && obj.getType().equals(type)
                            && csObj.getContext().equals(emptyContext)) {
                        newTaints.addObject(csObj);
                        continue;
                    }
                    CSObj reforged = reforgeCache.computeIfAbsent(obj, o -> {
                        SourcePoint source = manager.getSourcePoint(o);
                        Obj taint = manager.makeTaint(source, type,
                                typedTaintFilter && source.source() != null
                                        ? TypedTaintFilter.normalizeTag(
                                                source.source().taintType())
                                        : null);
                        return csManager.getCSObj(emptyContext, taint);
                    });
                    newTaints.addObject(reforged);
                }
                if (TaintProvenanceDebug.enabled() && edge instanceof TaintTransferEdge transferEdge) {
                    TaintProvenanceDebug.logTransfer(
                            transferEdge.getCallSite(), transferEdge.getTaintTransfer(),
                            input, newTaints);
                }
                return newTaints;
            };
        });
    }

    private void logDirectTransfer(Invoke callSite, TaintTransfer transfer,
                                   CSVar from, CSVar to) {
        if (!TaintProvenanceDebug.enabled()) {
            return;
        }
        PointsToSet input = solver.getPointsToSetOf(from);
        PointsToSet output = solver.getPointsToSetOf(to);
        TaintProvenanceDebug.logTransfer(callSite, transfer, input, output);
    }

    public void backPropagateTaint(Var to, Context ctx) {
        CSMethod csMethod = csManager.getCSMethod(ctx, to.getMethod());
        solver.addStmts(csMethod,
                backPropStmts.computeIfAbsent(to, this::getBackPropagateStmts));
    }

    public List<Stmt> getBackPropagateStmts(Var var) {
        // Currently, we handle one case, i.e., var = base.field where
        // var is tainted, and we back propagate taint from var to base.field.
        // For simplicity, we add artificial statement like base.field = var
        // for back propagation.
        JMethod container = var.getMethod();
        List<Stmt> stmts = new ArrayList<>();
        container.getIR().forEach(stmt -> {
            if (stmt instanceof LoadField load) {
                FieldAccess fieldAccess = load.getFieldAccess();
                if (fieldAccess instanceof InstanceFieldAccess ifa) {
                    // found var = base.field;
                    Var base = ifa.getBase();
                    // generate a temp base to avoid polluting original base
                    Var taintBase = getTempVar(container, base.getType());
                    stmts.add(new Copy(taintBase, base)); // %taint-temp = base;
                    // generate field store statements to back propagate taint
                    Var from;
                    Type fieldType = ifa.getType();
                    // since var may point to the objects that are not from
                    // base.field, we use type to filter some spurious objects
                    if (fieldType.equals(var.getType())) {
                        from = var;
                    } else {
                        Var tempFrom = getTempVar(container, fieldType);
                        stmts.add(new Cast(tempFrom, new CastExp(var, fieldType)));
                        from = tempFrom;
                    }
                    // back propagate taint from var to base.field
                    stmts.add(new StoreField(
                            new InstanceFieldAccess(ifa.getFieldRef(), taintBase),
                            from)); // %taint-temp.field = from;
                }
            }
        });
        return stmts.isEmpty() ? List.of() : stmts;
    }

    public Var getTempVar(JMethod container, Type type) {
        String varName = "%taint-temp-" + counter++;
        return new Var(container, varName, type, -1);
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (edge.getKind() == CallKind.OTHER) {
            // skip other call edges, e.g., reflective call edges,
            // which currently cannot be handled for transfer methods
            // TODO: handle OTHER call edges
            return;
        }
        Set<TaintTransfer> tfs = transfers.get(edge.getCallee().getMethod());
        if (!tfs.isEmpty()) {
            Context context = edge.getCallSite().getContext();
            Invoke callSite = edge.getCallSite().getCallSite();
            tfs.forEach(tf -> processTransfer(context, callSite, tf));
        }
        if (callsiteIgnition) {
            igniteOnIgnoredCalleeEdge(edge);
        }
    }

    /**
     * Edge-level transfer ignition (probe, {@code transfer-callsite-ignition}).
     * When the dispatch target's body is skipped by the solver, the transfer
     * registered on the call site's <em>declared</em> signature would never
     * fire (the resolved callee is the implementation, whose signature usually
     * has no transfer entry, e.g., declared {@code Map.get} dispatching to
     * ignored {@code HashMap.get}). Fire those declared-signature transfers
     * at this call edge so the rule survives the body removal.
     */
    private void igniteOnIgnoredCalleeEdge(Edge<CSCallSite, CSMethod> edge) {
        JMethod callee = edge.getCallee().getMethod();
        if (!solver.isMethodIgnored(callee)) {
            return;
        }
        JMethod declared = edge.getCallSite().getCallSite()
                .getMethodRef().resolveNullable();
        if (declared == null || declared.equals(callee)) {
            return; // resolved lookup above already covered this signature
        }
        if (!ignitionWhitelist.allows(declared,
                edge.getCallSite().getCallSite().getContainer())) {
            return; // selective ignition: signature not whitelisted here
        }
        Set<TaintTransfer> declaredTfs = transfers.get(declared);
        if (declaredTfs.isEmpty()) {
            return;
        }
        Context context = edge.getCallSite().getContext();
        Invoke callSite = edge.getCallSite().getCallSite();
        logIgnition("edge", declared, callSite);
        declaredTfs.forEach(tf -> processTransfer(context, callSite, tf));
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        Context ctx = csVar.getContext();
        transferInfos.get(csVar.getVar()).forEach(info ->
                transferTaint(pts, ctx, info));
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (callSiteMode &&
                stmt instanceof Invoke invoke &&
                !invoke.isDynamic()) {
            JMethod callee = invoke.getMethodRef().resolveNullable();
            if (transfers.containsKey(callee)) {
                callSiteTransfers.put(container, invoke);
            }
        }
        if (callsiteIgnition &&
                stmt instanceof Invoke invoke &&
                !invoke.isDynamic()) {
            JMethod callee = invoke.getMethodRef().resolveNullable();
            if (callee != null
                    && transfers.containsKey(callee)
                    && solver.isMethodIgnored(callee)
                    && ignitionWhitelist.allows(callee, container)) {
                ignitionCallSites.put(container, invoke);
            }
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (callSiteMode) {
            JMethod method = csMethod.getMethod();
            Set<Invoke> callSites = callSiteTransfers.get(method);
            if (!callSites.isEmpty()) {
                Context context = csMethod.getContext();
                callSites.forEach(callSite -> {
                    JMethod callee = callSite.getMethodRef().resolve();
                    transfers.get(callee).forEach(transfer ->
                            processTransfer(context, callSite, transfer));
                });
            }
        }
        if (callsiteIgnition) {
            // Call-site level ignition: deliver the registered transfer
            // directly when the container becomes reachable, with no
            // dependency on a call edge ever being created (bodies of
            // ignored callees create none, and receivers holding only
            // taint objects resolve to no dispatch target at all).
            JMethod method = csMethod.getMethod();
            Set<Invoke> callSites = ignitionCallSites.get(method);
            if (!callSites.isEmpty()) {
                Context context = csMethod.getContext();
                callSites.forEach(callSite -> {
                    JMethod callee = callSite.getMethodRef().resolveNullable();
                    if (callee == null) {
                        return;
                    }
                    transfers.get(callee).forEach(transfer -> {
                        logIgnition("callsite", callee, callSite);
                        processTransfer(context, callSite, transfer);
                    });
                });
            }
        }
    }

    /**
     * One accounting line per ignition shape (call site x declared signature),
     * tagged {@code [transfer-ignition]} for run-log forensics.
     */
    private void logIgnition(String level, JMethod signature, Invoke callSite) {
        if (ignitionLogged.add(level + "|" + signature.getSignature()
                + "|" + callSite)) {
            logger.info("[transfer-ignition] {} fired: {} @ {}",
                    level, signature, callSite);
        }
    }

    /**
     * scoped transfer 记账：每个（条目, 被作用域拦下的调用点）一行，
     * tagged {@code [scoped-transfer]} 供 run-log 取证；机制不在场时
     * 本方法不可达（无作用域条目恒放行）。
     */
    private void logScopedSkip(Invoke callSite, TaintTransfer transfer) {
        if (scopedSkipLogged.add(transfer + "|" + callSite)) {
            logger.info("[scoped-transfer] skip (out of entry scope): "
                            + "{} @ {} in {}", transfer, callSite,
                    callSite.getContainer());
        }
    }

    @Override
    public void onFinish() {
        if (keyAwareTransfer) {
            logger.info("[key-aware-transfer] cell deliveries wired: {} "
                    + "(dedup-logged sites: {})", keyAwareFired.get(),
                    keyAwareLogged.size());
        }
        if (scopedTransfers > 0) {
            logger.info("[scoped-transfer] scope rejections: {} "
                    + "(dedup-logged shapes: {})", scopedSkips.get(),
                    scopedSkipLogged.size());
        }
        if (fineCellsSuppressMap) {
            logger.info("[transfer-fine-cells] coarse Map.put/get transfers suppressed: {}",
                    fineCellsMapSkips.get());
        }
    }
}
