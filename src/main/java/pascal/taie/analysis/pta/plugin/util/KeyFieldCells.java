package pascal.taie.analysis.pta.plugin.util;

import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.PointerDescriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.Transfer;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.WeakHashMap;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.TypeSystem;

/**
 * Shared primitives of the container key-field cell channel
 * (合成键字段, dataease E1 r5, 2026-11-10; key-aware taint transfer,
 * 2026-11-11).
 *
 * <p>A cell is one PFG node per (object, literal key) — the same shape as
 * {@code getInstanceField(o, f)} — so {@code Map.put("k", v)} stores into
 * {@code o.key$k} and {@code Map.get("k")} loads from it. This class exists
 * so that <em>both</em> consumers share the exact same
 * {@link MockPointer} instances:
 * <ul>
 *   <li>{@code org.fudan.secsys.plugins.ContainerKeyFieldPlugin} (wires
 *   put-store / get-load edges around Map call sites);</li>
 *   <li>{@code pascal.taie.analysis.pta.plugin.taint.TransferHandler}
 *   (key-aware-transfer: delivers BASE-&gt;RESULT taint transfers from the
 *   matching cell instead of the base variable).</li>
 * </ul>
 *
 * <p>Sharing is structural, not by convention: {@link #CELL_DESC} is one
 * static {@link PointerDescriptor} instance, {@link #cellOf} resolves
 * through {@link CSManager#getMockPointer} which memoizes on the
 * (descriptor, allocation, type) triple, and the allocation
 * ({@link CellKey}) is a value record over a memoized {@link CSObj}.
 * Callers in different packages therefore obtain the identical pointer
 * without depending on each other (Tai-e is an included build; it must not
 * import the detector-side plugin package).
 *
 * <p>Site predicates ({@link #literalMapGetKey}) are likewise single-sourced
 * so the plugin's registration and the transfer handler's interception
 * cannot drift: a call site is key-aware exactly when the plugin wired it.
 *
 * <p>DTO 属性方法同框架扩展（DTO 键字段轮, 2026-11-12）：同一 cell 形状
 * （per-(对象, 属性) 一个 PFG 节点）覆盖 DTO setter/getter ——
 * {@code dto.setName(t) → o.field$name ← t}（store）、
 * {@code dto.getName() → result ← o.field$name}（load，只读该字段不读整个
 * DTO）。属性名从方法名机械提取（setTableName/getTableName → tableName），
 * 不需要字面量 key。消费者：
 * <ul>
 *   <li>{@code org.fudan.secsys.plugins.DtoKeyFieldPlugin}（布线
 *   setter-store / getter-load 边）；</li>
 *   <li>{@code org.fudan.secsys.plugins.ComplementTransferHandler}
 *   （synthetic-dto-fields 开时，对已被接管的 setter/getter 调用点跳过
 *   对象级宽边 base→result / args→base——「只读该字段，不读整个 DTO」
 *   的语义由字段单元通道独占承载）。</li>
 * </ul>
 * 站点判定（{@link #dtoInterceptProperty}）单源：插件布线与宽边抑制
 * 两侧结论永不漂移——宽边只在本插件实际接管同位点时才被抑制。
 */
public final class KeyFieldCells {

    /**
     * Engine option of ContainerKeyFieldPlugin (default off = dormant).
     */
    public static final String OPTION_KEY = "synthetic-key-fields";

    /**
     * Engine option of DtoKeyFieldPlugin (default off = dormant). Key of
     * the {@code synthetic-dto-fields} switch in tai-e-analyses.yml; the
     * comma-separated class list rides {@link #DTO_CLASSES_OPTION}.
     */
    public static final String DTO_OPTION_KEY = "synthetic-dto-fields";

    /**
     * Engine option carrying the comma-separated DTO class list (FQCNs).
     * Empty/absent list = no site ever intercepted (plugin fully dormant
     * even with {@link #DTO_OPTION_KEY} on).
     */
    public static final String DTO_CLASSES_OPTION = "synthetic-dto-classes";

    /**
     * Engine option of the key-aware taint transfer delivery in
     * {@code TransferHandler} (default off = official base-variable
     * delivery). Effective only when {@link #OPTION_KEY} is on — without
     * the plugin the cells carry nothing, so the delivery would be empty.
     */
    public static final String KEY_AWARE_OPTION = "key-aware-transfer";

    public static final String MAP_CLASS = "java.util.Map";

    public static final Subsignature PUT_SIG =
            Subsignature.get("java.lang.Object put(java.lang.Object,java.lang.Object)");

    public static final Subsignature GET_SIG =
            Subsignature.get("java.lang.Object get(java.lang.Object)");

    /**
     * One shared descriptor instance: MockPointer memoization compares the
     * descriptor by identity, so every consumer must reference this exact
     * object (not a re-created lambda with the same name).
     */
    public static final PointerDescriptor CELL_DESC = () -> "KeyFieldCell";

    /**
     * Dedicated descriptor for DTO property cells — separate memoization
     * namespace from the Map key cells so a (object, name) pair can never
     * alias across the two channels even in principle.
     */
    public static final PointerDescriptor DTO_CELL_DESC = () -> "DtoFieldCell";

    /**
     * Cross-module bridge registered by FineCellsPlugin so Tai-e's TransferHandler
     * and SinkHandler can read per-instance container elements (LOAD(o, top))
     * without introducing a reverse package dependency from Tai-e to the detector.
     */
    public interface ContainerBridge {
        void registerConsumer(CSVar fromContainer, CSVar toTarget, Transfer transfer);

        Collection<Obj> getElementTaints(CSObj containerObj);
    }

    private static final Map<Solver, ContainerBridge> CONTAINER_BRIDGES =
            Collections.synchronizedMap(new WeakHashMap<>());

    public static void registerContainerBridge(Solver solver, ContainerBridge bridge) {
        if (solver != null && bridge != null) {
            CONTAINER_BRIDGES.put(solver, bridge);
        }
    }

    public static boolean hasContainerBridge(Solver solver) {
        return solver != null && CONTAINER_BRIDGES.containsKey(solver);
    }

    public static void registerContainerConsumer(
            Solver solver, CSVar fromContainer, CSVar toTarget, Transfer transfer) {
        if (solver == null || fromContainer == null || toTarget == null) {
            return;
        }
        ContainerBridge bridge = CONTAINER_BRIDGES.get(solver);
        if (bridge != null) {
            bridge.registerConsumer(fromContainer, toTarget, transfer);
        }
    }

    public static Collection<Obj> getContainerElementTaints(Solver solver, CSObj containerObj) {
        if (solver == null || containerObj == null) {
            return List.of();
        }
        ContainerBridge bridge = CONTAINER_BRIDGES.get(solver);
        return bridge == null ? List.of() : bridge.getElementTaints(containerObj);
    }

    private KeyFieldCells() {
    }

    /**
     * Identity of a cell: (context-sensitive base object, literal key).
     * The record equals rides on {@link CSObj} identity, which is
     * memoized by the CSManager, so equal keys mean equal pointers.
     */
    public record CellKey(CSObj base, String key) {
    }

    /**
     * Resolves (or creates) the cell pointer for (baseObj, key). Memoized
     * at the CSManager level; safe to call repeatedly.
     */
    public static MockPointer cellOf(CSManager csManager,
                                     TypeSystem typeSystem,
                                     CSObj baseObj, String key) {
        return csManager.getMockPointer(CELL_DESC, new CellKey(baseObj, key),
                typeSystem.getType("java.lang.Object"));
    }

    /**
     * Whether the receiver variable is a {@code java.util.Map} subtype.
     * Uses {@code hierarchy.isSubclass} (the typeSystem.isSubtype path
     * returns false for interface ClassTypes in this engine — r5 教训).
     */
    public static boolean isMapSubtype(Var base, ClassHierarchy hierarchy) {
        JClass mapClass = hierarchy.getClass(MAP_CLASS);
        if (mapClass == null) {
            return false;
        }
        JClass baseClz = hierarchy.getClass(base.getType().getName());
        return baseClz != null && hierarchy.isSubclass(mapClass, baseClz);
    }

    /**
     * The literal key of a key-field {@code get} site, or {@code null} when
     * the invocation is not one: non-instance call, non-Map receiver,
     * wrong subsignature, non-literal key, or a dropped/unconcerned
     * result. Single source of truth for ContainerKeyFieldPlugin's
     * registration and TransferHandler's key-aware interception.
     */
    public static String literalMapGetKey(Invoke invoke,
                                          ClassHierarchy hierarchy) {
        InvokeExp invokeExp = invoke.getInvokeExp();
        if (!(invokeExp instanceof InvokeInstanceExp instanceExp)) {
            return null;
        }
        if (!isMapSubtype(instanceExp.getBase(), hierarchy)) {
            return null;
        }
        if (!invokeExp.getMethodRef().getSubsignature().equals(GET_SIG)) {
            return null;
        }
        if (invokeExp.getArgCount() < 1) {
            return null;
        }
        Var keyArg = invokeExp.getArg(0);
        if (!keyArg.isConst()
                || !(keyArg.getConstValue() instanceof StringLiteral lit)) {
            return null;
        }
        Var result = invoke.getResult();
        if (result == null || !DefaultSolver.isConcerned(result)) {
            return null;
        }
        return lit.getString();
    }

    /**
     * Identity of a DTO property cell: (context-sensitive receiver object,
     * property name derived from the method name). Same shape as
     * {@link CellKey}; separate record type so the two channels cannot be
     * confused even at the allocation level.
     */
    public record DtoCellKey(CSObj base, String property) {
    }

    /**
     * Resolves (or creates) the DTO property cell for (baseObj, property).
     * Memoized at the CSManager level; safe to call repeatedly. Cell stays
     * untyped (java.lang.Object) exactly like the Map key cells — type
     * constraints are imposed downstream by casts/call sites, not here.
     */
    public static MockPointer dtoFieldCellOf(CSManager csManager,
                                             TypeSystem typeSystem,
                                             CSObj baseObj, String property) {
        return csManager.getMockPointer(DTO_CELL_DESC,
                new DtoCellKey(baseObj, property),
                typeSystem.getType("java.lang.Object"));
    }

    /**
     * Parses the {@code synthetic-dto-classes} option value (comma-separated
     * FQCNs) into a set. Null/blank → empty set = no interception. Values
     * are trimmed; duplicates collapse.
     */
    public static java.util.Set<String> parseDtoClasses(Object optionValue) {
        java.util.Set<String> classes = new java.util.LinkedHashSet<>();
        if (optionValue == null) {
            return classes;
        }
        for (String name : String.valueOf(optionValue).split(",")) {
            String trimmed = name.trim();
            if (!trimmed.isEmpty()) {
                classes.add(trimmed);
            }
        }
        return classes;
    }

    /** DTO site kind: property store (setter) or property load (getter). */
    public enum DtoSiteKind { SETTER, GETTER }

    /**
     * The property name of a DTO-intercepted setter/getter call site, or
     * {@code null} when this site is not one: non-instance call, receiver
     * class not in (nor a subtype of) the configured DTO class list, method
     * name not a set/get property shape, or a shape mismatch (setter must
     * take exactly one argument and return void; getter must take none,
     * return non-void and have a live, propagatable LHS).
     *
     * <p>Single source of truth for DtoKeyFieldPlugin's registration AND
     * ComplementTransferHandler's wide-edge suppression: the wide edge is
     * skipped exactly when this predicate matches — the plugin wires the
     * field-cell channel on the very same sites, so suppression and wiring
     * can never drift. Method name/shape are read off the MethodRef without
     * resolving the callee (phantom declaring classes stay safe —
     * ComplementTransferHandler's phantom caveat applies unchanged).
     *
     * <p>Matching is by declared receiver type like the Map channel
     * ({@code hierarchy.isSubclass} — the typeSystem.isSubtype path returns
     * false for interface ClassTypes in this engine, r5 教训): a receiver
     * variable whose type is a subclass of a listed class counts, so the
     * list can name the DTO base class.
     */
    public static String dtoInterceptProperty(Invoke invoke,
                                              java.util.Set<String> dtoClasses,
                                              ClassHierarchy hierarchy) {
        if (dtoClasses.isEmpty()) {
            return null;
        }
        InvokeExp invokeExp = invoke.getInvokeExp();
        if (!(invokeExp instanceof InvokeInstanceExp instanceExp)) {
            return null;
        }
        String methodName = invokeExp.getMethodRef().getName();
        DtoSiteKind kind;
        if (methodName.length() > 3 && methodName.startsWith("set")
                && invokeExp.getArgCount() == 1) {
            kind = DtoSiteKind.SETTER;
        } else if (methodName.length() > 3 && methodName.startsWith("get")
                && invokeExp.getArgCount() == 0) {
            kind = DtoSiteKind.GETTER;
        } else {
            return null;
        }
        Var base = instanceExp.getBase();
        JClass baseClz = hierarchy.getClass(base.getType().getName());
        if (baseClz == null || !inDtoList(baseClz, dtoClasses, hierarchy)) {
            return null; // 接收者不在配置清单 → 零干预
        }
        if (kind == DtoSiteKind.SETTER) {
            // setter 形状：void setXxx(T)。返回类型从 MethodRef 读，
            // 不 resolve（phantom 安全）。
            if (invokeExp.getMethodRef().getReturnType() instanceof
                    pascal.taie.language.type.VoidType) {
                return decapitalize(methodName.substring(3));
            }
            return null;
        }
        // getter 形状：非 void 返回 + LHS 在场且可传播。
        if (invokeExp.getMethodRef().getReturnType() instanceof
                pascal.taie.language.type.VoidType) {
            return null;
        }
        Var result = invoke.getResult();
        if (result == null || !DefaultSolver.isConcerned(result)) {
            return null;
        }
        return decapitalize(methodName.substring(3));
    }

    /**
     * Whether baseClz is a listed class itself or a subtype of one.
     * {@code hierarchy.isSubclass(listed, baseClz)} — listed = potential
     * superclass, baseClz = the receiver's class (same argument order as
     * the Map channel's {@code isSubclass(mapClass, baseClz)}).
     */
    private static boolean inDtoList(JClass baseClz,
                                     java.util.Set<String> dtoClasses,
                                     ClassHierarchy hierarchy) {
        for (String name : dtoClasses) {
            if (baseClz.getName().equals(name)) {
                return true;
            }
            JClass listed = hierarchy.getClass(name);
            if (listed != null && hierarchy.isSubclass(listed, baseClz)) {
                return true;
            }
        }
        return false;
    }

    /**
     * java.beans.Introspector-style decapitalization for the property name
     * extracted from setXxx/getXxx: two leading upper-case letters keep the
     * prefix as-is (getURL → "URL"), otherwise the first letter lower-cases
     * (setTableName → "tableName").
     */
    private static String decapitalize(String name) {
        if (name.length() > 1 && Character.isUpperCase(name.charAt(1))
                && Character.isUpperCase(name.charAt(0))) {
            return name;
        }
        return Character.toLowerCase(name.charAt(0)) + name.substring(1);
    }
}
