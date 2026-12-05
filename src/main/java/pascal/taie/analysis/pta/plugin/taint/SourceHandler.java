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

import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.analysis.pta.plugin.util.KeyFieldCells;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;

import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

/**
 * Handles sources in taint analysis.
 */
public class SourceHandler extends OnFlyHandler {

    private static final Logger logger = LogManager.getLogger(SourceHandler.class);

    /**
     * 字段级 param source 的 mock DTO 描述符（组合轮, 2026-11-13）。
     * 独立命名空间，不是 "TaintObj" 前缀 —— 该对象绝不参与 isTaint 判定，
 * sink 只认字段单元里的污点对象。
     */
    private static final Descriptor DTO_SOURCE_DESC = () -> "DtoSourceObj";

    /**
     * Map from a source method to its result sources.
     */
    public final MultiMap<JMethod, CallSource> callSources = Maps.newMultiMap();

    /**
     * Map from a method to {@link Invoke} statements in the method
     * which matches any call source.
     * This map matters only when call-site mode is enabled.
     */
    public final MultiMap<JMethod, Invoke> callSiteSources = Maps.newMultiMap();

    /**
     * Map from a source method to its parameter sources.
     */
    public final MultiMap<JMethod, ParamSource> paramSources = Maps.newMultiMap();

    public record SourceInfo(IndexRef indexRef, Obj taint) {
    }

    public final MultiMap<Var, SourceInfo> sourceInfos = Maps.newMultiMap();

    /**
     * Whether this handler needs to handle field sources.
     */
    public final boolean handleFieldSources;

    /**
     * taint-aware-split 探针开关（默认关）：开时 field/array 源不把 taint
     * 直写进 MergedObj 键控的 per-object 节点（与 DefaultSolver 的 PFG 边
     * 闸同一语义）。见 TaintSplitGate。
     */
    public final boolean taintAwareSplit;

    /**
     * typed-taint-filter 开关（默认关）：开时 source 条目的 taint-type 标签
     * 写进 TaintObj description（"TaintObj[SQL]"）；关时恒传 null = 官方
     * 对象身份，即使配置带 taint-type 也零漂移。见 TypedTaintFilter。
     */
    public final boolean typedTaintFilter;

    /**
     * 嵌套字段源开关（粒度四件套②, 2026-11-16，默认关）：开时字段级 param
     * source 的 {@code field:} 键支持点路径 + 列表通配（如
     * {@code allFields.*.originName} / {@code y.*.summary}）——通配段把
     * 载体字段值替换为元素 mock，污点只落进嵌套载体字段的读通道；关时
     * {@code field:} 值按单层属性名解析（官方/组合轮行为逐字节不变，
     * 点路径在关面退化为按名键控单元通道 = 现行为）。
     */
    public static final String NESTED_FIELD_SOURCE_OPTION = "field-source-nested";

    public final boolean nestedFieldSource;

    /**
     * Map from a source field to its field source.
     */
    public final Map<JField, FieldSource> fieldSources = Maps.newMap();

    /**
     * Maps from a method to {@link LoadField} statements in the method
     * which loads a source field.
     */
    public final MultiMap<JMethod, LoadField> loadedFieldSources = Maps.newMultiMap();

    public SourceHandler(HandlerContext context) {
        super(context);
        // taint-aware-split 探针开关（默认关 = 官方行为）；防御解析与
        // TransferHandler 的 callsiteIgnition 同款（Boolean/String 两态）。
        taintAwareSplit = TaintSplitGate.enabled(solver.getOptions());
        // typed-taint-filter 开关（默认关 = 官方行为；同款防御解析）。
        typedTaintFilter = TypedTaintFilter.enabled(solver.getOptions());
        // 嵌套字段源开关（粒度四件套②，默认关 = 组合轮单层行为逐字节同）。
        Object nestedFlag = solver.getOptions().has(NESTED_FIELD_SOURCE_OPTION)
                ? solver.getOptions().get(NESTED_FIELD_SOURCE_OPTION) : null;
        nestedFieldSource = nestedFlag != null
                && Boolean.parseBoolean(String.valueOf(nestedFlag));
        if (nestedFieldSource) {
            logger.info("[field-source] nested paths enabled: field: keys "
                    + "accept dot paths with list wildcards (a.*.b)");
        }
        context.config().sources().forEach(src -> {
            if (src instanceof CallSource callSrc) {
                callSources.put(callSrc.method(), callSrc);
            } else if (src instanceof ParamSource paramSrc) {
                paramSources.put(paramSrc.method(), paramSrc);
            } else if (src instanceof FieldSource fieldSrc) {
                fieldSources.put(fieldSrc.field(), fieldSrc);
            }
        });
        handleFieldSources = !fieldSources.isEmpty();
    }

    /**
     * Handles call sources.
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (edge.getKind() == CallKind.OTHER) {
            return;
        }
        Set<CallSource> sources = callSources.get(edge.getCallee().getMethod());
        if (!sources.isEmpty()) {
            Context context = edge.getCallSite().getContext();
            Invoke callSite = edge.getCallSite().getCallSite();
            sources.forEach(source -> processCallSource(context, callSite, source));
        }

    }

    /**
     * Generates taint objects from call sources.
     */
    public void processCallSource(Context context, Invoke callSite, CallSource source) {
        // callsites whitelist: activate the source only at call sites
        // contained in the listed caller methods. The caller is resolved
        // as the method containing the Invoke statement, which is also
        // correct when only-app is disabled and the caller is a JDK method.
        // Absence of the whitelist keeps the previous all-callsites behavior.
        if (!source.matchesCaller(callSite.getContainer())) {
            return;
        }
        IndexRef indexRef = source.indexRef();
        int index = indexRef.index();
        if (InvokeUtils.RESULT == index && callSite.getLValue() == null) {
            return;
        }
        Var var = InvokeUtils.getVar(callSite, index);
        SourcePoint sourcePoint = new CallSourcePoint(callSite, indexRef, source);
        Obj taint = manager.makeTaint(sourcePoint, source.type(), tagOf(source));
        switch (indexRef.kind()) {
            case VAR -> solver.addVarPointsTo(context, var, taint);
            case ARRAY, ELEMENT, FIELD -> {
                SourceInfo info = new SourceInfo(indexRef, taint);
                sourceInfos.put(var, info);
                CSVar csVar = csManager.getCSVar(context, var);
                addArrayFieldTaint(solver.getPointsToSetOf(csVar), info);
            }
        }
    }

    /**
     * typed-taint-filter：开关关闭时恒返回 null（官方对象身份）；开关打开时
     * 返回 source 条目标签（未声明 = null）。
     */
    private String tagOf(Source source) {
        if (!typedTaintFilter) {
            return null;
        }
        return TypedTaintFilter.normalizeTag(source.taintType());
    }

    public void addArrayFieldTaint(PointsToSet baseObjs, SourceInfo info) {
        IndexRef indexRef = info.indexRef();
        Obj taint = info.taint();
        switch (indexRef.kind()) {
            case ARRAY, ELEMENT -> baseObjs.objects()
                    // taint-aware-split 探针（默认关）：MergedObj 键控节点
                    // 不收 taint（污点不得借合并对象身份进入共享节点）。
                    .filter(o -> !taintAwareSplit
                            || !TaintSplitGate.isMergedObj(o.getObject()))
                    .map(csManager::getArrayIndex)
                    .forEach(arrayIndex -> solver.addPointsTo(arrayIndex, taint));
            case FIELD -> {
                JField f = indexRef.field();
                baseObjs.objects()
                        .filter(o -> !taintAwareSplit
                                || !TaintSplitGate.isMergedObj(o.getObject()))
                        .map(o -> csManager.getInstanceField(o, f))
                        .forEach(oDotF ->
                                solver.addPointsTo(oDotF, taint));
            }
        }
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        sourceInfos.get(csVar.getVar())
                .forEach(info -> addArrayFieldTaint(pts, info));
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (handleFieldSources && stmt instanceof LoadField loadField) {
            // Handle field sources.
            // 防御性解析：符号可能无法解析
            JField field = loadField.getFieldRef().resolveNullable();
            if (field != null && fieldSources.containsKey(field)) {
                loadedFieldSources.put(container, loadField);
            }
        }
        if (callSiteMode &&
                stmt instanceof Invoke invoke &&
                !invoke.isDynamic()) {
            // 防御性解析：符号可能无法解析
            JMethod callee = invoke.getMethodRef().resolveNullable();
            if (callee != null && callSources.containsKey(callee)) {
                callSiteSources.put(container, invoke);
            }
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        handleParamSource(csMethod);
        if (handleFieldSources) {
            handleFieldSource(csMethod);
        }
        if (callSiteMode) {
            handleCallSource(csMethod);
        }
    }

    public void handleParamSource(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        if (paramSources.containsKey(method)) {
            Context context = csMethod.getContext();
            IR ir = method.getIR();
            paramSources.get(method).forEach(source -> {
                IndexRef indexRef = source.indexRef();
                Var param = ir.getParam(indexRef.index());
                SourcePoint sourcePoint = new ParamSourcePoint(method, indexRef, source);
                Obj taint = manager.makeTaint(sourcePoint, source.type(), tagOf(source));
                if (indexRef.kind() == IndexRef.Kind.VAR
                        && source.dtoField() != null) {
                    // 字段级 source（组合轮, 2026-11-13）：参数变量只落 mock
                    // DTO 对象，污点只进指定字段读通道；对象级 VAR 注入不发生。
                    // 嵌套字段源（粒度四件套②, 2026-11-16）：开关开且路径含
                    // 点号 = 点路径 + 列表通配注入；开关关或单层名 = 原单层
                    // 注入（行为逐字节不变）。
                    if (nestedFieldSource
                            && source.dtoField().indexOf('.') >= 0) {
                        injectNestedFieldTaint(context, method,
                                indexRef.index(), sourcePoint, taint,
                                source.dtoField());
                    } else {
                        injectFieldLevelTaint(context, method, indexRef.index(),
                                sourcePoint, taint, source.dtoField());
                    }
                    return;
                }
                switch (indexRef.kind()) {
                    case VAR -> solver.addVarPointsTo(context, param, taint);
                    case ARRAY, FIELD -> sourceInfos.put(
                            param, new SourceInfo(indexRef, taint));
                }
            });
        }
    }

    /**
     * 字段级 param source 注入（组合轮, 2026-11-13）。taint config 条目带
     * {@code field: <属性名>} 时：
     * <ul>
     *   <li>参数变量只落一个 functional mock DTO 对象（DtoSourceObj，
     *       非 TaintObj 身份——getter/setter 体照常 dispatch，对象本身
     *       永不计为污点流）；</li>
     *   <li>污点对象只写进该字段的两条读通道：
     *       (a) 原生 {@code instanceField(dtoMock, f)} 节点 —— 覆盖 Lombok
     *       getter 体内的 getfield 读与 DTO toString 体内拼接；
     *       (b) DTO 键字段单元 {@code dtoFieldCellOf(dtoMock, name)} ——
     *       覆盖 DtoKeyFieldPlugin 接管的 getter 调用点读（protect8 名单
     *       类）。单元/节点无读者时惰性，零副作用。</li>
     * </ul>
     * 全对象宽边（ComplementTransferHandler getter base→result 等）从
     * base 变量拿到的是 mock 对象而非污点 —— 其它字段读点不再被对象级
     * 喷洒。JField 解析失败（接口/无该字段）时保留按名键控的单元通道并
     * warn 一行（(方法,字段) 去重）。
     */
    private void injectFieldLevelTaint(Context context, JMethod method,
                                       int index, SourcePoint sourcePoint,
                                       Obj taint, String fieldName) {
        Type ptype = method.getParamType(index);
        Obj dtoMock = solver.getHeapModel().getMockObj(
                DTO_SOURCE_DESC, sourcePoint, ptype, true);
        solver.addVarPointsTo(context, method.getIR().getParam(index), dtoMock);
        CSObj csDto = csManager.getCSObj(context, dtoMock);
        JField jf = null;
        if (ptype instanceof ClassType ct) {
            for (JClass c = ct.getJClass(); c != null && jf == null;
                 c = c.getSuperClass()) {
                jf = c.getDeclaredField(fieldName);
            }
        }
        if (jf != null) {
            solver.addPointsTo(csManager.getInstanceField(csDto, jf), taint);
        } else if (fieldSourceResolveWarned.add(method + "|" + fieldName)) {
            logger.warn("[field-source] JField not resolved for {}.{} on {}; "
                            + "native channel skipped, cell channel only",
                    method, fieldName, ptype);
        }
        MockPointer cell = KeyFieldCells.dtoFieldCellOf(
                csManager, solver.getTypeSystem(), csDto, fieldName);
        solver.addPointsTo(cell, taint);
        if (fieldSourceLogged.add(method + "|" + fieldName)) {
            logger.info("[field-source] param source field-level: {} "
                            + "index={} field={} (native={})",
                    method, index, fieldName, jf != null);
        }
    }

    private final Set<String> fieldSourceLogged = new LinkedHashSet<>();

    private final Set<String> fieldSourceResolveWarned = new LinkedHashSet<>();

    /** 嵌套字段源告警去重（每 (方法, 路径) 一行）。 */
    private final Set<String> nestedSourceWarned = new LinkedHashSet<>();

    private long nestedSourceInjected;

    /**
     * 嵌套字段源注入（粒度四件套②, 2026-11-16，{@code field-source-nested}
     * 开关门控，缺省关）。{@code field:} 键为点路径（段间 {@code '.'}，
     * 段可为列表通配 {@code '*'}）时的注入语义：
     * <ul>
     *   <li>参数变量只落 mock DTO 对象（与单层注入同）；</li>
     *   <li>逐段下行：命名段在当前节点类上解析 JField，段值通道（原生
     *       {@code instanceField} + DTO 键字段单元 {@code dtoFieldCellOf}）
     *       收下一个链节点 mock（分配点 = (源点, 路径前缀)，全链各节点
     *       独立身份）；通配段 {@code '*'} 把当前字段值替换为「元素 mock」
     *       （元素类型 = 字段 GSignature 首类型实参 / 数组元素类型）；</li>
     *   <li>末段收到污点对象本身；非末段收到下一链节点 mock。</li>
     * </ul>
     * 例：{@code allFields.*.originName} → dtoMock.allFields ← 元素 mock E
     * （类型 List 泛型实参类），E.originName ← taint——污点只落载体字段，
     * DTO 对象级与同层兄弟字段零喷洒。JField 解析失败保留按名单元通道
     * （单层注入同纪律）并 warn 一行。开关关时本方法不可达。
     */
    private void injectNestedFieldTaint(Context context, JMethod method,
                                        int index, SourcePoint sourcePoint,
                                        Obj taint, String path) {
        Type ptype = method.getParamType(index);
        Obj dtoMock = solver.getHeapModel().getMockObj(
                DTO_SOURCE_DESC, sourcePoint, ptype, true);
        solver.addVarPointsTo(context, method.getIR().getParam(index), dtoMock);
        Obj curObj = dtoMock;
        Type curType = ptype;
        JField pendingField = null;
        String pendingName = null;
        String[] segs = path.split("\\.");
        for (int i = 0; i < segs.length; i++) {
            String seg = segs[i].trim();
            boolean last = i == segs.length - 1;
            if (seg.equals("*")) {
                JField srcField = pendingField;
                Type listType = srcField != null ? srcField.getType() : curType;
                pascal.taie.language.generics.ReferenceTypeGSignature gSig =
                        srcField != null ? srcField.getGSignature() : null;
                JClass elemClass = resolveElementClass(listType, gSig);
                if (elemClass == null) {
                    if (nestedSourceWarned.add(method + "|" + path)) {
                        logger.warn("[field-source] nested: element type not "
                                + "resolved for '{}' on {} ({}); wildcard "
                                + "segment degraded to cell-by-name",
                                pendingName, listType, method);
                    }
                    elemClass = hierarchyClass("java.lang.Object");
                }
                Obj carrier = solver.getHeapModel().getMockObj(
                        DTO_SOURCE_DESC,
                        java.util.List.of(sourcePoint, pathPrefix(segs, i)),
                        elemClass.getType(), true);
                deliverNestedValue(context, curObj, srcField, pendingName,
                        carrier, seg, method, path);
                curObj = carrier;
                curType = elemClass.getType();
                pendingField = null;
                pendingName = null;
                if (last) {
                    // 路径以通配收尾：污点对象即元素（a.* 形态）。
                    deliverNestedValue(context, curObj, null, null,
                            taint, "*", method, path);
                }
                continue;
            }
            JField field = resolveFieldOn(curType, seg);
            if (last) {
                deliverNestedValue(context, curObj, field, seg, taint,
                        seg, method, path);
            } else {
                Type valueType = field != null
                        ? field.getType() : hierarchyClass("java.lang.Object").getType();
                Obj next = solver.getHeapModel().getMockObj(
                        DTO_SOURCE_DESC,
                        java.util.List.of(sourcePoint, pathPrefix(segs, i + 1)),
                        valueType, true);
                deliverNestedValue(context, curObj, field, seg, next,
                        seg, method, path);
                curObj = next;
                curType = valueType;
                // bug 修复（终局阶梯轮, 2026-11-17）：命名段处理后必须把
                // 已解析 JField/段名下传给紧随的通配段（'*' 用 pendingField
                // 的类型 + GSignature 解析元素类）；置空会让 a.*.b 形态的
                // 通配段退化为 Object 元素类（warn「element type not
                // resolved」+ 元素 mock 类型错）。仅影响「命名段→通配段」
                // 相邻形态，单层/纯命名链/通配收尾逐字节不变。
                pendingField = field;
                pendingName = seg;
            }
        }
        nestedSourceInjected++;
        if (fieldSourceLogged.add(method + "|nested|" + path)) {
            logger.info("[field-source] param source nested-level: {} "
                            + "index={} path={}", method, index, path);
        }
    }

    /**
     * 值 → 当前节点字段值通道的两条投递：原生 {@code instanceField(cur, f)}
     * （f 解析失败跳过，单层注入同纪律）+ DTO 键字段单元
     * {@code dtoFieldCellOf(cur, name)}（按名键控，解析无关）。name 供
     * 单元键；f 为 null 时仅单元通道。
     */
    private void deliverNestedValue(Context context, Obj curObj, JField field,
                                    String name, Obj value,
                                    String segForLog, JMethod method,
                                    String path) {
        CSObj csCur = csManager.getCSObj(context, curObj);
        if (field != null) {
            solver.addPointsTo(
                    csManager.getInstanceField(csCur, field), value);
        } else if (name == null && nestedSourceWarned.add(method + "|"
                + path + "|" + segForLog)) {
            logger.warn("[field-source] nested: neither JField nor cell key "
                    + "resolved for segment '{}' on {} ({}) - segment "
                    + "dropped", segForLog, method, path);
            return;
        }
        String cellKey = name != null ? name : segForLog;
        MockPointer cell = KeyFieldCells.dtoFieldCellOf(
                csManager, solver.getTypeSystem(), csCur, cellKey);
        solver.addPointsTo(cell, value);
    }

    /**
     * 字段/参数类型的列表元素类：数组 → 元素类型；泛型
     * {@code List<X>} → 首类型实参（GSignature 尾段类型实参，instanceof
     * 直取，wildcard/类型变量 → 解不出 = null）。类型变量退化沿声明类
     * 不追（宁缺勿滥，warn 已在调用点）。
     */
    private static JClass resolveElementClass(Type listType,
                                              pascal.taie.language.generics.ReferenceTypeGSignature gSig) {
        pascal.taie.World world = pascal.taie.World.get();
        pascal.taie.language.classes.ClassHierarchy hierarchy =
                world.getClassHierarchy();
        if (listType instanceof pascal.taie.language.type.ArrayType at) {
            Type elem = at.elementType();
            return elem instanceof ClassType ct ? ct.getJClass() : null;
        }
        if (gSig instanceof pascal.taie.language.generics.ClassTypeGSignature cts
                && !cts.getSignatures().isEmpty()) {
            var last = cts.getSignatures()
                    .get(cts.getSignatures().size() - 1);
            if (!last.typeArgs().isEmpty()) {
                pascal.taie.language.generics.ReferenceTypeGSignature arg =
                        last.typeArgs().get(0).getGSignature();
                if (arg instanceof pascal.taie.language.generics
                        .ClassTypeGSignature argCts
                        && !argCts.getSignatures().isEmpty()) {
                    String name = (argCts.getPackageName() != null
                            ? argCts.getPackageName() + "." : "")
                            + argCts.getSignatures()
                            .get(argCts.getSignatures().size() - 1)
                            .className();
                    return hierarchy.getClass(name);
                }
            }
        }
        return null;
    }

    /** 单层属性名 → 当前类型上的 JField（沿超类链；失败 = null）。 */
    private static JField resolveFieldOn(Type type, String name) {
        if (!(type instanceof ClassType ct)) {
            return null;
        }
        for (JClass c = ct.getJClass(); c != null; c = c.getSuperClass()) {
            JField field = c.getDeclaredField(name);
            if (field != null) {
                return field;
            }
        }
        return null;
    }

    /** 类名 → JClass（缺类 = null）。 */
    private static JClass hierarchyClass(String name) {
        return pascal.taie.World.get().getClassHierarchy().getClass(name);
    }

    /** 通配/命名段的 mock 身份路径前缀（段 0..upto，'.' 连接）。 */
    private static String pathPrefix(String[] segs, int upto) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i <= upto && i < segs.length; i++) {
            if (i > 0) {
                sb.append('.');
            }
            sb.append(segs[i].trim());
        }
        return sb.toString();
    }

    /**
     * If given method contains pre-recorded {@link LoadField} statements,
     * adds corresponding taint object to LHS of the {@link LoadField}.
     */
    public void handleFieldSource(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        Set<LoadField> loads = loadedFieldSources.get(method);
        if (!loads.isEmpty()) {
            Context context = csMethod.getContext();
            loads.forEach(load -> {
                Var lhs = load.getLValue();
                // 防御性解析：符号可能无法解析
                JField field = load.getFieldRef().resolveNullable();
                if (field == null) return;
                FieldSource fieldSrc = fieldSources.get(field);
                if (fieldSrc == null) return;
                SourcePoint sourcePoint = new FieldSourcePoint(method, load, fieldSrc);
                Obj taint = manager.makeTaint(sourcePoint, fieldSrc.type(), tagOf(fieldSrc));
                solver.addVarPointsTo(context, lhs, taint);
            });
        }
    }

    /**
     * If given method contains pre-recorded {@link Invoke} statements,
     * call {@link #processCallSource} to generate taint objects.
     */
    public void handleCallSource(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        Set<Invoke> callSites = callSiteSources.get(method);
        if (!callSites.isEmpty()) {
            Context context = csMethod.getContext();
            callSites.forEach(callSite -> {
                // 防御性解析：符号可能无法解析
                JMethod callee = callSite.getMethodRef().resolveNullable();
                if (callee == null) return;
                callSources.get(callee).forEach(source ->
                        processCallSource(context, callSite, source));
            });
        }
    }
}
