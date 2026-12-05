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

import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.AnalysisOptions;

import java.util.Locale;
import java.util.Set;

/**
 * 污点类型过滤（typed-taint-filter，2026-11-12，dataease FP 轮）——
 * provenance 链过滤的静态零跳简化：不给 TaintObj 附加"经过的方法签名列表"，
 * 只在源头登记时打一个类型标签，sink 端按类型匹配。
 *
 * <h2>机制（开关 ON only）</h2>
 * <ol>
 *   <li>source 侧：taint config 的 source 条目声明 {@code taint-type} 后，
 *       {@link TaintManager#makeTaint} 用带类型的 TaintObj description
 *       （{@code TaintObj[SQL]} / {@code TaintObj[PATH]} / …）创建污点对象——
 *       类型标签活在对象身份里，随 transfer/容器/SB 链自然传播，无需路径追踪；</li>
 *   <li>sink 侧：sink 条目声明 {@code taint-type}（可逗号分隔多个接受类型）后，
 *       {@link SinkHandler#collectTaintFlows} 对进入该 sink 的污点做前缀匹配——
 *       标签不在接受集内的 TaintObj 不产生 TaintFlow。</li>
 * </ol>
 * 语义边界（保守）：typed sink 只接受标签命中集合内的污点（无标签的污点不
 * 通过 typed sink）；未声明 taint-type 的 sink 不过滤（detector 自带
 * SqliSinkProvider 等动态 sink 保持官方全通过面）。
 *
 * <p>标签来源红线（反循环）：dataease 配置的类型标注从方法签名/字段名的
 * 标识符语义域推导（sql/query/table/file/path/connection …），不与 GT 行
 * 配对。
 *
 * <p>Default OFF = byte-identical with the official jar：开关缺省/关时
 * {@link TaintManager#makeTaint} 走原 TAINT_DESC、本类全部谓词按官方
 * "TaintObj" 精确匹配短路，sink 端过滤整体旁路——即使配置带 taint-type
 * 也不改变任何对象身份与流集。
 */
public final class TypedTaintFilter {

    /** Detector-string option key; must be registered in tai-e-analyses.yml. */
    public static final String OPTION_KEY = "typed-taint-filter";

    /** Official taint descriptor string; tagged taints extend it. */
    public static final String TAINT_DESC_STRING = "TaintObj";

    private static final String TAG_OPEN = "[";

    private static final String TAG_CLOSE = "]";

    /**
     * Per-tag interned Descriptor singletons. MockObj equality keys on
     * Descriptor <em>reference</em> (Object.equals — lambdas have no value
     * equality), so a fresh lambda per makeTaint call would make every
     * retyped taint (TransferHandler's type-change path) a distinct object:
     * unbounded duplicates, heap blow-up (R1 OOM 实证 2026-11-12). Interning
     * keeps tagged-taint identity aligned with the official TAINT_DESC
     * singleton discipline: same (tag, alloc, type) ⇒ same Obj.
     */
    private static final java.util.Map<String, Descriptor> DESCRIPTORS =
            new java.util.concurrent.ConcurrentHashMap<>();

    private TypedTaintFilter() {
    }

    /**
     * Defensive parse of the switch (Boolean/String two-state, same shape as
     * {@link TaintSplitGate#enabled}); {@code null}/missing = off (official
     * behavior).
     */
    public static boolean enabled(AnalysisOptions options) {
        Object flag = options == null ? null : options.get(OPTION_KEY);
        return flag != null && !"false".equalsIgnoreCase(String.valueOf(flag));
    }

    /**
     * @return the interned descriptor for a taint of the given type tag;
     * {@code null} tag = the official untyped descriptor (callers keep
     * TAINT_DESC identity). Same tag ⇒ same Descriptor instance.
     */
    public static Descriptor descriptorFor(String tag) {
        if (tag == null) {
            return null;
        }
        return DESCRIPTORS.computeIfAbsent(normalizeTag(tag), t -> {
            String desc = TAINT_DESC_STRING + TAG_OPEN + t + TAG_CLOSE;
            return () -> desc;
        });
    }

    /**
     * @return the type tag carried by the given taint object's description
     * ({@code TaintObj[SQL]} → {@code "SQL"}), or {@code null} if the object
     * is not a taint or carries no tag (official {@code TaintObj} form).
     */
    public static String taintTagOf(Obj obj) {
        if (!(obj instanceof MockObj mockObj)) {
            return null;
        }
        String desc = mockObj.getDescriptor().string();
        if (!desc.startsWith(TAINT_DESC_STRING + TAG_OPEN)
                || !desc.endsWith(TAG_CLOSE)) {
            return null;
        }
        return desc.substring(
                TAINT_DESC_STRING.length() + TAG_OPEN.length(),
                desc.length() - TAG_CLOSE.length());
    }

    /**
     * Taint-object test by descriptor <em>prefix</em> (the cross-class-safe
     * string form, precedent {@code TaintSplitGate.isTaintObj}): exact
     * {@code TaintObj} or tagged {@code TaintObj[...]}. Identical predicate
     * to the official exact-equals when no tagged taint exists.
     */
    public static boolean isTaintDescriptor(String descString) {
        return TAINT_DESC_STRING.equals(descString)
                || (descString != null
                        && descString.startsWith(TAINT_DESC_STRING + TAG_OPEN)
                        && descString.endsWith(TAG_CLOSE));
    }

    /**
     * Sink-side type match: {@code true} when the sink is untyped (no
     * filtering) or the switch is off (caller-side guard); otherwise the
     * taint must carry a tag inside the sink's accepted set. Untagged taints
     * never pass a typed sink (strict semantics, documented above).
     */
    public static boolean passes(Obj taint, Set<String> acceptedTypes) {
        if (acceptedTypes == null || acceptedTypes.isEmpty()) {
            return true;
        }
        String tag = taintTagOf(taint);
        return tag != null && acceptedTypes.contains(tag);
    }

    /**
     * @return normalized tag token (trim + upper-case) so config spelling
     * does not silently split equivalence classes.
     */
    public static String normalizeTag(String tag) {
        return tag == null ? null : tag.trim().toUpperCase(Locale.ROOT);
    }

    // ---- 诊断日志（typed 探针轮 R1-2 排障用；上限 200 条，无开关默认静默）----

    private static final java.util.concurrent.atomic.AtomicInteger DROP_LOG_COUNT =
            new java.util.concurrent.atomic.AtomicInteger();

    private static final org.apache.logging.log4j.Logger DROP_LOGGER =
            org.apache.logging.log4j.LogManager.getLogger(TypedTaintFilter.class);

    /**
     * Logs a sink-side type-drop event (first 200 per run). Diagnostic only;
     * compiled-in but rate-limited so it cannot dominate the log.
     */
    public static void logDrop(String sinkMethod, Obj obj, String tag,
                               java.util.Set<String> accepted) {
        if (DROP_LOG_COUNT.getAndIncrement() >= 200) {
            return;
        }
        DROP_LOGGER.info("[typed-taint-drop] sink={} tag={} accepted={} obj={}",
                sinkMethod, tag, accepted, obj);
    }
}
