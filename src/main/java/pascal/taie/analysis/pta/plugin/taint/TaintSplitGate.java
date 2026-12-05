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

import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MergedObj;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.Transfer;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.AnalysisOptions;

/**
 * Taint-vs-merged-object gate for the {@code taint-aware-split} probe
 * (2026-11-11, dataease PATH-EXPORT/PATH-FONT FP 簇).
 *
 * <h2>Root cause being addressed</h2>
 *
 * With {@code merge-string-objects}/{@code merge-string-builders} on, every
 * {@code java.lang.String} allocation/constant in the whole program collapses
 * into one {@link MergedObj} (same for builders). A variable that receives a
 * {@code TaintObj} typically <em>also</em> points to that merged object (e.g.
 * a phi of tainted and constant strings). From there the taint enters the
 * <em>per-object access nodes of the merged object</em> —
 * {@code instanceField(MergedObj, f)} / {@code arrayIndex(MergedObj)} — and
 * every clean reader of <em>any</em> string's field/element (they all resolve
 * to the same merged-keyed node) picks the taint up. That is the identity
 * smear: 污点通过堆对象身份涂抹到干净路径.
 *
 * <h2>What the gate does (switch ON only)</h2>
 *
 * Taint objects may not <em>enter</em> merged-keyed per-object access nodes.
 * All such entries funnel through two chokepoints, both gated here:
 * <ol>
 *   <li>{@code DefaultSolver#addPFGEdge}: every edge whose target is an
 *       {@link InstanceField}/{@link ArrayIndex} keyed by a merged object
 *       gets its transfer wrapped so that {@code TaintObj}s are filtered from
 *       the input before the original transfer runs (identity edges drop
 *       taints, rewrite edges produce nothing because no taint survives the
 *       input filter; clean objects pass and keep the PTA structure — call
 *       graph, reachability — unchanged);</li>
 *   <li>{@code SourceHandler#addArrayFieldTaint}: field/array-kind sources
 *       write taint directly into per-object nodes via
 *       {@code solver.addPointsTo}, bypassing PFG edges — those writes skip
 *       merged-keyed nodes when the switch is on.</li>
 * </ol>
 *
 * <p>Monotonicity note: the switch is read once before solving; gate behavior
 * is a pure function of the edge target, so it cannot flap mid-run. Nothing
 * is ever removed from any points-to set — the gate only prevents
 * <em>new</em> taint entries into merged-keyed nodes, and the shadow objects
 * the companion plugin ({@code org.fudan.secsys.plugins.TaintAwareSplitPlugin})
 * hangs onto taint-receiving variables are additive-only. True flows that
 * legitimately route through a merged-keyed node are traded away — that is
 * the measured trade this probe exists to price (dataease oracle recall
 * 11/11 rows is the red line).
 *
 * <p>Default OFF = byte-identical with the official jar: every helper below
 * short-circuits on the switch and the two gated call sites are the only
 * behavioral difference.
 */
public final class TaintSplitGate {

    /** Detector-string option key; must be registered in tai-e-analyses.yml. */
    public static final String OPTION_KEY = "taint-aware-split";

    /**
     * Descriptor of the per-(variable, source) shadow objects created by the
     * companion plugin. The shadow is deliberately <em>not</em> taint-visible
     * ({@link #isTaintObj} does not match it): making it sink-visible with a
     * distinct identity would double-count (source, sink) flow pairs at
     * {@code SinkHandler} (SourcePoint record equality is what dedups them
     * today), and making it identical to the original taint is impossible
     * ({@code MockObj} dedup keys on (desc, alloc, type)).
     */
    public static final Descriptor SHADOW_DESC = () -> "taint-shadow-of-merged";

    private static final String TAINT_DESC_STRING = "TaintObj";

    private static final String JAVA_LANG_STRING = "java.lang.String";

    private TaintSplitGate() {
    }

    /**
     * Defensive parse of the switch: the detector string may deliver it as
     * {@link Boolean} or {@link String} depending on the option parser path;
     * {@code null}/missing = off (official behavior).
     */
    public static boolean enabled(AnalysisOptions options) {
        Object flag = options == null ? null : options.get(OPTION_KEY);
        return flag != null && !"false".equalsIgnoreCase(String.valueOf(flag));
    }

    /**
     * Taint-object test by descriptor <em>string</em> (the cross-class-safe
     * form — {@code Descriptor} instances are unequal lambdas; string match
     * is the established precedent in {@code TaintProvenanceDebug}).
     * typed-taint-filter（2026-11-12）：放宽为前缀匹配以覆盖带类型标签的
     * "TaintObj[&lt;TAG&gt;]" 形态；无标签污点下谓词逐字节同官方精确匹配。
     */
    public static boolean isTaintObj(Obj obj) {
        return obj instanceof MockObj mockObj
                && TypedTaintFilter.isTaintDescriptor(mockObj.getDescriptor().string());
    }

    /**
     * @param obj heap object to test
     * @return true if {@code obj} is a {@link MergedObj} (the merge-string /
     * merge-builder identity-collapse product).
     */
    public static boolean isMergedObj(Obj obj) {
        return obj instanceof MergedObj;
    }

    /**
     * @return true if {@code obj} is the {@code java.lang.String}-typed
     * merged object (the merge-string-objects product named by the probe's
     * root-cause analysis). Companion-plugin shadow typing targets.
     */
    public static boolean isMergedStringObj(Obj obj) {
        return obj instanceof MergedObj mergedObj
                && JAVA_LANG_STRING.equals(mergedObj.getType().getName());
    }

    /**
     * @return true if {@code pointer} is a per-object access node
     * (instance field / array index) keyed by a merged object — the nodes
     * taint must not enter while the switch is on.
     */
    public static boolean isMergedNodeTarget(Pointer pointer) {
        if (pointer instanceof InstanceField instanceField) {
            return instanceField.getBase().getObject() instanceof MergedObj;
        }
        if (pointer instanceof ArrayIndex arrayIndex) {
            return arrayIndex.getArray().getObject() instanceof MergedObj;
        }
        return false;
    }

    /**
     * Wraps {@code inner} so that taint objects are filtered from the input
     * before it reaches a merged-keyed node. Non-merged targets pass
     * {@code inner} through untouched, so the wrapper is identity for the
     * whole program except merged-keyed node targets.
     */
    public static Transfer gate(Pointer target, Transfer inner, Solver solver) {
        if (!isMergedNodeTarget(target)) {
            return inner;
        }
        return (edge, input) -> {
            PointsToSet clean = solver.makePointsToSet();
            input.objects()
                    .filter(csObj -> !isTaintObj(csObj.getObject()))
                    .forEach(clean::addObject);
            // Compose, don't replace: the inner transfer may carry semantics
            // beyond identity (TypeFilter on casts, taint rewrite rules);
            // feeding it the taint-free input preserves those semantics for
            // the clean objects while the taints never reach it.
            return inner.apply(edge, clean);
        };
    }
}
