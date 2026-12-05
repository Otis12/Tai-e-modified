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
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Sets;

import java.util.Collections;
import java.util.Set;

/**
 * Manages taint objects.
 */
public class TaintManager {

    private static final Descriptor TAINT_DESC = () -> "TaintObj";

    /**
     * typed-taint-filter 轮（2026-11-12）：官方描述串（本类所有 isTaint 判定
     * 的前缀基线）。带类型标签的污点用 "TaintObj[&lt;TAG&gt;]" 形态，见
     * {@link TypedTaintFilter}。
     */
    public static final String TAINT_DESC_STRING = "TaintObj";

    private final HeapModel heapModel;

    /**
     * provenance-tracking 开关（2026-11-12，默认关）：开时污点对象以
     * {@link ProvenanceTaintObj} 分配（携带 ProvenancePlugin 单调追加的
     * 流经方法链）；关时走官方 MockObj 形态 = 官方行为逐字节同一。与
     * typed-taint-filter 正交：类型标签活在 description，provenance 链
     * 活在子类字段，可叠加。
     */
    private final boolean provenanceTracking;

    private final Set<Obj> taintObjs = Sets.newHybridSet();

    public TaintManager(HeapModel heapModel) {
        this(heapModel, false);
    }

    public TaintManager(HeapModel heapModel, boolean provenanceTracking) {
        this.heapModel = heapModel;
        this.provenanceTracking = provenanceTracking;
    }

    /**
     * Makes a taint object for given source point and type.
     *
     * @param sourcePoint where the taint is generated
     * @param type        type of the taint object
     * @return the taint object for given source and type.
     */
    public Obj makeTaint(SourcePoint sourcePoint, Type type) {
        return makeTaint(sourcePoint, type, null);
    }

    /**
     * typed-taint-filter 轮（2026-11-12）：带类型标签的污点创建。{@code tag}
     * 为 null 时与官方 2-arg 形态逐字节同一（同一 TAINT_DESC 身份）；非 null
     * 时 description 带类型前缀（"TaintObj[SQL]"），标签随对象身份传播。
     * 开关关闭时 SourceHandler 侧恒传 null，本方法不改变官方行为。
     *
     * @param sourcePoint where the taint is generated
     * @param type        type of the taint object
     * @param tag         typed-taint-filter 类型标签（null = 官方无标签形态）
     * @return the taint object for given source and type.
     */
    public Obj makeTaint(SourcePoint sourcePoint, Type type, String tag) {
        Descriptor desc = tag == null
                ? TAINT_DESC
                : TypedTaintFilter.descriptorFor(tag);
        Obj taint = provenanceTracking
                ? heapModel.getMockObj(new ProvenanceTaintObj(desc, sourcePoint, type, false))
                : heapModel.getMockObj(desc, sourcePoint, type, false);
        taintObjs.add(taint);
        return taint;
    }

    /**
     * @return true if given obj represents a taint object, otherwise false.
     *         typed-taint-filter：官方精确 equals 放宽为描述串前缀匹配
     *         （"TaintObj" 或 "TaintObj[&lt;TAG&gt;]"）——无标签污点（官方
     *         形态）下谓词逐字节同官方。
     */
    public boolean isTaint(Obj obj) {
        return obj instanceof MockObj mockObj &&
                TypedTaintFilter.isTaintDescriptor(
                        mockObj.getDescriptor().string());
    }

    /**
     * @return the source point of given taint object.
     * @throws AnalysisException if given object is not a taint object.
     */
    public SourcePoint getSourcePoint(Obj obj) {
        if (isTaint(obj)) {
            return (SourcePoint) obj.getAllocation();
        }
        throw new AnalysisException(obj + " is not a taint object");
    }

    /**
     * @return all taint objects generated via this manager.
     */
    public Set<Obj> getTaintObjs() {
        return Collections.unmodifiableSet(taintObjs);
    }
}
