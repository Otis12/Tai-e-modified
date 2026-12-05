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

package pascal.taie.analysis.pta.core.cs.selector;

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;

import java.util.Map;

/**
 * 调用点级选择性上下文选择器（粒度四件套①, 2026-11-16）。
 *
 * <p>{@link SelectiveSelector} 的表项是 {@code (method)}：表内方法在
 * <em>全部</em> 调用点 2-call、表外方法 CI。本选择器把表项加维到
 * {@code (method, callsite-set)}（{@link CallsiteScope}）：表内方法按
 * 调用点集合逐点判定——白名单形态下只有集合内的调用点（caller 容器
 * + 可选 @line 语句收窄）获得 2-call 上下文，其余调用点保持 CI；
 * 黑名单形态反之。表外方法（不在表内）恒 CI。
 *
 * <p>靶点语义（sel2call 调用点轮）：FP 承载调用点开（上下文分离阻断
 * 跨入口串扰）、真链调用点保持 CI（不引入新上下文、不丢召回）——
 * 鱼与熊掌在同方法的两类调用点间切分。
 *
 * <p>堆上下文沿 makeSelectiveSelector(cs, csMethods) 的 isCSObj=true
 * 面貌：全部对象走 delegate（与方法级 selective-2call 逐字节同 heapside）。
 * 开关缺省（无 selective-2call-callsites 选项 / 文件零可解析方法）时
 * 本选择器不会被装配 = 官方 plain selector，行为逐字节不变。
 */
class CallsiteSelectiveSelector implements ContextSelector {

    private final ContextSelector delegate;

    private final Map<JMethod, CallsiteScope> table;

    CallsiteSelectiveSelector(ContextSelector delegate,
                              Map<JMethod, CallsiteScope> table) {
        this.delegate = delegate;
        this.table = table;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        CallsiteScope scope = table.get(callee);
        if (scope == null) {
            return delegate.getEmptyContext(); // 表外方法恒 CI
        }
        if (scope.isSensitiveCallSite(
                callSite.getCallSite().getContainer(),
                callSite.getCallSite().getLineNumber())) {
            return delegate.selectContext(callSite, callee);
        }
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv,
                                 JMethod callee) {
        CallsiteScope scope = table.get(callee);
        if (scope == null) {
            return delegate.getEmptyContext(); // 表外方法恒 CI
        }
        if (scope.isSensitiveCallSite(
                callSite.getCallSite().getContainer(),
                callSite.getCallSite().getLineNumber())) {
            return delegate.selectContext(callSite, recv, callee);
        }
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return delegate.selectHeapContext(method, obj);
    }
}
