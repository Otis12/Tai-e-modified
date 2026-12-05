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

import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import javax.annotation.Nullable;
import java.util.Set;

/**
 * Represents taint transfers between argument/base/return variables
 * caused by invocation to specific method.
 * <ul>
 *     <li>method: the method that causes taint transfer</li>
 *     <li>from: the index of "from" variable</li>
 *     <li>to: the index of "to" variable</li>
 *     <li>type: the type of the transferred taint object</li>
 * </ul>
 *
 * scoped transfer（de-st 轮, 2026-11-16）：条目级可选调用点作用域，与
 * {@link CallSource#callsites} 同型（de-cl-cx sel2call 配方先例）——
 * <ul>
 *     <li>{@code callsites}: 白名单（caller 方法签名集）；条目仅在
 *     这些 caller 方法内的调用点点火；</li>
 *     <li>{@code exclude-callsites}: 黑名单（caller 方法签名集）；条目
 *     在这些 caller 方法内的调用点不点火（黑名单优先于白名单）。</li>
 * </ul>
 * 两者缺省 = null = 全局 = 官方行为（所有调用点点火，逐字节不变）。
 * 求值单点在 {@link TransferHandler#processTransfer}（四条点火路径
 * edge / call-site-mode / ignition-edge / ignition-callsite 全汇于此）。
 *
 * <p>语句级作用域（粒度四件套④, 2026-11-16，{@code transfer-stmt-scope}
 * 开关门控，缺省关）：作用域键从 (method, caller-container) 加维到
 * (method, stmt/callsite)——
 * <ul>
 *     <li>{@code callsite-stmts}: 语句级白名单（{@code "caller sig@line"}
     *     或裸 caller 签名 = 容器内全部调用点）；</li>
 *     <li>{@code exclude-callsite-stmts}: 语句级黑名单（同型；黑名单
 *     优先于白名单，容器级黑名单优先于语句级）。</li>
 * </ul>
 * 开关关 = 两组键整体惰性（解析在场但不求值 = de-st dcd933e8 面逐字节
 * 同）；开 = 容器级判定之后再过语句级（de-at 手术清单按语句重切的承载：
 * 同容器的 −FP 语句与 −TP 语句分离）。
 */
public record TaintTransfer(JMethod method, IndexRef from, IndexRef to, Type type,
                            @Nullable Set<String> callsites,
                            @Nullable Set<String> excludeCallsites,
                            @Nullable Set<String> callsiteStmts,
                            @Nullable Set<String> excludeCallsiteStmts) {

    /**
     * Creates a global transfer, fired at all call sites (official form).
     */
    public TaintTransfer(JMethod method, IndexRef from, IndexRef to, Type type) {
        this(method, from, to, type, null, null, null, null);
    }

    /**
     * de-st dcd933e8 形态：仅容器级作用域（语句级缺省）。
     */
    public TaintTransfer(JMethod method, IndexRef from, IndexRef to, Type type,
                         @Nullable Set<String> callsites,
                         @Nullable Set<String> excludeCallsites) {
        this(method, from, to, type, callsites, excludeCallsites, null, null);
    }

    /**
     * @return true if this transfer should fire at a call site contained
     * in the given caller (container) method — container-level scope only
     * (dcd933e8 semantics; statement-level sets ignored).
     */
    public boolean matchesCallSite(JMethod caller) {
        if (excludeCallsites != null && !excludeCallsites.isEmpty()
                && caller != null
                && excludeCallsites.contains(caller.getSignature())) {
            return false;
        }
        if (callsites == null || callsites.isEmpty()) {
            return true;
        }
        return caller != null && callsites.contains(caller.getSignature());
    }

    /**
     * Full-scope evaluation at one call site: container-level sets first
     * (existing semantics, untouched), then the statement-level sets when
     * (and only when) {@code stmtScopeEnabled} is on — switch off makes
     * both stmt sets inert (byte-identical with the dcd933e8 face even
     * when the config carries the keys).
     */
    public boolean matchesCallSite(Invoke callSite, boolean stmtScopeEnabled) {
        JMethod caller = callSite.getContainer();
        if (excludeCallsites != null && !excludeCallsites.isEmpty()
                && caller != null
                && excludeCallsites.contains(caller.getSignature())) {
            return false;
        }
        if (callsites != null && !callsites.isEmpty()
                && (caller == null
                || !callsites.contains(caller.getSignature()))) {
            return false;
        }
        if (stmtScopeEnabled) {
            if (excludeCallsiteStmts != null && !excludeCallsiteStmts.isEmpty()
                    && matchesStmtSet(excludeCallsiteStmts, callSite, caller)) {
                return false;
            }
            if (callsiteStmts != null && !callsiteStmts.isEmpty()
                    && !matchesStmtSet(callsiteStmts, callSite, caller)) {
                return false;
            }
        }
        return true;
    }

    private static boolean matchesStmtSet(Set<String> stmts, Invoke callSite,
                                          JMethod caller) {
        if (caller == null) {
            return false;
        }
        String sig = caller.getSignature();
        int line = callSite.getLineNumber();
        for (String entry : stmts) {
            int at = entry.lastIndexOf('@');
            if (at > 0 && at < entry.length() - 1
                    && entry.substring(at + 1).chars()
                    .allMatch(Character::isDigit)) {
                if (sig.equals(entry.substring(0, at))
                        && line == Integer.parseInt(entry.substring(at + 1))) {
                    return true;
                }
            } else if (sig.equals(entry)) {
                return true; // 裸签名 = 容器内全部调用点
            }
        }
        return false;
    }

    @Override
    public String toString() {
        String base = String.format("{ method: \"%s\", from: \"%s\", to: \"%s\", type: \"%s\"",
                method, from, to, type);
        if (callsites != null) {
            base += ", callsites: " + callsites;
        }
        if (excludeCallsites != null) {
            base += ", exclude-callsites: " + excludeCallsites;
        }
        if (callsiteStmts != null) {
            base += ", callsite-stmts: " + callsiteStmts;
        }
        if (excludeCallsiteStmts != null) {
            base += ", exclude-callsite-stmts: " + excludeCallsiteStmts;
        }
        return base + " }";
    }
}
