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

import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * 调用点级选择性上下文的作用域表项（粒度四件套①, 2026-11-16）。
 *
 * <p>把方法级 selective-2call 的表项从 {@code (method)} 扩展到
 * {@code (method, callsite-set)}：表内方法不再整方法 2-call，而是按
 * 调用点集合逐点判定——集合内的调用点获得 2-call 上下文，集合外的
 * 调用点保持 CI（缺省白名单形态）；黑名单形态反之（集合内调用点保持
 * CI，其余 2-call）。
 *
 * <p>调用点标识沿用本引擎 scoped 机制的 caller 签名约定
 * （{@code pascal.taie.analysis.pta.plugin.taint.CallSource#callsites}
 * 同型）：条目 = caller 方法签名；可选 {@code @<line>} 后缀把条目
 * 收窄到该 caller 内的具体调用语句（语句级精度，供 FP 位点集
 * 与真链位点同容器共存时切分）。签名本身不含 '@'（全限定名 +
 * 描述符），取最后一个 '@' 切分行号安全。
 *
 * @param callsites     调用点集合（caller 签名或 {@code sig@line}）
 * @param blacklistMode true = 黑名单形态（集合内调用点 CI、其余 2-call）；
 *                      false = 白名单形态（集合内 2-call、其余 CI）
 */
public record CallsiteScope(Set<String> callsites, boolean blacklistMode) {

    /**
     * @return 该调用点（caller 容器 + 语句行号）是否应获得 2-call
     * 上下文。白名单形态 = 命中集合；黑名单形态 = 未命中集合。
     * caller 为 null（无容器，罕见）时只在黑名单形态放行。
     */
    public boolean isSensitiveCallSite(JMethod caller, int lineNumber) {
        boolean hit = caller != null && hitsAny(caller, lineNumber);
        return blacklistMode != hit;
    }

    private boolean hitsAny(JMethod caller, int lineNumber) {
        String sig = caller.getSignature();
        for (String entry : callsites) {
            if (matches(entry, sig, lineNumber)) {
                return true;
            }
        }
        return false;
    }

    /**
     * 单条目匹配：{@code sig} 形态匹配 caller 容器内的全部调用点；
     * {@code sig@line} 形态额外要求语句行号相等。
     */
    private static boolean matches(String entry, String callerSig,
                                   int lineNumber) {
        int at = entry.lastIndexOf('@');
        if (at > 0 && at < entry.length() - 1) {
            String linePart = entry.substring(at + 1);
            if (linePart.chars().allMatch(Character::isDigit)) {
                // '@' 恰在签名结束处 = 行号后缀（签名以 '>' 收尾）。
                return at == callerSig.length()
                        && entry.startsWith(callerSig)
                        && lineNumber == Integer.parseInt(linePart);
            }
        }
        return entry.equals(callerSig);
    }

    /**
     * 解析 caller 条目里的语句行号（{@code sig@line}），无行号后缀
     * 返回 -1。仅日志/诊断用。
     */
    public static int lineOf(String entry) {
        int at = entry.lastIndexOf('@');
        if (at > 0 && at < entry.length() - 1) {
            String linePart = entry.substring(at + 1);
            if (linePart.chars().allMatch(Character::isDigit)) {
                return Integer.parseInt(linePart);
            }
        }
        return -1;
    }
}
