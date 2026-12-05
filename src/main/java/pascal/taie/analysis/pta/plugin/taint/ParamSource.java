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

import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import javax.annotation.Nullable;

/**
 * Represents sources which generate taint objects on method parameters.
 *
 * @param method   the method whose parameter are tainted.
 *                 Usually, such methods are program entry points that
 *                 receive inputs (treated as taints).
 * @param indexRef the index of the tainted reference.
 * @param type     the type of the generated taint object.
 * @param taintType optional typed-taint-filter label stamped on the taint
 *                  object description ({@code null} = official untagged form).
 * @param dtoField 字段级 source 键（组合轮, 2026-11-13；taint config 条目
 *                 {@code field: <属性名>}）。非 null 且 index 为 VAR 时，
 *                 参数变量只落一个 mock DTO 对象，污点只进该字段的读通道
 *                 （原生 instanceField + DTO 键字段单元），不标脏整个对象；
 *                 null = 官方对象级 VAR 注入，行为逐字节不变。
 */
public record ParamSource(JMethod method, IndexRef indexRef, Type type,
                          @Nullable String taintType,
                          @Nullable String dtoField)
        implements Source {

    public ParamSource(JMethod method, IndexRef indexRef, Type type) {
        this(method, indexRef, type, null);
    }

    public ParamSource(JMethod method, IndexRef indexRef, Type type,
                       @Nullable String taintType) {
        this(method, indexRef, type, taintType, null);
    }

    @Override
    public String toString() {
        String base = String.format("{ kind: \"param\", method: \"%s\", index: \"%s\", type: \"%s\"",
                method, indexRef, type);
        if (taintType != null) {
            base += ", taintType: \"" + taintType + "\"";
        }
        if (dtoField != null) {
            base += ", field: \"" + dtoField + "\"";
        }
        return base + " }";
    }
}
