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
import java.util.Set;

/**
 * Represents sources which generates taint objects at method calls.
 *
 * @param method    the method that generates taint object at call site.
 * @param indexRef  the index of the tainted reference at the call site.
 * @param type      type of the generated taint object.
 * @param callsites optional whitelist of caller method signatures where this
 *                  source is activated; {@code null} or empty means all call
 *                  sites (default behavior).
 * @param taintType optional typed-taint-filter label stamped on the taint
 *                  object description ({@code null} = official untagged form).
 */
public record CallSource(JMethod method, IndexRef indexRef, Type type,
                         @Nullable Set<String> callsites,
                         @Nullable String taintType)
        implements Source {

    /**
     * Creates a call source activated at all call sites.
     */
    public CallSource(JMethod method, IndexRef indexRef, Type type) {
        this(method, indexRef, type, null, null);
    }

    /**
     * Creates a call source activated at all call sites, with the given
     * typed-taint-filter label.
     */
    public CallSource(JMethod method, IndexRef indexRef, Type type,
                      String taintType) {
        this(method, indexRef, type, null, taintType);
    }

    /**
     * @return true if this source should be activated at a call site
     * contained in the given caller method. Sources without a
     * {@code callsites} whitelist are activated everywhere.
     */
    public boolean matchesCaller(JMethod caller) {
        if (callsites == null || callsites.isEmpty()) {
            return true;
        }
        return caller != null && callsites.contains(caller.getSignature());
    }

    @Override
    public String toString() {
        String base = String.format("{ kind: \"call\", method: \"%s\", index: \"%s\", type: \"%s\"",
                method, indexRef, type);
        if (taintType != null) {
            base += ", taintType: \"" + taintType + "\"";
        }
        if (callsites == null) {
            return base + " }";
        }
        return base + ", callsites: " + callsites + " }";
    }
}
