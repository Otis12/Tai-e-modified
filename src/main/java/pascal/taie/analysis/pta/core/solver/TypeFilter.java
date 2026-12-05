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

package pascal.taie.analysis.pta.core.solver;

import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.NullType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.util.function.Supplier;

/**
 * Transfer function that filters out the objects whose types are NOT
 * subtypes of specific type.
 */
public class TypeFilter implements Transfer {

    /**
     * The guard type.
     */
    private final Type type;

    private final TypeSystem typeSystem;

    private final Supplier<PointsToSet> ptsFactory;

    public TypeFilter(Type type, Solver solver) {
        this.type = type;
        this.typeSystem = solver.getTypeSystem();
        this.ptsFactory = solver::makePointsToSet;
    }

    @Override
    public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
        PointsToSet result = ptsFactory.get();
        input.objects()
                .filter(o -> isAssignable(o.getObject().getType(), type))
                .forEach(result::addObject);
        return result;
    }

    private boolean isAssignable(Type from, Type to) {
        if (from instanceof NullType) {
            return to instanceof ReferenceType;
        }
        // A class outside the class hierarchy -- a phantom class under
        // `--allow-phantom` -- has no known relationship to `to`, and
        // ClassType#getJClass() returns null for it, which the hierarchy
        // predicates dereference. Keeping the object is the sound choice:
        // filtering it out would silently drop points-to objects (and with them
        // any taint flow through an array or cast of that type).
        if (isOutsideHierarchy(from) || isOutsideHierarchy(to)) {
            return true;
        }
        return typeSystem.isSubtype(to, from);
    }

    private static boolean isOutsideHierarchy(Type type) {
        if (type instanceof ClassType classType) {
            return classType.getJClass() == null;
        }
        // An array of a phantom class is just as unresolvable: the hierarchy
        // predicates reach the base type to compare the two arrays.
        if (type instanceof ArrayType arrayType) {
            return isOutsideHierarchy(arrayType.baseType());
        }
        return false;
    }

    @Override
    public boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (!(o instanceof TypeFilter that)) {
            return false;
        }
        return type.equals(that.type);
    }

    @Override
    public int hashCode() {
        return type.hashCode();
    }
}
