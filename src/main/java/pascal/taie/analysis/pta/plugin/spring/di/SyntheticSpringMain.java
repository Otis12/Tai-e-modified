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

package pascal.taie.analysis.pta.plugin.spring.di;

import pascal.taie.language.annotation.AnnotationHolder;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JClassBuilder;
import pascal.taie.language.classes.JClassLoader;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Modifier;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.generics.ClassGSignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.language.type.VoidType;

import javax.annotation.Nullable;
import java.util.Collection;
import java.util.EnumSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;

/**
 * Provides a synthetic container method for Spring-managed invocations.
 *
 * <p>Upstream Tai-e builds this class through the Java frontend's
 * {@code PhantomClassSource} / {@code PhantomClassBuilder}. This fork is built on
 * the Soot frontend, so the class is assembled directly from
 * {@link JClass#build(JClassBuilder)} and a minimal {@link JClassLoader} that
 * resolves the synthetic class name.</p>
 */
final class SyntheticSpringMain {

    private static final String CLASS_NAME =
            "pascal.taie.analysis.pta.plugin.spring.SyntheticSpring";

    private static final String SIMPLE_NAME = "SyntheticSpring";

    private static final Subsignature MAIN_SUBSIGNATURE =
            Subsignature.get("void main(java.lang.String[])");

    private SyntheticSpringMain() {
    }

    static JMethod getOrCreate(ClassHierarchy hierarchy, TypeSystem typeSystem) {
        return hierarchy.allClasses()
                .filter(jClass -> jClass.getName().equals(CLASS_NAME))
                .map(jClass -> jClass.getDeclaredMethod(MAIN_SUBSIGNATURE))
                .filter(Objects::nonNull)
                .findFirst()
                .orElseGet(() -> create(hierarchy, typeSystem));
    }

    private static JMethod create(ClassHierarchy hierarchy,
                                  TypeSystem typeSystem) {
        SyntheticClassLoader loader = new SyntheticClassLoader();
        JClass syntheticClass = new JClass(loader, CLASS_NAME);
        loader.bind(syntheticClass);
        JMethod main = new JMethod(
                syntheticClass,
                "main",
                EnumSet.of(Modifier.PUBLIC, Modifier.STATIC, Modifier.SYNTHETIC),
                List.of(typeSystem.getArrayType(
                        typeSystem.getClassType(ClassNames.STRING), 1)),
                VoidType.VOID,
                List.of(),
                null,
                AnnotationHolder.emptyHolder(),
                List.of(AnnotationHolder.emptyHolder()),
                List.of("args"),
                null);
        syntheticClass.build(new SyntheticClassBuilder(typeSystem, loader, main));
        hierarchy.addClass(syntheticClass);
        return main;
    }

    /**
     * Resolves the synthetic class; every other lookup misses, which is what
     * {@link ClassType#getJClass()} expects for a class that is not on the
     * analyzed class path.
     */
    private static final class SyntheticClassLoader implements JClassLoader {

        private JClass syntheticClass;

        void bind(JClass jClass) {
            this.syntheticClass = jClass;
        }

        @Override
        public JClass loadClass(String name) {
            return CLASS_NAME.equals(name) ? syntheticClass : null;
        }

        @Override
        public Collection<JClass> getLoadedClasses() {
            return syntheticClass == null ? List.of() : List.of(syntheticClass);
        }
    }

    private static final class SyntheticClassBuilder implements JClassBuilder {

        private final TypeSystem typeSystem;

        private final JClassLoader loader;

        private final JMethod main;

        private SyntheticClassBuilder(TypeSystem typeSystem, JClassLoader loader,
                                      JMethod main) {
            this.typeSystem = typeSystem;
            this.loader = loader;
            this.main = main;
        }

        @Override
        public void build(JClass jclass) {
            jclass.build(this);
        }

        @Override
        public Set<Modifier> getModifiers() {
            return EnumSet.of(Modifier.PUBLIC, Modifier.SYNTHETIC);
        }

        @Override
        public String getSimpleName() {
            return SIMPLE_NAME;
        }

        @Override
        public ClassType getClassType() {
            return typeSystem.getClassType(loader, CLASS_NAME);
        }

        @Override
        public JClass getSuperClass() {
            return typeSystem.getClassType(ClassNames.OBJECT).getJClass();
        }

        @Override
        public Collection<JClass> getInterfaces() {
            return List.of();
        }

        @Override
        public JClass getOuterClass() {
            return null;
        }

        @Override
        public Collection<JField> getDeclaredFields() {
            return List.of();
        }

        @Override
        public Collection<JMethod> getDeclaredMethods() {
            return List.of(main);
        }

        @Override
        public AnnotationHolder getAnnotationHolder() {
            return AnnotationHolder.emptyHolder();
        }

        @Override
        public boolean isApplication() {
            return true;
        }

        @Override
        public boolean isPhantom() {
            return true;
        }

        @Nullable
        @Override
        public ClassGSignature getGSignature() {
            return null;
        }
    }
}
