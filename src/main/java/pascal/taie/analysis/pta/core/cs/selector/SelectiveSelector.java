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
import pascal.taie.ir.IR;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.VoidType;

import java.util.HashMap;
import java.util.Map;
import java.util.function.Predicate;

/**
 * Selective context selector which applies context sensitivity
 * for part of methods and objects.
 */
class SelectiveSelector implements ContextSelector {

    private static final int MAX_INHERIT_HELPER_STMTS = 350;
    private static final int MAX_FACTORY_STMTS = 60;
    private static final int MAX_CTOR_STMTS = 40;
    private static final int MAX_FLUENT_STMTS = 15;
    private static final int MAX_BEAN_COPY_WRAPPER_STMTS = 25;
    private static final int MAX_BUILDER_FACTORY_STMTS = 25;
    private static final int MAX_PURE_ACCESSOR_STMTS = 6;

    /**
     * Delegate context selector.
     */
    private final ContextSelector delegate;

    /**
     * Predicate for whether a method should be analyzed with context sensitivity.
     */
    private final Predicate<JMethod> isCSMethod;

    /**
     * Predicate for whether an object should be analyzed with context sensitivity.
     */
    private final Predicate<Obj> isCSObj;

    /**
     * Optional 1-hop bounded helper context inheritance (default false).
     */
    private final boolean inheritHelpers;

    /**
     * Cross-class lightweight factory / Lombok @Builder / value-object context transport
     * (passes existing non-empty caller context unchanged; mathematically bounded).
     */
    private final boolean inheritFactories;

    private final Map<JMethod, Boolean> inheritableCache;
    private final Map<JMethod, Boolean> factoryCache;
    private final Map<JMethod, Boolean> beanCopyWrapperCache;
    private final Map<JMethod, Boolean> builderFactoryCache;
    private final Map<JMethod, Boolean> pureAccessorCache;

    SelectiveSelector(ContextSelector delegate,
                      Predicate<JMethod> isCSMethod, Predicate<Obj> isCSObj) {
        this(delegate, isCSMethod, isCSObj, false);
    }

    SelectiveSelector(ContextSelector delegate,
                      Predicate<JMethod> isCSMethod, Predicate<Obj> isCSObj,
                      boolean inheritHelpers) {
        this.delegate = delegate;
        this.isCSMethod = isCSMethod;
        this.isCSObj = isCSObj;
        this.inheritHelpers = inheritHelpers;
        this.inheritFactories = inheritHelpers
                && Boolean.parseBoolean(System.getProperty("wca.selective.factory.inherit", "true"));
        this.inheritableCache = inheritHelpers ? new HashMap<>() : null;
        this.factoryCache = inheritFactories ? new HashMap<>() : null;
        this.beanCopyWrapperCache = inheritHelpers ? new HashMap<>() : null;
        this.builderFactoryCache = inheritFactories ? new HashMap<>() : null;
        this.pureAccessorCache = inheritFactories ? new HashMap<>() : null;
    }

    /**
     * Compact Builder-pattern / Lombok {@code @Builder} allocator factories
     * ({@code static *Builder builder()} or {@code *Builder.build()}): 0-arg
     * application methods with {@code <= 25} stmts containing a {@code New} allocation.
     * Receiving call-site + heap context prevents all builder sites in the app from
     * collapsing into a single shared builder/built-record heap object.
     */
    private boolean isCompactBuilderFactory(JMethod callee) {
        if (builderFactoryCache == null || !callee.isApplication()
                || callee.isStaticInitializer() || callee.isAbstract() || callee.isNative()
                || callee.getParamCount() != 0) {
            return false;
        }
        String mName = callee.getName();
        boolean isBuilderStatic = callee.isStatic() && "builder".equals(mName);
        boolean isBuildInst = !callee.isStatic() && "build".equals(mName)
                && callee.getDeclaringClass().getName().endsWith("Builder");
        if (!isBuilderStatic && !isBuildInst) {
            return false;
        }
        return builderFactoryCache.computeIfAbsent(callee, m -> {
            try {
                if (m.getReturnType() instanceof PrimitiveType || m.getReturnType() instanceof VoidType) {
                    return false;
                }
                IR ir = m.getIR();
                if (ir == null || ir.getStmts().size() > MAX_BUILDER_FACTORY_STMTS) {
                    return false;
                }
                boolean hasNew = false;
                int invokes = 0;
                for (Stmt stmt : ir.getStmts()) {
                    if (stmt instanceof New) {
                        hasNew = true;
                    } else if (stmt instanceof Invoke) {
                        invokes++;
                    }
                }
                return hasNew && invokes <= 2;
            } catch (Exception e) {
                return false;
            }
        });
    }

    /**
     * Pure field getter / setter / fluent builder mutator ({@code <= 6} stmts, 0 calls):
     * when invoked on a receiver object that already carries a non-empty heap context
     * (e.g., an isolated Builder or value-record allocation), reusing {@code recv.getContext()}
     * preserves per-instance field isolation at O(1) cost per heap-contexted object without
     * introducing any new call edges or allocations.
     */
    private boolean isCompactPureAccessor(JMethod callee) {
        if (pureAccessorCache == null || !callee.isApplication()
                || callee.isStatic() || callee.isConstructor()
                || callee.isStaticInitializer() || callee.isAbstract() || callee.isNative()) {
            return false;
        }
        return pureAccessorCache.computeIfAbsent(callee, m -> {
            try {
                IR ir = m.getIR();
                if (ir == null || ir.getStmts().size() > MAX_PURE_ACCESSOR_STMTS) {
                    return false;
                }
                for (Stmt stmt : ir.getStmts()) {
                    if (stmt instanceof Invoke || stmt instanceof New) {
                        return false;
                    }
                }
                return true;
            } catch (Exception e) {
                return false;
            }
        });
    }

    /**
     * Compact application wrappers directly delegating to reflective bean-property copiers
     * (Spring/Hutool/Apache {@code copyProperties}) receive 2-call context automatically so
     * field-sensitive bean-copy modeling never merges unrelated callers' source/target beans.
     */
    private boolean isCompactBeanCopyWrapper(JMethod callee) {
        if (beanCopyWrapperCache == null || !callee.isApplication()
                || callee.isStaticInitializer() || callee.isAbstract() || callee.isNative()) {
            return false;
        }
        return beanCopyWrapperCache.computeIfAbsent(callee, m -> {
            try {
                IR ir = m.getIR();
                if (ir == null || ir.getStmts().size() > MAX_BEAN_COPY_WRAPPER_STMTS) {
                    return false;
                }
                for (Stmt stmt : ir.getStmts()) {
                    if (stmt instanceof Invoke inv && !inv.isDynamic()) {
                        var ref = inv.getInvokeExp().getMethodRef();
                        if ("copyProperties".equals(ref.getName())) {
                            String cls = ref.getDeclaringClass().getName();
                            if ("org.springframework.beans.BeanUtils".equals(cls)
                                    || "cn.hutool.core.bean.BeanUtil".equals(cls)
                                    || "org.apache.commons.beanutils.BeanUtils".equals(cls)
                                    || "org.apache.commons.beanutils.PropertyUtils".equals(cls)) {
                                return true;
                            }
                        }
                    }
                }
                return false;
            } catch (Exception e) {
                return false;
            }
        });
    }

    private boolean isLightweightFactoryOrBuilder(JMethod callee) {
        if (!inheritFactories) {
            return false;
        }
        return factoryCache.computeIfAbsent(callee, m -> {
            try {
                IR ir = m.getIR();
                if (ir == null) {
                    return false;
                }
                var stmts = ir.getStmts();
                int n = stmts.size();
                if (n > MAX_FACTORY_STMTS) {
                    return false;
                }
                boolean hasNew = false;
                int invokeCount = 0;
                for (Stmt stmt : stmts) {
                    if (stmt instanceof New) {
                        hasNew = true;
                    } else if (stmt instanceof Invoke) {
                        invokeCount++;
                    }
                }
                // 1. Lightweight factory / Lombok @Builder allocator (builder(), build(), of(), create())
                boolean refReturn = !(m.getReturnType() instanceof PrimitiveType)
                        && !(m.getReturnType() instanceof VoidType);
                if (hasNew && refReturn && invokeCount <= 3) {
                    return true;
                }
                // 2. Lightweight value-object / builder constructor (<init>)
                if (m.isConstructor() && n <= MAX_CTOR_STMTS && invokeCount <= 2) {
                    return true;
                }
                // 3. Pure field getter / setter / fluent builder mutator (no nested calls)
                return n <= MAX_FLUENT_STMTS && invokeCount == 0;
            } catch (Exception e) {
                return false;
            }
        });
    }

    private boolean canInheritContext(CSCallSite callSite, JMethod callee) {
        if (!inheritHelpers) {
            return false;
        }
        Context callerCtx = callSite.getContext();
        if (callerCtx == null || callerCtx.getLength() == 0) {
            return false;
        }
        if (!callee.isApplication() || callee.isStaticInitializer()
                || callee.isAbstract() || callee.isNative()) {
            return false;
        }
        CSMethod container = callSite.getContainer();
        if (container == null) {
            return false;
        }
        JMethod caller = container.getMethod();
        if (!isCSMethod.test(caller)
                && !caller.getDeclaringClass().equals(callee.getDeclaringClass())) {
            return isLightweightFactoryOrBuilder(callee);
        }
        return inheritableCache.computeIfAbsent(callee, m -> {
            try {
                IR ir = m.getIR();
                return ir != null && ir.getStmts().size() <= MAX_INHERIT_HELPER_STMTS;
            } catch (Exception e) {
                return false;
            }
        });
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        if (isCSMethod.test(callee) || isCompactBeanCopyWrapper(callee) || isCompactBuilderFactory(callee)) {
            CSMethod container = callSite.getContainer();
            if (container != null && container.getMethod().equals(callee)
                    && callSite.getContext().getLength() > 0) {
                return callSite.getContext();
            }
            return delegate.selectContext(callSite, callee);
        }
        return canInheritContext(callSite, callee)
                ? callSite.getContext()
                : delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        if (isCSMethod.test(callee) || isCompactBeanCopyWrapper(callee) || isCompactBuilderFactory(callee)) {
            CSMethod container = callSite.getContainer();
            if (container != null && container.getMethod().equals(callee)
                    && callSite.getContext().getLength() > 0) {
                return callSite.getContext();
            }
            return delegate.selectContext(callSite, recv, callee);
        }
        if (recv != null && recv.getContext().getLength() > 0 && isCompactPureAccessor(callee)) {
            return recv.getContext();
        }
        return canInheritContext(callSite, callee)
                ? callSite.getContext()
                : delegate.getEmptyContext();
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        if (isCSObj.test(obj)) {
            return delegate.selectHeapContext(method, obj);
        }
        if (method != null && method.getContext().getLength() > 0
                && isCompactBuilderFactory(method.getMethod())) {
            return delegate.selectHeapContext(method, obj);
        }
        return delegate.getEmptyContext();
    }
}
