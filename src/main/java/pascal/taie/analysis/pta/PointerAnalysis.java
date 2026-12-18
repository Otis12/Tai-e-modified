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

package pascal.taie.analysis.pta;

import org.apache.logging.log4j.Level;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.cs.selector.CallsiteScope;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelectorFactory;
import pascal.taie.analysis.pta.core.heap.AllocationSiteBasedModel;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.solver.CutShortcutSolver;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.SummarySolver;
import pascal.taie.analysis.pta.plugin.AnalysisTimer;
import pascal.taie.analysis.pta.plugin.ClassInitializer;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.EntryPointHandler;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.ReferenceHandler;
import pascal.taie.analysis.pta.plugin.ResultProcessor;
import pascal.taie.analysis.pta.plugin.ThreadHandler;
import pascal.taie.analysis.pta.plugin.container.ContainerAccessHandler;
import pascal.taie.analysis.pta.plugin.container.MakeDefaultContainerConfig;
import pascal.taie.analysis.pta.plugin.exception.ExceptionAnalysis;
import pascal.taie.analysis.pta.plugin.field.FieldAccessHandler;
import pascal.taie.analysis.pta.plugin.invokedynamic.InvokeDynamicAnalysis;
import pascal.taie.analysis.pta.plugin.invokedynamic.Java9StringConcatHandler;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaAnalysis;
import pascal.taie.analysis.pta.plugin.localflow.LocalFlowHandler;
import pascal.taie.analysis.pta.plugin.natives.NativeModeller;
import pascal.taie.analysis.pta.plugin.reflection.ReflectionAnalysis;
import pascal.taie.analysis.pta.plugin.taint.TaintAnalysis;
import pascal.taie.analysis.pta.toolkit.CollectionMethods;
import pascal.taie.analysis.pta.toolkit.mahjong.Mahjong;
import pascal.taie.analysis.pta.toolkit.scaler.Scaler;
import pascal.taie.analysis.pta.toolkit.zipper.Zipper;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.Timer;

import java.io.IOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

public class PointerAnalysis extends ProgramAnalysis<PointerAnalysisResult> {

    private static final Logger logger = LogManager.getLogger(PointerAnalysis.class);

    public static final String ID = "pta";

    public PointerAnalysis(AnalysisConfig config) {
        super(config);
    }

    @Override
    public PointerAnalysisResult analyze() {
        AnalysisOptions options = getOptions();
        HeapModel heapModel = new AllocationSiteBasedModel(options);
        ContextSelector selector = null;
        String advanced = options.getString("advanced");
        String cs = options.getString("cs");
        String codesummary = options.getString("codesummary");
        String algorithm = options.getString("algorithm");
//        String codesummary = "1";

        // 调用点级 selective-2call（粒度四件套①, 2026-11-16，缺省关）：
        // 选项 = 配置文件路径，表项 (method, callsite-set)。开关不在场 /
        // 文件缺失 / 零可解析方法 = selector 保持 null = 走下方原有
        // advanced/plain 路径（官方行为逐字节不变）。与方法级
        // selective-2call 同置时本选项优先（gf0 臂撤除方法级表、g1 臂
        // 换调用点级表，两者不同时在场）。
        String callsiteScopes = options.has("selective-2call-callsites")
                ? options.getString("selective-2call-callsites") : null;
        if (callsiteScopes != null && !callsiteScopes.isBlank()) {
            Map<JMethod, CallsiteScope> table =
                    loadCallsiteScopeTable(callsiteScopes);
            if (!table.isEmpty()) {
                selector = ContextSelectorFactory
                        .makeCallsiteSelectiveSelector(cs, table);
                logger.info("Selective 2-call (callsite level): {} scoped "
                        + "methods from {}", table.size(), callsiteScopes);
            }
        }

        if (selector == null && advanced != null) {
            if (advanced.equals("collection")) {
                selector = ContextSelectorFactory.makeSelectiveSelector(cs,
                        new CollectionMethods(World.get().getClassHierarchy()).get());
            } else if (advanced.startsWith("selective-2call=")) {
                String configPath = advanced.substring("selective-2call=".length());
                Set<JMethod> methods = loadSelectiveMethods(configPath);
                if (!methods.isEmpty()) {
                    boolean inheritHelpers = options.has("selective-2call-inherit-helpers")
                            && options.getBoolean("selective-2call-inherit-helpers");
                    selector = ContextSelectorFactory.makeSelectiveSelector(
                            cs, methods, inheritHelpers);
                    if (inheritHelpers) {
                        logger.info("Selective 2-call: {} methods (1-hop helper context inheritance ON)",
                                methods.size());
                    }
                }
            } else {
                // run context-insensitive analysis as pre-analysis
                PointerAnalysisResult preResult = runAnalysis(heapModel,
                        ContextSelectorFactory.makeCISelector(), codesummary, algorithm);
                if (advanced.startsWith("scaler")) {
                    selector = Timer.runAndCount(() -> ContextSelectorFactory
                                    .makeGuidedSelector(Scaler.run(preResult, advanced)),
                            "Scaler", Level.INFO);
                } else if (advanced.startsWith("zipper")) {
                    selector = Timer.runAndCount(() -> ContextSelectorFactory
                                    .makeSelectiveSelector(cs, Zipper.run(preResult, advanced)),
                            "Zipper", Level.INFO);
                } else if (advanced.equals("mahjong")) {
                    heapModel = Timer.runAndCount(() -> Mahjong.run(preResult, options),
                            "Mahjong", Level.INFO);
                } else {
                    throw new IllegalArgumentException(
                            "Illegal advanced analysis argument: " + advanced);
                }
            }
        }


        if (selector == null) {
            selector = ContextSelectorFactory.makePlainSelector(cs);
        }
        return runAnalysis(heapModel, selector, codesummary, algorithm);
    }

    private PointerAnalysisResult runAnalysis(HeapModel heapModel,
                                              ContextSelector selector,
                                              String codesummary,
                                              String algorithm) {
        AnalysisOptions options = getOptions();
        Solver solver;
        // The initialization of some Plugins may read the fields in solver,
        // e.g., contextSelector or csManager, thus we initialize Plugins
        // after setting all other fields of solver.

        if ("cutshortcut".equals(algorithm)) {
            CutShortcutSolver cutSolver =
                    new CutShortcutSolver(options, heapModel, selector, new MapBasedCSManager());
            String presetPath = options.getString("cutshortcut-methods-file");
            if (presetPath != null && !presetPath.isBlank()) {
                cutSolver.presetCutMethods(loadSelectiveMethods(presetPath,
                        "Cutshortcut preset"));
            }
            solver = cutSolver;
        } else if(codesummary.equals("codesummary")) {
            solver = new SummarySolver(options, heapModel, selector, new MapBasedCSManager());
        } else {
            solver = new DefaultSolver(options, heapModel, selector, new MapBasedCSManager());
        }

        setPlugin(solver, options, algorithm);
        solver.solve();
        return solver.getResult();
    }

    private static void setPlugin(Solver solver, AnalysisOptions options, String algorithm) {
        CompositePlugin plugin = new CompositePlugin();
        // add builtin plugins
        // To record elapsed time precisely, AnalysisTimer should be added at first.
        plugin.addPlugin(
                new AnalysisTimer(),
                new EntryPointHandler(),
                new ClassInitializer(),
                new ThreadHandler(),
                new NativeModeller()
                // ExceptionAnalysis disabled for memory optimization
                // Uncomment if you need exception flow tracking in taint analysis
                // new ExceptionAnalysis()
        );
        int javaVersion = World.get().getOptions().getJavaVersion();
        if (javaVersion < 9) {
            // current reference handler doesn't support Java 9+
            plugin.addPlugin(new ReferenceHandler());
        }
        if (javaVersion >= 8) {
            plugin.addPlugin(new LambdaAnalysis());
        }
        if (javaVersion >= 9) {
            plugin.addPlugin(new Java9StringConcatHandler());
        }
        if (options.getString("reflection-inference") != null ||
                options.getString("reflection-log") != null) {
            plugin.addPlugin(new ReflectionAnalysis());
        }
        if (options.getBoolean("handle-invokedynamic") &&
                InvokeDynamicAnalysis.useMethodHandle()) {
            plugin.addPlugin(new InvokeDynamicAnalysis());
        }
        if (options.getString("taint-config") != null
                || !((List<String>) options.get("taint-config-providers")).isEmpty()) {
            plugin.addPlugin(new TaintAnalysis());
        }
        if ("cutshortcut".equals(algorithm)) {
            // TEMP-DIAG option: comma list of trio plugins to exclude
            // (localflow|fieldaccess|containeraccess) — bisecting which
            // auxiliary mechanism loses taint flows. Not for production.
            String exclude = options.getString("cutshortcut-exclude");
            java.util.Set<String> skip = new java.util.HashSet<>();
            if (exclude != null && !exclude.isBlank()) {
                for (String item : exclude.split(",")) {
                    skip.add(item.strip());
                }
            }
            MakeDefaultContainerConfig.make();
            if (!skip.contains("localflow")) {
                plugin.addPlugin(new LocalFlowHandler());
            }
            if (!skip.contains("fieldaccess")) {
                plugin.addPlugin(new FieldAccessHandler());
            }
            if (!skip.contains("containeraccess")) {
                plugin.addPlugin(new ContainerAccessHandler());
            }
        }
        plugin.addPlugin(new ResultProcessor());
        // add plugins specified in options
        // noinspection unchecked
        addPlugins(plugin, (List<String>) options.get("plugins"));
        // connects plugins and solver
        plugin.setSolver(solver);
        solver.setPlugin(plugin);
    }

    private static void addPlugins(CompositePlugin plugin,
                                   List<String> pluginClasses) {
        for (String pluginClass : pluginClasses) {
            try {
                Class<?> clazz = Class.forName(pluginClass);
                Constructor<?> ctor = clazz.getConstructor();
                Plugin newPlugin = (Plugin) ctor.newInstance();
                plugin.addPlugin(newPlugin);
            } catch (ClassNotFoundException e) {
                throw new ConfigException(
                        "Plugin class " + pluginClass + " is not found");
            } catch (IllegalAccessException | NoSuchMethodException e) {
                throw new AnalysisException("Failed to get constructor of " +
                        pluginClass + ", does the plugin class" +
                        " provide a public non-arg constructor?");
            } catch (InvocationTargetException | InstantiationException e) {
                throw new AnalysisException(
                        "Failed to create plugin instance for " + pluginClass, e);
            }
        }
    }

    private static Set<JMethod> loadSelectiveMethods(String configPath) {
        return loadSelectiveMethods(configPath, "Selective 2-call");
    }

    /**
     * Loads the callsite-level selective 2-call table (granularity piece 1,
     * option {@code selective-2call-callsites}, default off).
     *
     * <p>Flat line file, one table entry per line:
     * <pre>
     * # whitelist (default): callsites in the set get the 2-call context,
     * # all other callsites of the method stay CI
     * &lt;callee sig&gt; = &lt;caller sig&gt;[,&lt;caller sig&gt;...]
     * # blacklist ('!' prefix): callsites in the set stay CI, all other
     * # callsites of the method get 2-call
     * !&lt;callee sig&gt; = &lt;caller sig&gt;[,...]
     * </pre>
     * A caller entry may carry a {@code @<line>} suffix to scope the entry
     * to one call statement (statement-level precision). Caller sets follow
     * the {@code CallSource#callsites} convention (caller method signatures).
     * Missing file / zero resolvable methods = empty table = selector stays
     * the official plain one (byte-identical behavior).
     */
    public static Map<JMethod, CallsiteScope> loadCallsiteScopeTable(
            String configPath) {
        Map<JMethod, CallsiteScope> table = new java.util.LinkedHashMap<>();
        if (configPath == null || configPath.isBlank()) {
            return table;
        }
        Path path = Path.of(configPath);
        if (!Files.exists(path)) {
            logger.warn("Callsite selective 2-call config not found: {}",
                    configPath);
            return table;
        }
        try {
            List<String> lines = Files.readAllLines(path);
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            int scoped = 0;
            for (String line : lines) {
                String trimmed = line.trim();
                if (trimmed.isEmpty() || trimmed.startsWith("#")) {
                    continue;
                }
                boolean blacklist = trimmed.startsWith("!");
                if (blacklist) {
                    trimmed = trimmed.substring(1).trim();
                }
                int eq = trimmed.indexOf('=');
                if (eq <= 0) {
                    logger.warn("Callsite selective 2-call: malformed line "
                            + "(expected '<method>[!] = <callsites>'): {}", line);
                    continue;
                }
                String methodSig = trimmed.substring(0, eq).trim();
                JMethod method = hierarchy.getMethod(methodSig);
                if (method == null) {
                    logger.warn("Callsite selective 2-call: method not "
                            + "found: {}", methodSig);
                    continue;
                }
                Set<String> callsites = new HashSet<>();
                for (String cs : trimmed.substring(eq + 1).split(",")) {
                    String entry = cs.trim();
                    if (!entry.isEmpty()) {
                        callsites.add(entry);
                    }
                }
                if (callsites.isEmpty()) {
                    logger.warn("Callsite selective 2-call: empty callsite "
                            + "set for {}", methodSig);
                    continue;
                }
                table.put(method, new CallsiteScope(callsites, blacklist));
                scoped++;
            }
            logger.info("Selective 2-call (callsite level): loaded {} "
                    + "scoped methods from {}", scoped, configPath);
            return table;
        } catch (IOException e) {
            logger.error("Failed to read callsite selective 2-call config: "
                    + "{}", configPath, e);
            return Map.of();
        }
    }

    /**
     * Loads the {@code ignored-methods-file} option: the same {@code methods:}
     * YAML list format as the selective 2-call file.
     *
     * <p>The solvers call this from {@code initialize()}, <em>before</em>
     * {@code plugin.onStart()}, so the ignore set is complete before any
     * plugin adds entry points: {@code Solver.addEntryPoint} refuses entry
     * semantics for ignored methods, and without the eager load a plugin that
     * registers the file late (e.g. IgnoreMethodsFilePlugin mounted after the
     * entry-point plugins) would void the ignore for entry-point bodies.
     */
    public static Set<JMethod> loadIgnoredMethodsFile(String configPath) {
        if (configPath == null || configPath.isBlank()) {
            return Set.of();
        }
        return loadSelectiveMethods(configPath, "Ignored methods");
    }

    /**
     * Loads the selective transfer-ignition whitelist file (probe option
     * {@code transfer-ignition-file}). Called from {@code TransferHandler}'s
     * constructor, which runs after the {@code World} is built, so signature
     * resolution against the class hierarchy is safe there.
     *
     * <p>Format (flat line style, same quoting convention as the
     * ignored-methods file; three optional sections):
     * <pre>
     * methods:            # ignite everywhere (blanket-style whitelist)
     *   - "&lt;sig&gt;"
     * methods-scoped:     # ignite only when the call site's container
     *   - "&lt;sig&gt;"     # matches one of the containers: entries below
     * containers:
     *   - "&lt;container sig&gt;"
     * </pre>
     */
    public static IgnitionWhitelist loadIgnitionWhitelistFile(String configPath) {
        if (configPath == null || configPath.isBlank()) {
            return IgnitionWhitelist.BLANKET;
        }
        Path path = Path.of(configPath);
        if (!Files.exists(path)) {
            logger.warn("Ignition whitelist config not found: {}", configPath);
            return IgnitionWhitelist.BLANKET;
        }
        try {
            List<String> lines = Files.readAllLines(path);
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            Set<JMethod> global = new HashSet<>();
            Set<JMethod> scoped = new HashSet<>();
            Set<JMethod> containers = new HashSet<>();
            String section = null;
            for (String line : lines) {
                String trimmed = line.trim();
                if (trimmed.startsWith("methods-scoped:")) {
                    section = "scoped";
                    continue;
                }
                if (trimmed.startsWith("methods:")) {
                    section = "global";
                    continue;
                }
                if (trimmed.startsWith("containers:")) {
                    section = "containers";
                    continue;
                }
                if (trimmed.startsWith("- ") && section != null) {
                    String sig = trimmed.substring(2).trim();
                    if (sig.startsWith("\"") && sig.endsWith("\"")) {
                        sig = sig.substring(1, sig.length() - 1);
                    }
                    JMethod method = hierarchy.getMethod(sig);
                    if (method == null) {
                        logger.warn("Ignition whitelist: method not found: {}", sig);
                        continue;
                    }
                    switch (section) {
                        case "global" -> global.add(method);
                        case "scoped" -> scoped.add(method);
                        default -> containers.add(method);
                    }
                } else if (!trimmed.isEmpty() && !trimmed.startsWith("#")
                        && trimmed.endsWith(":")) {
                    section = null;
                }
            }
            logger.info("Ignition whitelist: loaded {} global + {} scoped "
                    + "signatures ({} containers) from {}",
                    global.size(), scoped.size(), containers.size(), configPath);
            return new IgnitionWhitelist(global, scoped, containers);
        } catch (IOException e) {
            logger.error("Failed to read ignition whitelist config: {}", configPath, e);
            return IgnitionWhitelist.BLANKET;
        }
    }

    /**
     * Selective ignition policy: {@code global} signatures ignite at every
     * call site; {@code scoped} signatures ignite only at call sites whose
     * container is listed in {@code containers}. All sets empty = blanket
     * (fire every registered signature), preserving the behavior face of the
     * ignition probe jars.
     */
    public record IgnitionWhitelist(Set<JMethod> global,
                                    Set<JMethod> scoped,
                                    Set<JMethod> containers) {

        public static final IgnitionWhitelist BLANKET =
                new IgnitionWhitelist(Set.of(), Set.of(), Set.of());

        public boolean isBlanket() {
            return global.isEmpty() && scoped.isEmpty();
        }

        public boolean allows(JMethod signature, JMethod container) {
            if (isBlanket()) {
                return true;
            }
            return global.contains(signature)
                    || (scoped.contains(signature)
                            && containers.contains(container));
        }
    }

    private static Set<JMethod> loadSelectiveMethods(String configPath, String label) {
        Path path = Path.of(configPath);
        if (!Files.exists(path)) {
            logger.warn("{} config not found: {}", label, configPath);
            return Set.of();
        }
        try {
            List<String> lines = Files.readAllLines(path);
            ClassHierarchy hierarchy = World.get().getClassHierarchy();
            Set<JMethod> result = new HashSet<>();
            boolean inMethods = false;
            for (String line : lines) {
                String trimmed = line.trim();
                if (trimmed.startsWith("methods:")) {
                    inMethods = true;
                    continue;
                }
                if (inMethods && trimmed.startsWith("- ")) {
                    String sig = trimmed.substring(2).trim();
                    if (sig.startsWith("\"") && sig.endsWith("\"")) {
                        sig = sig.substring(1, sig.length() - 1);
                    }
                    JMethod method = hierarchy.getMethod(sig);
                    if (method != null) {
                        result.add(method);
                    } else {
                        logger.warn("Selective 2-call: method not found: {}", sig);
                    }
                } else if (inMethods && !trimmed.isEmpty() && !trimmed.startsWith("#")) {
                    break;
                }
            }
            logger.info("{}: loaded {} methods from {}",
                    label, result.size(), configPath);
            return result;
        } catch (IOException e) {
            logger.error("Failed to read selective 2-call config: {}", configPath, e);
            return Set.of();
        }
    }
}
