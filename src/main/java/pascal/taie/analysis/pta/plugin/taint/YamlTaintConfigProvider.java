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

import com.fasterxml.jackson.core.JsonParser;
import com.fasterxml.jackson.core.ObjectCodec;
import com.fasterxml.jackson.databind.DeserializationContext;
import com.fasterxml.jackson.databind.JsonDeserializer;
import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.module.SimpleModule;
import com.fasterxml.jackson.databind.node.ArrayNode;
import com.fasterxml.jackson.dataformat.yaml.YAMLFactory;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.pta.plugin.util.InvokeUtils;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.SignatureMatcher;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Set;
import java.util.stream.Stream;

import static pascal.taie.analysis.pta.plugin.taint.IndexRef.ARRAY_SUFFIX;

public class YamlTaintConfigProvider extends TaintConfigProvider {

    private static final Logger logger = LogManager.getLogger(YamlTaintConfigProvider.class);

    private String path;

    public YamlTaintConfigProvider(ClassHierarchy hierarchy, TypeSystem typeSystem) {
        super(hierarchy, typeSystem);
    }

    /**
     * Sets path where the taint analysis configuration is loaded.
     * If the path is a file, then loads config from the file;
     * if the path is a directory, then loads all YAML files in the directory
     * and merge them as the result.
     *
     * @param path the path
     */
    public void setPath(String path) {
        this.path = path;
    }

    /**
     * @throws pascal.taie.config.ConfigException if failed to load the config
     */
    @Override
    public TaintConfig get() {
        ObjectMapper mapper = new ObjectMapper(new YAMLFactory());
        SimpleModule module = new SimpleModule();
        module.addDeserializer(TaintConfig.class,
                new YamlTaintConfigProvider.Deserializer(matcher, typeSystem));
        mapper.registerModule(module);
        File file = new File(path);
        logger.info("Loading taint config from {}", file.getAbsolutePath());
        if (file.isFile()) {
            return loadSingle(mapper, file);
        } else if (file.isDirectory()) {
            // if file is a directory, then load all YAML files
            // in the directory and merge them as the result
            TaintConfig[] result = new TaintConfig[]{ TaintConfig.EMPTY };
            try (Stream<Path> paths = Files.walk(file.toPath())) {
                paths.filter(YamlTaintConfigProvider::isYAML)
                        .map(p -> loadSingle(mapper, p.toFile()))
                        .forEach(tc -> result[0] = result[0].mergeWith(tc));
                return result[0];
            } catch (IOException e) {
                throw new ConfigException("Failed to load taint config from " + file, e);
            }
        } else {
            throw new ConfigException(path + " is neither a file nor a directory");
        }
    }

    /**
     * Loads taint config from a single file.
     */
    private static TaintConfig loadSingle(ObjectMapper mapper, File file) {
        try {
            return mapper.readValue(file, TaintConfig.class);
        } catch (IOException e) {
            throw new ConfigException("Failed to load taint config from " + file, e);
        }
    }

    private static boolean isYAML(Path path) {
        String pathStr = path.toString();
        return pathStr.endsWith(".yml") || pathStr.endsWith(".yaml");
    }

    /**
     * Deserializer for {@link TaintConfig}.
     */
    private static class Deserializer extends JsonDeserializer<TaintConfig> {

        private final SignatureMatcher matcher;

        private final TypeSystem typeSystem;


        private Deserializer(SignatureMatcher matcher, TypeSystem typeSystem) {
            this.matcher = matcher;
            this.typeSystem = typeSystem;
        }

        @Override
        public TaintConfig deserialize(JsonParser p, DeserializationContext ctxt)
                throws IOException {
            ObjectCodec oc = p.getCodec();
            JsonNode node = oc.readTree(p);
            List<Source> sources = deserializeSources(node.get("sources"));
            List<Sink> sinks = deserializeSinks(node.get("sinks"));
            List<TaintTransfer> transfers = deserializeTransfers(node.get("transfers"));
            List<ParamSanitizer> sanitizers = deserializeSanitizers(node.get("sanitizers"));
            List<PhantomSink> phantomSinks = deserializePhantomSinks(node.get("sinks"));
            JsonNode callSiteNode = node.get("call-site-mode");
            boolean callSiteMode = (callSiteNode != null && callSiteNode.asBoolean());
            return new TaintConfig(
                    sources, sinks, transfers, sanitizers, phantomSinks, callSiteMode);
        }

        /**
         * Deserializes a {@link JsonNode} (assume it is an {@link ArrayNode})
         * to a list of {@link Source}.
         *
         * @param node the node to be deserialized
         * @return list of deserialized {@link Source}
         */
        private List<Source> deserializeSources(JsonNode node) {
            if (node instanceof ArrayNode arrayNode) {
                List<Source> result = new ArrayList<>();
                for (JsonNode elem : arrayNode) {
                    JsonNode sourceKind = elem.get("kind");
                    List<? extends Source> sources;
                    if (sourceKind != null) {
                        sources = switch (sourceKind.asText()) {
                            case "call" -> deserializeCallSources(elem);
                            case "param" -> deserializeParamSources(elem);
                            case "field" -> deserializeFieldSources(elem);
                            default -> {
                                logger.warn("Unknown source kind \"{}\" in {}",
                                        sourceKind.asText(), elem.toString());
                                yield List.of();
                            }
                        };
                    } else {
                        logger.warn("Ignore {} due to missing source \"kind\"",
                                elem.toString());
                        sources = List.of();
                    }
                    result.addAll(sources);
                }
                return Collections.unmodifiableList(result);
            } else {
                // if node is not an instance of ArrayNode, just return an empty set.
                return List.of();
            }
        }

        private List<CallSource> deserializeCallSources(JsonNode node) {
            String methodSig = node.get("method").asText();
            JsonNode callsitesNode = node.get("callsites");
            Set<String> callsites = null;
            if (callsitesNode != null && callsitesNode.isArray()) {
                callsites = pascal.taie.util.collection.Sets.newSet();
                for (JsonNode cs : callsitesNode) {
                    callsites.add(cs.asText());
                }
            }
            Set<String> finalCallsites = callsites;
            String taintType = optionalTaintType(node.get("taint-type"));
            List<CallSource> result = matcher.getMethods(methodSig).stream().map(method -> {
                IndexRef indexRef = toIndexRef(method, node.get("index").asText());
                JsonNode typeNode = node.get("type");
                Type type = (typeNode != null)
                        ? typeSystem.getType(typeNode.asText())
                        // type not given, retrieve it from method signature
                        : getMethodType(method, indexRef.index());
                return new CallSource(method, indexRef, type, finalCallsites, taintType);
            }).toList();
            if (result.isEmpty()) {
                // if we do not find matched methods with the signature
                // given in config file, just ignore it.
                logger.warn("Cannot find source method '{}'", methodSig);
            }
            return result;
        }

        private List<ParamSource> deserializeParamSources(JsonNode node) {
            String methodSig = node.get("method").asText();
            String taintType = optionalTaintType(node.get("taint-type"));
            List<ParamSource> result = matcher.getMethods(methodSig).stream().map(method -> {
                IndexRef indexRef = toIndexRef(method, node.get("index").asText());
                JsonNode typeNode = node.get("type");
                Type type = (typeNode != null)
                        ? typeSystem.getType(typeNode.asText())
                        // type not given, retrieve it from method signature
                        : getMethodType(method, indexRef.index());
                // 字段级 source 键（组合轮, 2026-11-13）：条目可选
                // {@code field: <属性名>}。缺省 = null = 官方对象级注入，
                // 行为逐字节不变。
                JsonNode fieldNode = node.get("field");
                String dtoField = (fieldNode != null
                        && !fieldNode.asText().isBlank())
                        ? fieldNode.asText().trim() : null;
                return new ParamSource(method, indexRef, type, taintType,
                        dtoField);
            }).toList();
            if (result.isEmpty()) {
                // if we do not find matched methods with the signature
                // given in config file, just ignore it.
                logger.warn("Cannot find source method '{}'", methodSig);
            }
            return result;
        }

        private List<FieldSource> deserializeFieldSources(JsonNode node) {
            String fieldSig = node.get("field").asText();
            String taintType = optionalTaintType(node.get("taint-type"));
            List<FieldSource> result = matcher.getFields(fieldSig).stream().map(field -> {
                JsonNode typeNode = node.get("type");
                Type type = (typeNode != null)
                        ? typeSystem.getType(typeNode.asText())
                        : field.getType(); // type not given, use field type
                return new FieldSource(field, type, taintType);
            }).toList();
            if (result.isEmpty()) {
                // if we do not find matched fields with the signature
                // given in config file, just ignore it.
                logger.warn("Cannot find source field '{}'", fieldSig);
            }
            return result;
        }

        /**
         * @return corresponding type of index for the method.
         */
        private static Type getMethodType(JMethod method, int index) {
            return switch (index) {
                case InvokeUtils.BASE -> method.getDeclaringClass().getType();
                case InvokeUtils.RESULT -> method.getReturnType();
                default -> method.getParamType(index);
            };
        }

        /**
         * Deserializes a {@link JsonNode} (assume it is an {@link ArrayNode})
         * to a list of {@link Sink}.
         *
         * @param node the node to be deserialized
         * @return list of deserialized {@link Sink}
         */
        private List<Sink> deserializeSinks(JsonNode node) {
            if (node instanceof ArrayNode arrayNode) {
                List<Sink> result = new ArrayList<>();
                for (JsonNode elem : arrayNode) {
                    String methodSig = elem.get("method").asText();
                    Type valueType = optionalType(elem.get("value-type"));
                    boolean appContainerOnly = optionalFlag(elem.get("app-container-only"));
                    Set<String> taintTypes = optionalTaintTypes(elem.get("taint-type"));
                    List<Sink> sinks = matcher.getMethods(methodSig).stream().map(method -> {
                        IndexRef indexRef = toIndexRef(method, elem.get("index").asText());
                        return new Sink(method, indexRef, valueType, appContainerOnly, taintTypes);
                    }).toList();
                    if (sinks.isEmpty()) {
                        // if we do not find matched methods with the signature
                        // given in config file, just ignore it.
                        logger.warn("Cannot find sink method '{}'", methodSig);
                    }
                    result.addAll(sinks);
                }
                return Collections.unmodifiableList(result);
            } else {
                // if node is not an instance of ArrayNode, just return an empty set.
                return List.of();
            }
        }

        private Type optionalType(JsonNode node) {
            if (node == null) {
                return null;
            }
            Type type = typeSystem.getType(node.asText());
            if (type == null) {
                logger.warn("Unknown type '{}' in taint config filter; ignoring", node.asText());
            }
            return type;
        }

        private boolean optionalFlag(JsonNode node) {
            return node != null && node.asBoolean(false);
        }

        /**
         * typed-taint-filter（2026-11-12）：source 条目的类型标签
         * ({@code taint-type: SQL}）。缺省 = null = 官方无标签形态。
         */
        private String optionalTaintType(JsonNode node) {
            if (node == null) {
                return null;
            }
            String raw = node.asText();
            return raw.isBlank() ? null : TypedTaintFilter.normalizeTag(raw);
        }

        /**
         * typed-taint-filter（2026-11-12）：sink 条目的接受类型集合
         * ({@code taint-type: SQL} 或逗号分隔 {@code taint-type: QUERY,TABLE}）。
         * 缺省 = null = 不过滤（官方行为）。
         */
        private Set<String> optionalTaintTypes(JsonNode node) {
            String raw = optionalTaintType(node);
            if (raw == null) {
                return null;
            }
            Set<String> types = pascal.taie.util.collection.Sets.newSet();
            for (String token : raw.split("[,;]")) {
                if (!token.isBlank()) {
                    types.add(TypedTaintFilter.normalizeTag(token));
                }
            }
            return types.isEmpty() ? null : types;
        }

        /**
         * Deserializes a {@link JsonNode} (assume it is an {@link ArrayNode})
         * to a list of {@link Sink}.
         *
         * @param node the node to be deserialized
         * @return list of deserialized {@link Sink}
         */
        private List<PhantomSink> deserializePhantomSinks(JsonNode node) {
            if (node instanceof ArrayNode arrayNode) {
                List<PhantomSink> result = new ArrayList<>();
                Set<String> seen = pascal.taie.util.collection.Sets.newSet();
                List<JClass> classList = World.get().getClassHierarchy().applicationClasses().toList();
                for (JClass jClass: classList) {
                    if (jClass.isPhantom()) {
                        continue;
                    }
                    for (JMethod jMethod : jClass.getDeclaredMethods()) {
                        if (jMethod.isAbstract()) {
                            continue;
                        }
                        IR methodIR = jMethod.getIR();
                        List<Stmt> stmts = methodIR.getStmts();
                        for (Stmt stmt : stmts) {
                            if (stmt instanceof Invoke il) {
                                if (il.getInvokeExp() instanceof InvokeDynamic) {
                                    continue;
                                }
                                String invokeMethodSignature = il.getInvokeExp().getMethodRef().getSubsignature().toString();
                                String invokeMethodClassName = il.getInvokeExp().getMethodRef().getDeclaringClass().getName();
                                String invokeMethodFullSig = invokeMethodClassName + ": " + invokeMethodSignature;
                                for (JsonNode elem : arrayNode) {
                                    String methodSig = elem.get("method").asText();
                                    if (matcher.getMethods(methodSig).isEmpty() && methodSig.contains(invokeMethodFullSig)) {
                                        boolean appContainerOnly = optionalFlag(elem.get("app-container-only"));
                                        if (appContainerOnly && !jMethod.isApplication()) {
                                            continue;
                                        }
                                        int index = InvokeUtils.toInt(elem.get("index").asText());
                                        Type valueType = optionalType(elem.get("value-type"));
                                        if (valueType != null) {
                                            pascal.taie.ir.exp.Var arg = InvokeUtils.getVar(il, index);
                                            if (arg == null || !typeSystem.isSubtype(valueType, arg.getType())) {
                                                continue;
                                            }
                                        }
                                        MockJMethod mockJMethod = new MockJMethod(
                                                il.getInvokeExp().getMethodRef(),
                                                pascal.taie.util.collection.Sets.newSet(),
                                                il);
                                        if (index >= 0 && index >= il.getInvokeExp().getArgCount()){
                                            logger.error("PhantomSink: wrong index!\n<{}>, index: {}", mockJMethod.toString(), index);
                                        }
                                        IndexRef indexRef = new IndexRef(IndexRef.Kind.VAR, index, null);
                                        PhantomSink phantomSink = new PhantomSink(mockJMethod, indexRef, valueType, appContainerOnly);
                                        // Dedupe per (call site, index): PhantomSink.toString() is
                                        // identical for every call site of the same signature, so
                                        // keying on it kept only the first matching invoke and
                                        // silently dropped the rest (e.g. a tainted
                                        // addAttribute call sitting behind an untainted one in
                                        // the same controller never got checked).
                                        if (seen.add(System.identityHashCode(il) + "#" + index)) {
                                            result.add(phantomSink);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }


//                List<Sink> tkMybatisSinks = AddTkMybatisSinkHandler.addTkMybatis();
//
//                result.addAll(tkMybatisSinks);
//                List<Sink> mybatisSinks = AddMybatisSinkHandler.AddMybatisSink();
//                result.addAll(mybatisSinks);
//                for(int i = 0;i < result.size();i++){
//                    System.out.println("---" + result.get(i));
//                }
                return result;
            } else {
                // if node is not an instance of ArrayNode, just return an empty set.
                return List.of();
            }
        }

        /**
         * Deserializes a {@link JsonNode} (assume it is an {@link ArrayNode})
         * to a list of {@link TaintTransfer}.
         *
         * @param node the node to be deserialized
         * @return list of deserialized {@link TaintTransfer}
         */
        private List<TaintTransfer> deserializeTransfers(JsonNode node) {
            if (node instanceof ArrayNode arrayNode) {
                List<TaintTransfer> result = new ArrayList<>();
                for (JsonNode elem : arrayNode) {
                    String methodSig = elem.get("method").asText();
                    // scoped transfer（de-st 轮, 2026-11-16）：条目级可选
                    // 调用点作用域，与 CallSource 的 callsites 键同型
                    // （caller 方法签名白名单）+ 黑名单键 exclude-callsites。
                    // 两者缺省 = null = 全局 = 官方行为，逐字节不变。
                    // 语句级键（粒度四件套④, 2026-11-16）：callsite-stmts /
                    // exclude-callsite-stmts（"caller sig@line" 或裸签名）。
                    // 解析恒在场；求值由 TransferHandler 的
                    // transfer-stmt-scope 开关门控（关 = 惰性 = dcd933e8 面）。
                    Set<String> scopeCallers = toCallerSignatureSet(elem.get("callsites"));
                    Set<String> excludedCallers =
                            toCallerSignatureSet(elem.get("exclude-callsites"));
                    Set<String> scopeStmts =
                            toCallerSignatureSet(elem.get("callsite-stmts"));
                    Set<String> excludedStmts =
                            toCallerSignatureSet(elem.get("exclude-callsite-stmts"));
                    List<TaintTransfer> transfers = matcher.getMethods(methodSig).stream().map(method -> {
                        IndexRef from = toIndexRef(method, elem.get("from").asText());
                        IndexRef to = toIndexRef(method, elem.get("to").asText());
                        JsonNode typeNode = elem.get("type");
                        Type type;
                        if (typeNode != null) {
                            type = typeSystem.getType(typeNode.asText());
                        } else {
                            // type not given, retrieve it from method signature
                            Type varType = getMethodType(method, to.index());
                            type = switch (to.kind()) {
                                case VAR -> varType;
                                case ARRAY -> ((ArrayType) varType).elementType();
                                // container content read: the element type is
                                // unknown at config time, so taints keep the
                                // type of the target variable (e.g., result).
                                case ELEMENT -> varType;
                                case FIELD -> to.field().getType();
                            };
                        }
                        return new TaintTransfer(method, from, to, type,
                                scopeCallers, excludedCallers,
                                scopeStmts, excludedStmts);
                    }).toList();
                    if (transfers.isEmpty()) {
                        // if we do not find matched methods with the signature
                        // given in config file, just ignore it.
                        logger.warn("Cannot find taint-transfer method '{}'", methodSig);
                    }
                    result.addAll(transfers);
                }
                return Collections.unmodifiableList(result);
            } else {
                // if node is not an instance of ArrayNode, just return an empty set.
                return List.of();
            }
        }

        /**
         * scoped transfer 作用域解析（de-st 轮, 2026-11-16）：caller 方法
         * 签名数组 → 集合（{@link CallSource#callsites} 同型同键）。
         * 节点缺省/非数组 = null = 无作用域（全局点火，官方行为）。
         */
        private static Set<String> toCallerSignatureSet(JsonNode node) {
            if (node == null || !node.isArray() || node.isEmpty()) {
                return null;
            }
            Set<String> signatures = pascal.taie.util.collection.Sets.newSet();
            for (JsonNode sig : node) {
                signatures.add(sig.asText());
            }
            return signatures;
        }

        private IndexRef toIndexRef(JMethod method, String text) {
            IndexRef.Kind kind;
            String indexStr;
            if (text.endsWith(ARRAY_SUFFIX)) {
                indexStr = text.substring(0, text.length() - ARRAY_SUFFIX.length());
                Type suffixType = getMethodType(method, InvokeUtils.toInt(indexStr));
                if (suffixType instanceof ArrayType) {
                    kind = IndexRef.Kind.ARRAY;
                } else if (suffixType instanceof ReferenceType) {
                    // container content access ("base[*]" on a Collection/Map
                    // receiver): methods cannot be declared on array types, so
                    // a [*] suffix on a non-array reference type denotes the
                    // container's pseudo element node.
                    kind = IndexRef.Kind.ELEMENT;
                } else {
                    throw new ConfigException(
                            "Expected: array or reference type, given: " + suffixType);
                }
            } else if (text.contains(".")) {
                kind = IndexRef.Kind.FIELD;
                indexStr = text.substring(0, text.indexOf('.'));
            } else {
                kind = IndexRef.Kind.VAR;
                indexStr = text;
            }
            int index = InvokeUtils.toInt(indexStr);
            Type varType = getMethodType(method, index);
            JField field = null;
            switch (kind) {
                case ARRAY -> {
                    if (!(varType instanceof ArrayType)) {
                        throw new ConfigException(
                                "Expected: array type, given: " + varType);
                    }
                }
                case FIELD -> {
                    String fieldName = text.substring(text.indexOf('.') + 1);
                    if (varType instanceof ClassType classType) {
                        JClass clazz = classType.getJClass();
                        while (clazz != null) {
                            field = clazz.getDeclaredField(fieldName);
                            if (field != null) {
                                break;
                            }
                            clazz = clazz.getSuperClass();
                        }
                    }
                    if (field == null) {
                        throw new ConfigException("Cannot find field '"
                                + fieldName + "' in type " + varType);
                    }
                }
            }
            return new IndexRef(kind, index, field);
        }

        /**
         * Deserializes a {@link JsonNode} (assume it is an {@link ArrayNode})
         * to a list of {@link Sanitizer}.
         *
         * @param node the node to be deserialized
         * @return list of deserialized {@link Sanitizer}.
         */
        private List<ParamSanitizer> deserializeSanitizers(JsonNode node) {
            if (node instanceof ArrayNode arrayNode) {
                List<ParamSanitizer> result = new ArrayList<>();
                for (JsonNode elem : arrayNode) {
                    String methodSig = elem.get("method").asText();
                    List<ParamSanitizer> sanitizers = matcher.getMethods(methodSig).stream().map(method -> {
                        int index = InvokeUtils.toInt(elem.get("index").asText());
                        return new ParamSanitizer(method, index);
                    }).toList();
                    if (sanitizers.isEmpty()) {
                        logger.warn("Cannot find sanitizer method '{}'", methodSig);
                    }
                    result.addAll(sanitizers);
                }
                return Collections.unmodifiableList(result);
            } else {
                // if node is not an instance of ArrayNode, just return an empty set.
                return List.of();
            }
        }
    }

}
