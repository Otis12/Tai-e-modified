/*
 * Tai-e: A Static Analysis Framework for Java
 */

package pascal.taie.analysis.pta.plugin.taint;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.dataformat.yaml.YAMLFactory;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;

import java.io.File;
import java.io.IOException;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Sink-side provenance filter (污点 provenance 链 · sink 端过滤, 2026-11-12).
 *
 * <p>Despite the historic name, this is not a solver {@code Plugin}: there
 * is no per-taint-flow solver callback to intercept. The interception point
 * is the taint flow collection in {@link SinkHandler} (the
 * "onTaintFlow/sink 触发点" of TaintAnalysis): for every (taint, sink) pair
 * about to be reported, this filter tests whether the taint's provenance
 * chain contains a method signature <em>relevant to that sink family</em>.
 * Irrelevant flows are suppressed (not reported) — suppression happens only
 * here, never during propagation (provenance monotonicity: chains are
 * append-only upstream; this is the single filter point).
 *
 * <p>Rules come from a YAML file ({@code provenance-rules} option), keyed
 * by sink-method substring with a required-fragment list:
 * <pre>
 * rules:
 *   - id: sql-sink
 *     sink: "DatasourceRequest"        # substring of the sink method signature
 *     require-any:                     # chain must contain >= 1 of these
 *       - "createQuerySQL"
 *       - "tableName2Sql"
 * </pre>
 *
 * <p>判定依据 = 方法名域语义 (name-domain semantics of the required
 * signatures), NOT GT pairing — the anti-oracle red line: rule fragments
 * name sink-relevant construction methods, they never name ground-truth
 * (source, anchor) pairs.
 *
 * <p>Fail-safe default: a flow whose sink matches NO rule is reported
 * (recall-safe); only a matching rule that the chain fails suppresses.
 * With {@code provenance-sink-filter} off this class is never constructed
 * (byte-identical official behavior). Statistics (suppressed/passed per
 * sink anchor) are collected for tuning and dumped by
 * {@link ProvenanceStats}.
 */
public class SinkFilterPlugin {

    private static final Logger logger = LogManager.getLogger(SinkFilterPlugin.class);

    /**
     * A sink-family rule: sinks whose method signature contains
     * {@link #sinkPattern} require the taint chain to contain at least one
     * of {@link #requireAny}.
     */
    private record Rule(String id, String sinkPattern, List<String> requireAny) {
    }

    private final List<Rule> rules = new ArrayList<>();

    /** Option keys; must be registered in tai-e-analyses.yml. */
    public static final String FILTER_OPTION = "provenance-sink-filter";

    public static final String RULES_OPTION = "provenance-rules";

    /**
     * @return a configured filter, or {@code null} when
     * {@code provenance-sink-filter} is off (default = official behavior).
     * Switch parse follows the {@code TaintSplitGate.enabled} defensive
     * Boolean/String shape. On-switch without a rules path is a config
     * error (loud, not silent).
     */
    public static SinkFilterPlugin fromOptions(pascal.taie.config.AnalysisOptions options) {
        Object flag = options == null ? null : options.get(FILTER_OPTION);
        boolean on = flag != null
                && "true".equalsIgnoreCase(String.valueOf(flag).trim());
        if (!on) {
            return null;
        }
        Object path = options.get(RULES_OPTION);
        if (path == null || String.valueOf(path).isBlank()) {
            throw new ConfigException("provenance-sink-filter is on but "
                    + "provenance-rules path is missing");
        }
        return new SinkFilterPlugin(String.valueOf(path));
    }

    /** Flow accounting for tuning. */
    private long passed;
    private long suppressed;
    private final Map<String, Long> suppressedByAnchor = new LinkedHashMap<>();
    private final Map<String, Long> passedByAnchor = new LinkedHashMap<>();
    private final Map<String, Long> suppressedByRule = new LinkedHashMap<>();

    public SinkFilterPlugin(String rulesPath) {
        loadRules(rulesPath);
    }

    private void loadRules(String path) {
        ObjectMapper mapper = new ObjectMapper(new YAMLFactory());
        JsonNode root;
        try {
            root = mapper.readTree(new File(path));
        } catch (IOException e) {
            throw new ConfigException("Cannot read provenance rules file: " + path, e);
        }
        JsonNode rulesNode = root.get("rules");
        if (rulesNode == null || !rulesNode.isArray() || rulesNode.isEmpty()) {
            throw new ConfigException(
                    "provenance-rules file '" + path + "' has no rules list");
        }
        for (JsonNode ruleNode : rulesNode) {
            String sink = textOrNull(ruleNode, "sink");
            JsonNode require = ruleNode.get("require-any");
            if (sink == null || require == null || !require.isArray() || require.isEmpty()) {
                throw new ConfigException("provenance rule needs 'sink' and "
                        + "non-empty 'require-any': " + ruleNode);
            }
            List<String> requireAny = new ArrayList<>();
            require.forEach(n -> requireAny.add(n.asText()));
            String id = textOrNull(ruleNode, "id");
            rules.add(new Rule(id != null ? id : sink, sink, requireAny));
        }
        logger.info("[provenance-sink-filter] ON: {} rule(s) from {}", rules.size(), path);
        rules.forEach(rule -> logger.info("[provenance-sink-filter]   rule {} : sink~'{}' "
                        + "require-any={}", rule.id(), rule.sinkPattern(), rule.requireAny()));
    }

    private static String textOrNull(JsonNode node, String field) {
        JsonNode n = node.get(field);
        return n == null || n.isNull() ? null : n.asText();
    }

    /**
     * @return true if this (taint, sink) flow may be reported. Fail-safe:
     * no matching rule = pass. Matching rules = pass iff the taint's
     * provenance chain contains any required fragment (case-insensitive).
     */
    public boolean passes(Obj taint, Sink sink, String sinkSignature) {
        boolean anyMatch = false;
        boolean satisfied = false;
        List<Rule> failedMatches = new ArrayList<>();
        for (Rule rule : rules) {
            if (!matches(sinkSignature, rule)) {
                continue;
            }
            anyMatch = true;
            if (chainSatisfies(taint, rule)) {
                satisfied = true;
                break;
            }
            failedMatches.add(rule);
        }
        String anchor = anchorKey(sinkSignature);
        if (!anyMatch || satisfied) {
            // fail-safe: unruled sinks are always reported
            passed++;
            passedByAnchor.merge(anchor, 1L, Long::sum);
            return true;
        }
        suppressed++;
        suppressedByAnchor.merge(anchor, 1L, Long::sum);
        for (Rule rule : failedMatches) {
            suppressedByRule.merge(rule.id(), 1L, Long::sum);
        }
        return false;
    }

    private static boolean matches(String sinkSignature, Rule rule) {
        return sinkSignature.toLowerCase(java.util.Locale.ROOT)
                .contains(rule.sinkPattern().toLowerCase(java.util.Locale.ROOT));
    }

    private static boolean chainSatisfies(Obj taint, Rule rule) {
        if (!(taint instanceof ProvenanceTaintObj provenance)) {
            return false;
        }
        for (String fragment : rule.requireAny()) {
            if (provenance.chainContains(fragment)) {
                return true;
            }
        }
        return false;
    }

    private static String anchorKey(String sinkSignature) {
        return sinkSignature.replaceAll("[<>]", "");
    }

    public long getPassed() {
        return passed;
    }

    public long getSuppressed() {
        return suppressed;
    }

    public Map<String, Long> getSuppressedByAnchor() {
        return suppressedByAnchor;
    }

    public Map<String, Long> getPassedByAnchor() {
        return passedByAnchor;
    }

    public Map<String, Long> getSuppressedByRule() {
        return suppressedByRule;
    }
}
