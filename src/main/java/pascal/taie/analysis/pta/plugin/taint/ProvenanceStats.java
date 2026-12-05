/*
 * Tai-e: A Static Analysis Framework for Java
 */

package pascal.taie.analysis.pta.plugin.taint;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.SerializationFeature;
import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.AnalysisOptions;

import java.io.File;
import java.io.IOException;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.TreeMap;

/**
 * Statistics for the provenance probes (链统计, 2026-11-12): chain length
 * distribution over all provenance taint objects, per-source chain dump
 * (join key = the source string that appears in taint flows JSON), and the
 * sink filter's suppressed/passed accounting. Written to the
 * {@code provenance-stats} option path (if set) after taint flows are
 * reported; a one-line summary also goes to the log for run forensics.
 */
public final class ProvenanceStats {

    private static final Logger logger = LogManager.getLogger(ProvenanceStats.class);

    public static final String STATS_OPTION = "provenance-stats";

    private ProvenanceStats() {
    }

    /**
     * Dumps stats when the path option is present; silently no-ops
     * otherwise (default-off contract).
     */
    public static void maybeDump(AnalysisOptions options,
                                 TaintManager manager,
                                 SinkFilterPlugin filter) {
        String path = stringOption(options, STATS_OPTION);
        boolean trackingOn = flagOn(options, TaintAnalysis.TRACKING_OPTION);
        boolean filterOn = flagOn(options, TaintAnalysis.FILTER_OPTION);
        if (path == null) {
            if (trackingOn || filterOn) {
                logger.info("[provenance-stats] switches on but no "
                        + "provenance-stats path configured; skipping dump");
            }
            return;
        }
        Map<String, Object> root = new LinkedHashMap<>();
        root.put("provenance_tracking", trackingOn);
        root.put("provenance_sink_filter", filterOn);

        Collection<Obj> taints = manager.getTaintObjs();
        int provenanceObjs = 0;
        long totalLen = 0;
        int maxLen = 0;
        int minLen = Integer.MAX_VALUE;
        Map<String, Integer> histogram = new TreeMap<>();
        Map<String, Integer> chainLengths = new TreeMap<>();
        Map<String, Object> chains = new LinkedHashMap<>();
        for (Obj taint : taints) {
            if (taint instanceof ProvenanceTaintObj provenance) {
                provenanceObjs++;
                int len = provenance.chainLength();
                totalLen += len;
                maxLen = Math.max(maxLen, len);
                minLen = Math.min(minLen, len);
                histogram.merge(bucket(len), 1, Integer::sum);
                // key = alloc + type + index: one source point may own several
                // objects (original + transfer-remade at other types); the
                // flow-level filter sees all of them, so the dump must not
                // collapse them under the allocation string alone.
                String key = provenance.getAllocation() + "#" + provenance.getType()
                        + "#" + provenance.getIndex();
                chainLengths.put(key, len);
                chains.put(key, provenance.getMethodChain());
            }
        }
        Map<String, Object> chain = new LinkedHashMap<>();
        chain.put("provenance_objs", provenanceObjs);
        chain.put("taint_objs_total", taints.size());
        chain.put("avg_length", provenanceObjs == 0 ? 0.0
                : Math.round((double) totalLen / provenanceObjs * 100.0) / 100.0);
        chain.put("max_length", provenanceObjs == 0 ? 0 : maxLen);
        chain.put("min_length", provenanceObjs == 0 ? 0 : minLen);
        chain.put("histogram", histogram);
        chain.put("length_by_source", chainLengths);
        root.put("chain", chain);
        root.put("chains", chains);

        if (filter != null) {
            Map<String, Object> filterStats = new LinkedHashMap<>();
            filterStats.put("passed", filter.getPassed());
            filterStats.put("suppressed", filter.getSuppressed());
            filterStats.put("suppressed_by_anchor", filter.getSuppressedByAnchor());
            filterStats.put("passed_by_anchor", filter.getPassedByAnchor());
            filterStats.put("suppressed_by_rule", filter.getSuppressedByRule());
            root.put("filter", filterStats);
        }
        ObjectMapper mapper = new ObjectMapper();
        mapper.enable(SerializationFeature.INDENT_OUTPUT);
        try {
            mapper.writeValue(new File(path), root);
            logger.info("[provenance-stats] written to {} (objs={} avg={} max={} "
                            + "suppressed={} passed={})",
                    path, provenanceObjs,
                    chain.get("avg_length"), maxLen,
                    filter == null ? 0 : filter.getSuppressed(),
                    filter == null ? 0 : filter.getPassed());
        } catch (IOException e) {
            logger.warn("[provenance-stats] failed to write {}: {}", path, e.getMessage());
        }
    }

    private static String bucket(int len) {
        if (len == 0) {
            return "0";
        }
        if (len <= 5) {
            return "1-5";
        }
        if (len <= 20) {
            return "6-20";
        }
        if (len <= 100) {
            return "21-100";
        }
        if (len <= 1000) {
            return "101-1000";
        }
        return ">1000";
    }

    /**
     * Defensive parse of a probe switch (TaintSplitGate.enabled precedent):
     * the detector string may deliver Boolean or String; null/missing/"false"
     * = off.
     */
    public static boolean flagOn(AnalysisOptions options, String key) {
        Object flag = options == null ? null : options.get(key);
        if (flag == null) {
            return false;
        }
        String text = flag instanceof Boolean b ? String.valueOf(b) : String.valueOf(flag);
        return "true".equalsIgnoreCase(text.trim());
    }

    private static String stringOption(AnalysisOptions options, String key) {
        Object value = options.get(key);
        return value == null || String.valueOf(value).isBlank()
                ? null : String.valueOf(value);
    }
}
