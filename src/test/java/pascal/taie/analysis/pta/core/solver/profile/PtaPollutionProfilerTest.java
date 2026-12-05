/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published by
 * the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General
 * Public License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.pta.core.solver.profile;

import com.fasterxml.jackson.databind.JsonNode;
import com.fasterxml.jackson.databind.ObjectMapper;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.element.Pointer;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.summary.JdkBoundaryClassifier;
import pascal.taie.config.AnalysisOptions;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

class PtaPollutionProfilerTest {

    private static final ObjectMapper JSON = new ObjectMapper();

    @TempDir
    Path tempDir;

    @Test
    void pollutionProfilerIsDisabledByDefault() {
        PtaPollutionProfiler profiler = new PtaPollutionProfiler(
                new AnalysisOptions(Map.of()), new JdkBoundaryClassifier());

        Map<String, String> artifacts = profiler.writeArtifacts();

        assertTrue(artifacts.isEmpty());
        assertDoesNotThrow(() -> profiler.recordPFGEdge(new ExplodingEdge()));
    }

    @Test
    void boundaryDeltaDoesNotTreatMissingSelectedProfileAsZero()
            throws Exception {
        Path baseline = tempDir.resolve("baseline.json");
        Path fullSummary = tempDir.resolve("full-summary.json");
        Path profile = tempDir.resolve("selected.json");
        writeProfile(baseline, 3.0, 10);
        writeProfile(fullSummary, 1.0, 0);

        PtaPollutionProfiler profiler = new PtaPollutionProfiler(
                options(profile, baseline, null, fullSummary),
                new JdkBoundaryClassifier());

        Path deltaPath = Path.of(profiler.writeArtifacts()
                .get("pta_class_boundary_delta"));
        JsonNode delta = JSON.readTree(deltaPath.toFile());
        JsonNode stringClass = delta.get("classes").get(0);

        assertTrue(delta.get("available").asBoolean());
        assertTrue(delta.get("full_summary_only_available").asBoolean());
        assertEquals("java.lang.String", stringClass.get("class_name").asText());
        assertTrue(stringClass.get("selected_score").isNull());
        assertTrue(stringClass.get("normal_vs_selected_string_delta").isNull());
        assertEquals(2.0,
                stringClass.get("normal_vs_full_summary_only_delta").asDouble());
    }

    @Test
    void boundaryDeltaCanUseCurrentProfileAsSelectedComparison()
            throws Exception {
        Path baseline = tempDir.resolve("baseline.json");
        Path profile = tempDir.resolve("selected.json");
        writeProfile(baseline, 3.0, 10);

        PtaPollutionProfiler profiler = new PtaPollutionProfiler(
                options(profile, baseline, profile, null),
                new JdkBoundaryClassifier());

        Path deltaPath = Path.of(profiler.writeArtifacts()
                .get("pta_class_boundary_delta"));
        JsonNode delta = JSON.readTree(deltaPath.toFile());
        JsonNode stringClass = delta.get("classes").get(0);

        assertTrue(delta.get("available").asBoolean());
        assertTrue(delta.get("selected_available").asBoolean());
        assertNotNull(stringClass.get("selected_score"));
        assertEquals(0.0, stringClass.get("selected_score").asDouble());
        assertEquals(3.0, stringClass.get("normal_vs_selected_string_delta").asDouble());
        assertEquals(1.0, stringClass.get("selected_body_metric_drop").asDouble());
    }

    private static AnalysisOptions options(Path profile, Path baseline,
                                           Path selected, Path fullSummary) {
        return new AnalysisOptions(Map.of(
                "cs", "ci",
                "only-app", false,
                "codesummary", "codesummary",
                "jdk-analysis-mode", "summary-only",
                "merge-string-objects", false,
                "merge-string-builders", false,
                "pta-profile-output", profile.toString(),
                "pta-boundary-baseline", baseline.toString(),
                "pta-boundary-selected", selected == null
                        ? "" : selected.toString(),
                "pta-boundary-full-summary", fullSummary == null
                        ? "" : fullSummary.toString()));
    }

    private static void writeProfile(Path path, double score,
                                     int bodyProcessedMethods)
            throws Exception {
        Files.writeString(path, """
                {
                  "classes": [ {
                    "class_name": "java.lang.String",
                    "pollution_score": %s,
                    "body_processed_methods": %d,
                    "return_fan_out": %d,
                    "local_pts_total": %d,
                    "allocated_object_count": %d,
                    "shared_allocation_count": %d,
                    "array_index_pts_total": %d,
                    "instance_field_pts_total": %d,
                    "shared_array_index_count": %d,
                    "shared_hub_count": %d,
                    "pfg_in_degree": %d,
                    "pfg_out_degree": %d
                  } ]
                }
                """.formatted(
                score,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods,
                bodyProcessedMethods));
    }

    private static class ExplodingEdge extends PointerFlowEdge {

        ExplodingEdge() {
            super(FlowKind.LOCAL_ASSIGN, null, null);
        }

        @Override
        public Pointer source() {
            throw new AssertionError("disabled profiler inspected source");
        }

        @Override
        public Pointer target() {
            throw new AssertionError("disabled profiler inspected target");
        }
    }
}
