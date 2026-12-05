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
 * You should have received a copy of the GNU Lesser General
 * Public License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.pta.plugin.taint;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.exp.Var;

import javax.tools.JavaCompiler;
import javax.tools.ToolProvider;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Content-level transfer regression: "base[*]" on a CONTAINER receiver
 * (IndexRef.Kind.ELEMENT) must parse and carry taint through the container's
 * pseudo element node in both directions (0 -> base[*] write, base[*] ->
 * result read). Before ELEMENT existed, this config failed to load with
 * ConfigException("Expected: array type") since Box is a class.
 */
class ContainerElementTransferTest {

    private static final String TAINT_CP =
            Path.of("src/test/resources/pta/taint").toAbsolutePath().normalize().toString();

    private static final String TAINT_CONFIG =
            Path.of("src/test/resources/pta/taint/taint-config-container-element-transfer.yml")
                    .toAbsolutePath().normalize().toString();

    private static final String PTA_OPTIONS =
            "pta=implicit-entries:false;" +
                    "only-app:false;" +
                    "cs:ci;" +
                    "taint-config:" + TAINT_CONFIG;

    @Test
    void containerElementTransferShouldCarryTaintBothWays() {
        Path compiled = compileFixture();
        try {
            Main.main(new String[]{
                    "-pp",
                    "-cp", compiled.toString(),
                    "--input-classes", "ContainerElementTransfer,Box,SourceSink,Sanitizer",
                    "-m", "ContainerElementTransfer",
                    "-a", PTA_OPTIONS});
            PointerAnalysisResult pta = World.get().getResult("pta", null);
            Set<TaintFlow> flows = Set.copyOf(
                    pta.getResult(TaintAnalysis.class.getName(), Set.of()));

            assertEquals(1, flows.size(),
                    () -> "Expected exactly one container-element flow, got: " + flows);
            TaintFlow flow = flows.iterator().next();
            assertTrue(
                    flow.sourcePoint().toString().contains("SourceSink.source()") &&
                            flow.sinkPoint().toString().contains("SourceSink.sink"),
                    () -> "Unexpected flow endpoints: " + flow);
            Var sinkArg = flow.sinkPoint().sinkCall().getInvokeExp().getArg(0);
            assertEquals("containerWriteRead", sinkArg.getMethod().getName(),
                    "Flow must come from the tainted box, not the clean one");
        } finally {
            deleteRecursively(compiled);
            World.reset();
        }
    }

    private static Path compileFixture() {
        try {
            Path outDir = Files.createTempDirectory(
                    Path.of("build", "tmp").toAbsolutePath().normalize(),
                    "container-element-transfer");
            JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
            assertNotNull(compiler, "Expected the JDK compiler to be available");
            ByteArrayOutputStream output = new ByteArrayOutputStream();
            int exitCode = compiler.run(
                    null, output, output,
                    "-encoding", "UTF-8",
                    "-d", outDir.toString(),
                    Path.of(TAINT_CP, "SourceSink.java").toString(),
                    Path.of(TAINT_CP, "Sanitizer.java").toString(),
                    Path.of(TAINT_CP, "ContainerElementTransfer.java").toString());
            assertEquals(0, exitCode,
                    "Failed to compile container element fixture:\n"
                            + output.toString(StandardCharsets.UTF_8));
            return outDir;
        } catch (IOException e) {
            throw new AssertionError("Failed to prepare container element fixture", e);
        }
    }

    private static void deleteRecursively(Path path) {
        try (var stream = Files.walk(path)) {
            stream.sorted((left, right) -> right.getNameCount() - left.getNameCount())
                    .forEach(current -> {
                        try {
                            Files.deleteIfExists(current);
                        } catch (IOException e) {
                            throw new AssertionError("Failed to clean temp fixture", e);
                        }
                    });
        } catch (IOException e) {
            throw new AssertionError("Failed to clean temp fixture", e);
        }
    }
}
