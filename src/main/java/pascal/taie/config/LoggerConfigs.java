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

package pascal.taie.config;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.apache.logging.log4j.core.LoggerContext;
import org.apache.logging.log4j.core.config.Configuration;
import org.apache.logging.log4j.core.config.Reconfigurable;

import java.io.File;

/**
 * Utility class for configuring the log4j2 logger.
 */
public final class LoggerConfigs {

    private static final Logger logger = LogManager.getLogger(LoggerConfigs.class);

    private static final String LOG_FILE = "tai-e.log";

    /**
     * System property read by {@code log4j2.yml} to locate the run log.
     */
    private static final String LOG_DIR_PROPERTY = "tai-e.log.dir";

    private LoggerConfigs() {
    }

    /**
     * Re-fetch the configuration from log4j2.yml and reconfigure the log4j2 logger.
     */
    public static void reconfigure() {
        // stop the last configuration
        LoggerContext ctx = ((org.apache.logging.log4j.core.Logger) logger).getContext();
        Configuration config = ctx.getConfiguration();
        config.stop();
        // re-fetch the configuration and reconfigure it
        if (config instanceof Reconfigurable reconfigurableConfig) {
            ctx.reconfigure(reconfigurableConfig.reconfigure());
        }
    }

    /**
     * Writes the run log into the given output directory.
     * <p>
     * The appender itself is declared in {@code log4j2.yml}, pointing at
     * {@code ${sys:tai-e.log.dir}/tai-e.log}. It must be declared rather than
     * attached programmatically because log4j2 ends up with more than one
     * LoggerContext here: the analysis logs through log4j2 directly, while the
     * Spring/WEC plugins log through the SLF4J bridge, which resolves a context
     * of its own. An appender added at runtime only reaches one of them, so the
     * archived log used to silently drop every SLF4J-originated line.
     */
    public static void setOutput(File outputDir) {
        System.setProperty(LOG_DIR_PROPERTY, outputDir.getAbsolutePath());
        // Re-read log4j2.yml so this context's appender picks up the property
        // above. The SLF4J context initialises later and reads it directly.
        reconfigure();
        logger.info("Writing log to {}",
                new File(outputDir, LOG_FILE).getAbsolutePath());
    }
}
