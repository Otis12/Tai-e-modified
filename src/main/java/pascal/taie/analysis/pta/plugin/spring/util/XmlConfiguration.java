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

package pascal.taie.analysis.pta.plugin.spring.util;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import org.w3c.dom.Document;
import org.w3c.dom.Node;
import org.w3c.dom.NodeList;
import org.xml.sax.ErrorHandler;
import org.xml.sax.SAXException;
import org.xml.sax.SAXParseException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;
import pascal.taie.util.collection.Pair;

import javax.annotation.Nonnull;
import javax.xml.parsers.DocumentBuilder;
import javax.xml.parsers.DocumentBuilderFactory;
import javax.xml.parsers.ParserConfigurationException;
import java.io.IOException;
import java.io.InputStream;
import java.util.Collection;
import java.util.List;

public final class XmlConfiguration {

    private static final Logger logger = LoggerFactory.getLogger(XmlConfiguration.class);

    private static final String XML_EXT = ".xml";

    private static final DocumentBuilder builder;

    /**
     * Swallows parser diagnostics; {@link #read} reports skipped files itself.
     */
    private static final ErrorHandler SILENT_ERROR_HANDLER = new ErrorHandler() {
        @Override
        public void warning(SAXParseException e) {
        }

        @Override
        public void error(SAXParseException e) {
        }

        @Override
        public void fatalError(SAXParseException e) {
        }
    };

    static {
        try {
            DocumentBuilderFactory builderFactory = DocumentBuilderFactory.newDefaultInstance();
            builderFactory.setNamespaceAware(false);
            builderFactory.setValidating(false);
            // do not load external DTDs from the Internet
            builderFactory.setFeature("http://apache.org/xml/features/nonvalidating/load-external-dtd", false);
            builder = builderFactory.newDocumentBuilder();
            // The JDK parser prints "[Fatal Error] ..." to stderr for every file
            // it cannot parse. Application class paths are full of files that are
            // not Spring bean definitions (MyBatis mappers, logback configs, ...),
            // so report them through the caller's own accounting instead.
            builder.setErrorHandler(SILENT_ERROR_HANDLER);
        } catch (ParserConfigurationException e) {
            throw new RuntimeException(e);
        }
    }

    private final MultiMap<String, Pair<String, Node>> tag2FilenameNodes
            = Maps.newMultiMap();

    private final List<String> classPaths;

    /**
     * Number of XML files on the class path that were not Spring configurations.
     */
    private int skippedFiles = 0;

    public XmlConfiguration(List<String> classPaths) {
        this.classPaths = classPaths;
    }

    public void initialize() {
        for (String classPath : classPaths) {
            if (classPath.endsWith(DirectoryTraverser.JAR_EXT)) {
                DirectoryTraverser.walkJarFile(classPath,
                        filename -> filename.endsWith(XML_EXT), this::read);
            } else {
                DirectoryTraverser.walkDirectory(classPath, false,
                        filename -> filename.endsWith(XML_EXT), this::read);
            }
        }
        if (skippedFiles > 0) {
            logger.info("Ignored {} XML file(s) that are not Spring configurations", skippedFiles);
        }
    }

    private void read(String filename, InputStream inputStream) {
        try {
            Document doc = builder.parse(inputStream);
            traverseNodes(filename, doc.getDocumentElement());
        } catch (IOException | SAXException e) {
            // Application class paths routinely contain XML files that are not
            // Spring bean definitions (MyBatis mappers, log4j/logback configs,
            // ...). They are irrelevant to DI modelling, so skip them instead of
            // aborting the whole analysis. The count is summarised in initialize()
            // rather than logged per file.
            skippedFiles++;
            logger.debug("Skipping non-Spring XML file: {}", filename);
        }
    }

    /**
     * Recursively traverses the XML tree and records all element nodes.
     */
    private void traverseNodes(String filename, Node node) {
        if (node.getNodeType() == Node.ELEMENT_NODE) {
            String tagName = node.getNodeName();
            tag2FilenameNodes.put(tagName, new Pair<>(filename, node));
        }

        NodeList children = node.getChildNodes();
        for (int i = 0; i < children.getLength(); i++) {
            traverseNodes(filename, children.item(i));
        }
    }

    @Nonnull
    public Collection<Node> getNodesByTag(String tagName) {
        return tag2FilenameNodes.get(tagName)
                .stream()
                .map(Pair::second)
                .toList();
    }

}
