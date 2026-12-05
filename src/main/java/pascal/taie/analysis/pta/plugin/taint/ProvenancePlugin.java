/*
 * Tai-e: A Static Analysis Framework for Java
 */

package pascal.taie.analysis.pta.plugin.taint;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.JMethod;

/**
 * Provenance chain recorder (污点 provenance 链探针, 2026-11-12): appends
 * the signature of every method a taint object <em>passes through</em> to
 * that object's {@link ProvenanceTaintObj} chain.
 *
 * <p>Attribution mechanism — object-accurate, not edge-accurate. The ask's
 * sketch named {@code onNewCallEdge}; that callback
 * ({@code onNewCallEdge(Edge<CSCallSite, CSMethod>)}) carries no object
 * information — a taint's arrival at the callee happens (possibly much)
 * later than edge discovery, and appending callee signatures on edge
 * discovery alone would stamp the union of the reachable call graph onto
 * every taint. The object-accurate equivalent is
 * {@link #onNewPointsToSet(CSVar, PointsToSet)}: when a taint object
 * arrives at a {@link CSVar} whose variable is declared in method M, the
 * taint has passed through M, so M's compact signature
 * ({@code FQCN.methodName}) is appended to <em>that object's</em> chain.
 * Callee frames reached through arguments/returns/summaries are all var
 * arrivals, so this single hook covers them; stores into fields/arrays are
 * covered because the storing method already saw the taint in a local var.
 * This matches the CI behavior contract in the ask: taints of different
 * callers flowing through the same method M all record M, but keep
 * different complete chains (different starting frames); cross-source
 * taints that only touch the shared string-net are exactly the ones whose
 * chains lack the sink-relevant carriers that {@link SinkFilterPlugin}
 * tests.
 *
 * <p>Overhead: mounted only when {@code provenance-tracking} is on
 * (registered in tai-e-analyses.yml, default off = the plugin is never
 * constructed = byte-identical official behavior). Per event, non-taint
 * objects cost one {@code instanceof}.
 *
 * <p>Monotonicity: {@link ProvenanceTaintObj#recordMethod} is append-only;
 * this plugin never mutates points-to sets or the PFG — the PTA result is
 * unchanged (verified by the E0/diagnostic arms where flows must equal the
 * official run byte-for-byte).
 */
public class ProvenancePlugin implements Plugin {

    private static final Logger logger = LogManager.getLogger(ProvenancePlugin.class);

    private long eventsSeen;

    private long appendsDone;

    public ProvenancePlugin() {
        // Log at construction: this plugin is mounted inside
        // TaintAnalysis.setSolver, i.e. after the composite's setSolver sweep
        // has already passed — a setSolver hook here would never fire.
        logger.info("[provenance-tracking] ON: recording method chains on "
                + "TaintObj provenance objects");
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        Var var = csVar.getVar();
        JMethod container = var == null ? null : var.getMethod();
        if (container == null) {
            return;
        }
        String signature = compactSignature(container);
        long before = appendsDone;
        pts.objects().forEach(csObj -> {
            Obj obj = csObj.getObject();
            if (obj instanceof ProvenanceTaintObj provenance) {
                provenance.recordMethod(signature);
                appendsDone++;
            }
        });
        if (appendsDone > before) {
            eventsSeen++;
        }
    }

    /**
     * Compact carrier signature used by chain entries and rule matching:
     * {@code io.dataease.Foo.bar} (declaring class FQCN + method name).
     */
    public static String compactSignature(JMethod method) {
        return method.getDeclaringClass().getName() + "." + method.getName();
    }

    public long getEventsSeen() {
        return eventsSeen;
    }

    public long getAppendsDone() {
        return appendsDone;
    }
}
