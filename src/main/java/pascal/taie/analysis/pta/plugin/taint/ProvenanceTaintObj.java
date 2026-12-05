/*
 * Tai-e: A Static Analysis Framework for Java
 */

package pascal.taie.analysis.pta.plugin.taint;

import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MockObj;
import pascal.taie.language.type.Type;

import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

/**
 * Taint object carrying a provenance chain (污点 provenance 链探针,
 * 2026-11-12): the list of signatures of the methods this taint object
 * has <em>passed through</em>, appended monotonically by
 * {@link ProvenancePlugin} while the pointer analysis runs.
 *
 * <p>Monotonicity is the soundness contract of the chain: entries are only
 * ever appended (never removed, never rewritten); all filtering happens
 * at the sink side ({@link SinkFilterPlugin}) when taint flows are
 * reported, never during propagation. With the {@code provenance-tracking}
 * switch off, {@link TaintManager} allocates plain {@link MockObj} taints
 * and this class is never instantiated (byte-identical official behavior).
 *
 * <p>Identity/dedup: equals/hashCode are inherited from {@link MockObj}
 * (descriptor + allocation + type, with class equality). Since
 * {@code MockObj.equals} compares {@code getClass()}, provenance objects
 * only ever dedupe against other provenance objects, so enabling the probe
 * cannot make two distinct plain-taint identities collapse. The descriptor
 * instance is the same {@link TaintManager} {@code TAINT_DESC} lambda, so
 * every descriptor-string based taint test (e.g. TaintSplitGate) matches.
 *
 * <p>Chain storage: insertion-ordered set (a {@link LinkedHashSet} backing
 * an unmodifiable {@link List} view) — append is O(1) and idempotent, so a
 * taint traversing the same method through many contexts/paths records the
 * signature once, in first-traversal order (source-side first).
 */
public class ProvenanceTaintObj extends MockObj {

    private final Set<String> methodChain = new LinkedHashSet<>();

    public ProvenanceTaintObj(Descriptor desc, Object alloc, Type type,
                              boolean isFunctional) {
        super(desc, alloc, type, null, isFunctional);
    }

    /**
     * Appends one passed-through method signature to the chain (idempotent).
     * Append-only by contract — there is no removal API.
     */
    public void recordMethod(String signature) {
        methodChain.add(signature);
    }

    /**
     * @return the provenance chain in first-traversal order (read-only view).
     */
    public List<String> getMethodChain() {
        return List.copyOf(methodChain);
    }

    /**
     * @return current chain length (for statistics).
     */
    public int chainLength() {
        return methodChain.size();
    }

    /**
     * @return true if the chain contains a signature containing the given
     * fragment (case-insensitive) — the sink-side rule matcher primitive
     * (方法名域语义 matching, no GT pairing involved).
     */
    public boolean chainContains(String fragment) {
        String lower = fragment.toLowerCase(java.util.Locale.ROOT);
        for (String sig : methodChain) {
            if (sig.toLowerCase(java.util.Locale.ROOT).contains(lower)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return unmodifiable chain entries; same content as
     * {@link #getMethodChain()} without the copy, for internal iteration.
     */
    public Set<String> chainEntries() {
        return Collections.unmodifiableSet(methodChain);
    }
}
