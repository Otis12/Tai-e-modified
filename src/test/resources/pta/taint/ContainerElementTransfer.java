class ContainerElementTransfer {

    public static void main(String[] args) {
        containerWriteRead();

        cleanBox();
    }

    static void containerWriteRead() {
        Box b1 = new Box();
        b1.put(SourceSink.source());
        String r1 = b1.get();
        SourceSink.sink(r1);
    }

    static void cleanBox() {
        Box b2 = new Box();
        b2.put(new String());
        String r2 = b2.get();
        SourceSink.sink(r2);
    }
}

/**
 * A minimal CONTAINER (not an array): both bodies are empty so every content
 * flow must travel through the taint transfers ("base[*]" element channel).
 */
class Box {

    void put(Object e) {
    }

    String get() {
        return null;
    }
}
