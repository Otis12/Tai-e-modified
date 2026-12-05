class TaintCallSitesDefault {
    public static void main(String[] args) {
        callerA();
        callerB();
    }

    static void callerA() {
        String s = source();
        sink(s); // taint: callerA is in the callsites whitelist
    }

    static void callerB() {
        String s = source();
        sink(s); // filtered: callerB is not in the callsites whitelist
    }

    static String source() {
        return null;
    }

    static void sink(String s) {
    }
}
