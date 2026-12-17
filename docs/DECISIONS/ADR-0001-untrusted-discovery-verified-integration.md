# ADR-0001: Untrusted Optimization Discovery with Independently Checked Integration

- **Status**: Accepted
- **Date**: 2026-12-17
- **Context**: `lean-native` aims to leverage AI agents, e-graph saturation, profiling, and superoptimization to discover compiler optimizations continuously without allowing any AI model, search heuristic, or external solver into the compiler's mathematical Trusted Computing Base (TCB).

## Decision

1. **Discovery is strictly untrusted**: Candidate generators (`DagLand.produce`, offline `lean-native optimize` search, autonomous contributor agents) run outside the mathematical trust boundary.
2. **Every optimization enters production only through an independently kernel-verified contract**:
   - Either a static pure-kernel `OmniEval` `RefinesOn` / functional-equivalence theorem (`0 sorryAx`, `0 native_decide`, `0 bv_decide`, `only [propext, Classical.choice, Quot.sound]`), or
   - A total, witness-bounded pure-kernel certificate checker wrapped in `CertifiedGate.withFallback` so invalid witnesses fall back cleanly to unoptimized code.
3. **Correctness and profitability are gated independently**:
   - `<1 ms` `FastCheck` filters broken scalar candidates before benchmarking or proof.
   - `benchmarkGate` (`N >= 11` interleaved A/A + A/B trials, `ab_gain_permille >= 2 * aa_spread_permille`, `error_count = 0`, matching digests) gates production enablement.
   - Verified optimizations that fail the performance or complexity bar are preserved as `rejected_retained` records in `registry/candidates/` rather than enabled by default or discarded silently.

## Consequences

- AI models and search tools can iterate aggressively on candidate discovery with zero risk of silently corrupting compiled Lean programs.
- Negative experimental outcomes become durable public research artifacts rather than repeated dead ends.
