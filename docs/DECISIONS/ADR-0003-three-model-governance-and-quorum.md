# ADR-0003: Three-Model Independent Governance Separated from Kernel Trust

- **Status**: Accepted
- **Date**: 2026-12-17
- **Context**: Kernel typechecking guarantees proof validity for a stated theorem, but cannot prevent specification vacuity, shadow-evaluator disconnection, unfaithful TCB prose, or poor benchmark hygiene without independent adversarial review.

## Decision

1. **Three-model governance quorum for consequential changes**:
   Consequential changes (`tier:spec-or-tcb-delta`, new target backends, shared interfaces, production optimization promotions) require read-only review across three distinct model families/providers (alongside maintainer `CODEOWNERS` governance), auditing the exact head commit diff against the 9-point checklist in `docs/GOVERNANCE.md`.
2. **Strict non-equivalence between quorum and proof**:
   Reviewer consensus is a governance control, never mathematical evidence. It never substitutes for pure-kernel `#verify_lean_native_axioms`, `lean-native lint`, `turbo-lean audit-spec`, CI checks, or `N >= 11` benchmark receipts.
3. **Explicit degraded-quorum logging**:
   When provider outages prevent reaching three distinct families, quorum is never silently weakened or fabricated; any degraded review state is explicitly recorded while unrelated tracks proceed.

## Consequences

- Catches specification/implementation disconnects (such as shadow evaluators or offline CI path bugs) before merge while keeping the Lean 4 kernel as the sole mathematical authority.
