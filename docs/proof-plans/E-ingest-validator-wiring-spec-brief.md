# Spec Brief: wiring the ingest validator (`validateDecl`, #166) into the CLI and CI (Track C)

- **Status**: proposal only. This document adds no code. It asks for `@Th0rgal` sign-off before the
  protected paths in §2 (`scripts/**`, `.github/**`, and a lint registration) are edited in a follow-up
  `tier:spec-or-tcb-delta` PR.
- **Owner**: Lean-Native Prover mission (Thomas's autonomous proof campaign).
- **Approval**: Thomas approved opening this brief on 2026-12-11 (10:15 Lisbon time).
- **Depends on**: #166 (`LeanNative/Proofs/Ingest/{IngestEnc,IngestCert,IngestWit}.lean`: `validateDecl`,
  `validateDecl_unique`, `ingest_validated_unique`). That PR is proof-only and does not change any run.
- **Relation to** [`C-ingest-spec-brief.md`](C-ingest-spec-brief.md) (LCNF semantics): independent. This brief
  makes the *syntactic* certificate of #166 actually run. If the semantic route is later accepted, the check
  stays as a cheap regression guard.

### Spec Brief
- **Reason**: `spec:bug-gap`. #166 proves what a successful validation certifies, but nothing in the
  compiler or in CI ever calls the validator, so today a regression of the 820-line ingest would not be
  detected by it.
- **Property & concrete harm prevented**: on every run of the compiler (and on the CI benchmark set) each
  ingested declaration is either (a) validated, meaning it equals the unique term the independent normalizer
  derives from the LCNF input (`ingest_validated_unique`), or (b) reported as *unvalidated* with a reason.
  A validation *mismatch* (normalizer succeeds, result differs from ingest) is a hard error. This catches a
  mis-mapped primitive (`UInt64.sub` lowered as `.add`), a wrong constructor tag, a dropped `inc`/`dec`.
  During #166 development it found one divergence on JsonTape (a bug in the normalizer, not in ingest),
  which is the intended behaviour.
- **Assumptions & out-of-scope**: the certificate is syntactic. It does not give LCNF a meaning, and the shared leaf
  tables (type classification, primitive-op table, mangling, shim signatures) stay trusted. Declarations outside
  the supported subset are *unvalidated*, not rejected (see §3, policy). Current coverage on the 8 benchmarks:
  213 of 296 declarations validated, 0 mismatches.

## 1. Motivation
Track C could not use a proven LCNF semantics (none exists in `Semantics/**`), so the mission fell back to
per-run translation validation. A validator that is never run protects nothing. Wiring it is what turns #166
from a theorem into a check on real compilations.

## 2. Exact files touched

| File | Frozen/protected? | Change |
| :--- | :--- | :--- |
| `LeanNative/IR/IngestValidate.lean` (new, Core) | no | move the *executable* part (`NCtx`, `normCode`, `normDecl`, `validateBody`, `validateDecl`) and the token type + `encCode` here. Needed because the layering lint forbids Core modules from importing `LeanNative.Proofs.*` |
| `LeanNative/Proofs/Ingest/{IngestEnc,IngestCert,IngestWit}.lean` | no | keep the theorems, now importing the Core module. Statements unchanged (no weakening) |
| `LeanNative/IR/LCNFIngest.lean` | TCB-adjacent, `TRUSTED.md` size-locked if it contains a flagged token | `ingestLocalImpureModule` additionally returns, per declaration, the validation verdict (`validated \| unvalidated reason \| mismatch`). Production lowering is untouched |
| `LeanNative/Driver/Main.lean`, `Driver/BuildExe.lean`, `Driver/Optimize.lean` | no | new flag `--validate-ingest[=warn\|strict]`; print a summary and a JSON receipt (`ingest_validation`: counts, list of unvalidated symbols with reason, list of mismatches) |
| `scripts/check_ingest_validation.py` (new) | protected (`scripts/**`) | reads the JSON receipt: fails on `mismatch_count > 0`, on a drop of `validated_count` below a pinned floor, and on a validated symbol that disappears (ratchet). `--self-test` included, like the other `check_*` scripts |
| `.github/workflows/ci.yml` | protected | one step in the **Tier-0 blocking job**, next to "Verify C runtime ABI synchronization": run `lean-native validate-ingest benchmarks/Wave3Dogfood/*.lean … --json` and `python3 scripts/check_ingest_validation.py` |
| `scripts/ci_classify.py` | protected | add the new script and the new Core file to the "touches tooling" classification so that the change is not treated as docs-only |
| `LeanNative/Proofs/AxiomAudit.lean` | protected | register the (already proven) `validateDecl_unique`, `ingest_validated_unique`, and any lemma that moves with the code |
| `TRUSTED.md` | protected | **no new entry**. Only if `IngestValidate.lean` contains a token listed in `TrustedGate` (`partial`, `unsafe`, `extern`, …) and must be listed. The design avoids all of them (fuel-bounded structural recursion, as in #166) |

## 3. Proposed definitions and semantics
- **Verdict** (Core, no proofs inside):
  ```lean
  inductive IngestVerdict | validated | unvalidated (reason : String) | mismatch
  def verdictOf (src : Decl .impure) (d : LNIR0.Decl) (pkgPfx) (callees) : IngestVerdict :=
    if validateDecl src d pkgPfx (callees := callees) then .validated
    else match normDecl src pkgPfx 16384 callees with
         | none   => .unvalidated "outside the validated subset"
         | some _ => .mismatch
  ```
  `verdictOf … = .validated ↔ validateDecl … = true` is a one-line lemma, so the verdict inherits
  `ingest_validated_unique`. (`.mismatch` is only reached when the normalizer *did* derive a term and ingest
  disagrees.)
- **Policy.** `warn` (default for `lean-native build/optimize`): print the summary, never fail on `unvalidated`,
  **always fail on `mismatch`** (a mismatch is evidence of an ingest bug, not a coverage gap).
  `strict`: additionally fail on any `unvalidated` declaration. CI runs `strict` on a pinned allow-list of
  benchmark declarations that are validated today, and `warn` on the rest, with the floor ratchet.
- **Does not change what is compiled.** The verdict is computed from the same `src`/`d` pair the lowering already holds;
  the lowered module is byte-identical with and without the flag (checked by a CI step comparing `.ll` hashes).

## 4. What new trust it adds
- **None in the TCB.** No `TRUSTED.md` entry, no axiom, no `extern`/`unsafe`.
- The check itself is code that is *trusted not to be wrong in the safe direction only*: a bug in `normCode` can produce a
  false `mismatch` or a false `unvalidated` (annoying, fail-closed), but cannot make a wrong ingest `validated`,
  because `validated` means term equality with `normCode`'s output, and `normCode` is a separate traversal
  (a bug common to both would not be caught: N-version only, stated in #166).
- The script and CI step are tooling. They do not enlarge the proof's trusted base; they only increase what is checked on each run.

## 5. Proof obligations
1. **Unchanged statements.** `encCode_inj`, `validateDecl_unique`, `ingest_validated_unique` keep the exact statements of #166 after the move
   (diff must show only `import`/`namespace` changes).
2. `verdictOf_validated_iff : verdictOf src d … = .validated ↔ validateDecl src d … = true`.
3. `verdictOf_mismatch_sound : verdictOf … = .mismatch → (∃ t, normDecl … = some t) ∧ validateDecl … = false`
   (a mismatch never hides in the unvalidated bucket).
4. Non-vacuity (`IngestWit`, already in #166): `inc64` validates; two tampered declarations are rejected by `decide`.
5. CI negative test: a deliberately tampered declaration fed to `check_ingest_validation.py --self-test` must fail it
   (mutation test, in the style of `check_guard_mutation.py`).

## 6. CI and AxiomAudit impact
- New step in the Tier-0 blocking job: cost to be measured in the implementation PR (the validator is one extra structural traversal per declaration).
- AxiomAudit: +2 to +4 registered theorems; expected `[true,[],N]` with 0 `sorryAx`/custom axioms.
- `lean-native lint`: `layering` stays satisfied only if the executable part moves to Core (§2, first row). This is why the move
  is part of this brief and not a refactoring done on the side.
- Failure mode: if the validator disagrees on a benchmark, CI turns red with the symbol name and the first differing token.
  The fix is in the normalizer or in ingest, never in the allow-list.

## 7. Landing plan
1. This brief, reviewed by Thomas. 2. #166 merged (proof-only). 3. PR "move executable validator to Core" (no behaviour change, statements unchanged).
4. PR "CLI flag + receipt" (no protected path). 5. PR "scripts/CI step + ratchet" (`tier:spec-or-tcb-delta`).
