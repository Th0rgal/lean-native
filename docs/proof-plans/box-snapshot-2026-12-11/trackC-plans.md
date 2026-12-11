

<!-- ===== source: trackC/trackC-plan.md ===== -->

# Track C (fallback route): ingest translation validation. Plan, 2026-12-11 09:16 WET

## What exists in the repo
- `LeanNative/IR/LCNFIngest.lean` (820 lines): `lowerImpureCode : Nat → IngestCtx → Lean.Compiler.LCNF.Code .impure → Except String (LNIR0.Code × IngestCtx)`
  and `lowerImpureDecl`. The input is Lean core's `Lean.Compiler.LCNF.Code .impure`. Those types carry `Expr` types,
  `FVarId`s and nested `Array`s, and have no DecidableEq (Expr's `==` is an extern).
- `LeanNative/Certs/LCNFSem.lean`: a private toy straight-line evaluator (Nat values, its own syntax, explicitly
  "does not claim agreement with LCNFIngest"). It is **not usable** as an LCNF semantics for ingest.
- Semantics/** is frozen (the LCNF semantics Spec Brief is still waiting on Thomas). **There is no usable LCNF semantics.**

## Design: per-run translation validation with a syntactic certificate
- `encCode : LNIR0.Code → List Tok` is an injective token printer. Tok is a nested `Sum` of DecidableEq leaves:
  Nat, String, LNIRType, Lit, PrimOp, GuardCond, Param, ScalarTy.
- `normCode : Nat → NCtx → LCNF.Code .impure → Option (List Tok × NCtx)` is an independent normalizer of the LCNF input
  into the same token language. It is a second traversal written from the documented ingest table, with its own
  numbering context. On a subset it shares the leaf tables `classifyImpureType?` and `matchScalarPrimOp?` with ingest.
- `validateCode src c := (normCode src == some (encCode c))`, and likewise for declarations.
- **Proven:**
  - `encCode_inj` (the hardest lemma): `encCode c₁ ++ r₁ = encCode c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂`.
  - `validate_unique`: two LNIR0 codes that validate against the same source are equal.
  - So a `true` certifies that the production ingest output is exactly the unique LNIR0 term whose encoding is
    `normCode src`. The 820-line ingest agrees with an independent re-derivation, compared exactly (term equality,
    not printed strings).
- **Not certified:** the meaning of LCNF, or that `normCode` matches Lean's/EmitC's semantics (trusted, N-version
  only). The shared leaf tables (type classification, primitive-op table, mangling) are trusted. So are anything
  outside the supported subset (validation returns false there) and the CoreM extraction (`impureExt`, callee info).
- Subset for v1: `return`, `let` of a uint literal, `let fap` of a non-compare scalar primitive, `inc`/`dec`, and
  `cases` (ctor alternatives and default) on declarations with parameters. Calls, jp/jmp, projections and ctors
  come later.

## Steps
1. encCode + encCode_inj (hardest; done first).
2. normCode for the subset, validateDecl, validate_unique.
3. Witness: a concrete `.impure` decl built by hand that validates by `decide`, and a tampered LNIR0 decl rejected by `decide`.
4. Benchmarks: run ingest plus validateDecl over the impure decls of the 8 benchmarks (CoreM script, like the cov tools).
5. Wiring into the CLI or CI needs Driver/scripts changes, so it is a follow-up.

## Progress (09:30 WET)
- Implemented: IngestEnc.lean, IngestCert.lean, IngestWit.lean (3 new files, 396 non-doc LOC). Builds, check.sh green [true,[],3065].
- Witness: inc64 validates; add→sub and [0,1]→[0,0] tampers rejected by decide (after rewriting with the `inc64_norm` rfl lemma, because kernel `decide` gets stuck on Name.mangle/Name.toString).
- Benchmarks: 213/296 validate, 0 mismatches (cov6.txt).


<!-- ===== source: trackC/STREAMS.md ===== -->

# Track C parallel push (Thomas, 2026-12-11 14:25-14:26 WET)
Single big PR, updated regularly. Shared branch: prover/trackC-lcnf-semantics (base: main).
Spec: docs/proof-plans/C-ingest-spec-brief.md on main (merged). Defaults taken for its §7: (1) Semantics/LCNFEval.lean protected file, ns LeanNative.Semantics.LCNFImpure; (2) share Val/Heap/HeapObj with HeapAndPrim; (3) reset timing via HeapRel, fallback (a) narrowed ResetDisciplined; (4) closures (pap, applied fvar) phase 2; (5) full inductive ingest_sound is the target, checkIngest translation validation is fallback; (6) lives under Semantics/.
File ownership (only edit your own files; push only them):
- C1: LeanNative/Semantics/LCNFEval.lean, LeanNative/Proofs/Ingest/LCNFEvalWit.lean (witness + mutant), TRUSTED.md line-lock entry for LCNFEval (brief §5 says the implementation PR adds it). C1 opens the draft PR.
- C2: LeanNative/Semantics/LCNFPrim.lean (lcnfScalarFap from Lean core BitVec/UIntN ops), LeanNative/Proofs/Ingest/PrimAgree.lean (agreement with matchScalarPrimOp?/evalPrimOp).
- C3: LeanNative/Proofs/Ingest/IngestRel.lean (VarRel, eraseWorld, HeapRel, release, reset/reuse timing lemmas), more files LeanNative/Proofs/Ingest/IngestRel*.lean as needed.
- C4: LeanNative/Proofs/Ingest/IngestUnfold*.lean (lowerImpureCode per-construct equations, IngestCtx invariants), LeanNative/Proofs/IngestSoundness.lean (ingest_sound).
- Shared import/aggregator files (LeanNative.lean, lakefile, AxiomAudit): only C1 edits them; others ask in their report.
Build protocol: own worktree /workspace/trackC/w<ID> (git worktree add from origin/main, cp -a /workspace/lean-native/.lake into it). Single-file checks (`lake env lean File.lean`) may run in parallel. Any `lake build` / full gate: wrap in `flock /workspace/trackC/build.lock`. Box: 8 cores, 15 GB RAM, no swap; use LEAN memory bounds (e.g. `-DmaxHeartbeats` defaults, `ulimit -v 4000000` for single-file checks).
Pushing: gh is not logged in; push files through the GitHub connector to the shared branch (one commit per update, only your files; refetch branch head before each push, never force). Full local gate before each push of Lean files: build, lint, self-test, fast-check, audit-spec.
Rules: no sorry/admit/native_decide/new axioms; no weakening; if a statement is false, give smallest counterexample and shrink the fragment with a checked predicate. Don't merge anything. Don't touch CI wiring.
