# Track A — whole-module pass soundness

Base: `94d6896` (`origin/main`). Files this track may create or edit:
`LeanNative/Proofs/Passes/WordPeepholeSound.lean`,
`LeanNative/Proofs/Passes/InlineCasesSound.lean`,
`LeanNative/Proofs/Passes/UnboxSound.lean`,
`LeanNative/Proofs/Passes/PerceusReuseSound.lean`,
`LeanNative/Proofs/Passes/OptimizeModuleSound.lean`.
Do not edit `Semantics/**`, `TRUSTED.md`, `AxiomAudit.lean`, `LLVMLower.lean`, or
`PassProofsAndMutants.lean` (sample theorems stay; they are not the goal).

## Statement

`OmniEval` is a postcondition relation, not a fuel evaluator, and `LNIR0` is deterministic
under `ExternDeterministic`. Forward simulation is therefore stated as `RefinesOn`
(`Semantics/Equiv.lean`), which already has `refl` and `trans`.

```lean
theorem optimizeModule_refines (m : LNIR0.Module) (d : LNIR0.Decl)
    (hd : d ∈ supported m) (hdet : ExternDeterministic prog) :
    RefinesOn prog prog (AdmittedOf d) d.body
      (declNamed (optimizeModule m).1 d.name).body
```

`supported` is the fragment on which every pass is proved. It starts as straight-line
scalar code (no `jp`/`jmp`, no `guard`, no indirect `pap`/`apply`) and grows only when a
lemma is actually proved. Code outside `supported` is not claimed. The production
`optimizeModule` is not changed to reject it in this track: rejection of an unsupported
fragment belongs to `lowerModuleChecked` (track B), and shrinking a pass would be a
behavior change that needs its own spec brief.

## Invariant

Per pass, a relation `R` between source and target states:

- environments: every live source `VarId` denotes the same `Val` in the target, or
  (Unbox) a boxed/unboxed pair related by `boxRel`;
- heap: identical, except Perceus, where refcount of each address equals the number of
  live references in the source environment plus caller roots;
- fuel is not needed: `OmniEval` derivations are the measure.

## Order and hardest lemma

1. **WordPeephole** (first, easiest). One generic lemma
   `rewriteOp_preserves_evalPrimOp`: if `rewriteOp wenv op args = step` and `wenv`
   agrees with `env`, then `evalPrimOp` of `step` equals `evalPrimOp op` on the same
   arguments. Each algebraic rule is one `bv_decide` fact
   (`x * 2^k = x <<< k`, `x &&& allOnes = x`, `(x ^^^ y) ^^^ y = x`, …), discharged
   per `ScalarTy` width that the rule mentions. Hardest rule: power-of-two strength
   reduction, because `exactPow2Shift?` searches and `s.clamp` masks. Fallback: prove
   only the rules whose right-hand side is `.lit` or `.op .copy`, and leave
   `litThenOp` (the shift rewrite) out of `supported` with the rule named.
2. **InlineCases.** Inlining a call whose body is itself `supported` and acyclic
   (no `jmp` back to a `jp` that encloses the call site). Hardest lemma: the
   substitution of the callee environment into the caller continuation preserves
   `OmniEval`. Fallback: prove `cases`-of-`ctor` and `cases`-of-`lit` only, which
   are local and do not substitute a whole body.
3. **UnboxScalarTuple.** `boxRel v u` says `u` is the scalar `v` boxes, or the
   flat tuple of scalars `v`'s fields are. Hardest lemma: a non-escaping alloc
   deleted by the pass is absent from the observable `ValTree`. Fallback: scalar
   `box`/`unbox` roundtrip only (already true on one sample; lift it off the sample).
4. **PerceusReuse** (last). Invariant: `h.rc a = liveRefs env roots a`. Reuse is
   an alloc-after-free when the slot is unique, so the reused address may differ
   from a fresh alloc and only `observe` (not heap identity) is preserved.
   Hardest lemma: `heapReuse` on a unique object denotes the same `ValTree` as
   `heapRcDec` then `heapAlloc`. No mechanized precedent; expect this to fail.
   Fallback: prove RC borrow-pair cancellation (`rcInc n; rcDec n` is identity on
   a live object) and record reuse as blocked with the counterexample.

## Composition

`optimizeModuleCore_eq` already says `optimizeModuleCore m = (optimizeModule m).1`.
Compose the four `RefinesOn` lemmas with `RefinesOn.trans` in pipeline order
(inline, unbox, perceus, peephole — the order `defaultPasses` actually runs, which
is not the order these proofs are built).

## Non-vacuity

Each pass file ships one concrete positive trace (a two-instruction program the
pass rewrites, with both sides evaluated) and does not delete the sample theorems
in `PassProofsAndMutants.lean`.
