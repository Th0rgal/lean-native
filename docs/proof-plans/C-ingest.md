# Track C — LCNF ingest translation validator

Base: `94d6896`. Toolchain pin: `leanprover/lean4:v4.36.0` (`lean-toolchain`).
Files this track may create:
`LeanNative/Certs/LCNFSem.lean` (the semantics and the checker — executable
definitions live outside `Proofs/**`),
`LeanNative/Proofs/Ingest/LCNFCertSound.lean` (soundness only).
Do not edit `LCNFIngest.lean` until a certificate is produced and checked; the
ingest function stays the untrusted translator.

## Why a validator, not a proof of `lowerImpureDecl`

`Lean.Compiler.LCNF` has no published semantics and has changed between Lean
releases. A theorem quantified over `Lean.Compiler.LCNF.Decl` would take the
compiler frontend as ground truth, which it is not. The defensible artifact is a
per-module certificate: ingest emits it, a checker accepts it, and the checker
is proved sound against a semantics we write and pin to v4.36.0.

## The semantics (modelled on Counting Immutable Beans, appendix)

`LCNFSem.lean` defines a fuel-indexed evaluator for the `.impure` fragment only:

```lean
inductive LResult where
  | val    : LVal → LResult
  | trap   : LResult
  | timeout : LResult

def evalLCNF : Nat → LEnv → LCode → LResult
```

Covered constructors: `let` of a literal, a primitive (`box`/`unbox`/`proj`/
scalar arith), `ctor`, `return`, `case` on a constructor or literal, `jmp`/`jp`
with fuel, `inc`/`dec`. Explicitly excluded, and rejected by the checker:
`unreach`, `pap`, indirect `fvar` apply, `sset`/`uset`/`oset`, `reset`/`reuse`,
world tokens other than erased `lcVoid`, and any callee that is not a primitive
or a function inside the same module. The excluded forms are named in
`LCNFSem.lean` as a `def rejected : LCode → Bool`, not omitted silently.

`LVal` is scalars, immediates, and constructor nodes with a refcount. The
refcount rules follow the Beans paper: `inc`/`dec` adjust the count, `dec` to
zero drops the node, and no other operation changes it.

## The certificate

A certificate for one module is the pair `(lcnfDecl, lnirDecl)` plus the ingest
fuel and the callee table that `lowerImpureDecl` consumed. The checker
re-executes `evalLCNF` and `evalLNIR` (the track-A evaluator, once it exists; a
local scalar evaluator until then) on a finite set of input vectors carried in
the certificate and demands equal `LResult`. That is a checker, not a proof that
ingest is correct for all inputs.

## Soundness

```lean
theorem checker_sound (c : Certificate)
    (h : check c = true) (v : LVal) :
    evalLCNF c.fuel c.env c.lcnf ≠ .timeout →
    agree (evalLCNF c.fuel c.env c.lcnf) (evalLNIR c.fuel c.lnir)
```

The theorem says: if the checker returned true, then on every input vector
inside the certificate the two evaluators agree whenever the LCNF side did not
time out. It does not say ingest is correct off those vectors. That gap is
stated in the theorem and later in `TRUSTED.md` by the track-D PR, not before.

## Hardest lemma

`case` on a constructor: the branch selected by tag equals the branch
`matchCases` selects in `LNIR0`, including the literal-default branch. Fallback:
drop `case` from the fragment and certify only straight-line `let`/`return`.

## Pinned toolchain

The certificate records `lean-toolchain` contents. The checker rejects a
certificate whose recorded toolchain is not `leanprover/lean4:v4.36.0`.
