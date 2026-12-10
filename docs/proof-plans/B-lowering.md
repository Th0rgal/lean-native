# Track B — LLVM subset and `LLVMLower` simulation

Base: `94d6896`. Files this track may create:
`LeanNative/Proofs/Lowering/LLVMSubset.lean`,
`LeanNative/Proofs/Lowering/EmitterInSubset.lean`,
`LeanNative/Proofs/Lowering/LowerSim.lean`.
`LeanNative/Backend/LLVMAst/Eval.lean` and `Syntax.lean` are read-only here.
`LLVMLower.lean` is frozen: a change to `lowerModuleChecked` needs a Spec Brief PR
first and is not started until that PR is open.

## What already exists

`LLVMAst.Eval.stepInstr` is a fuel-indexed interpreter. `ExecOutcome` is
`returned v | ub reason | outOfFuel`. `undef` is parsed and pretty-printed, and
`evalOperand` maps `constUndef` to `poison`. Poison is a first-class `LLVMVal`.
There is no `execModule`. `lowerModuleChecked` is `assembleModule` then a
parse/pretty roundtrip (`verifyModuleRoundtrip`); it does not check a semantic subset.

## Statement

Define `InLLVMSubset : LLVMModule → Prop` in the proof file (no new inductive in
`LeanNative/Proofs/**` — `turbo-lean.toml` forbids them; use a `def`/`Bool`
predicate over the existing AST):

- no `constUndef` operand and no `undef` constant anywhere in the module;
- the only instructions are: integer binop with no flags, `icmp`, `select`,
  `load`/`store` of an integer or pointer through an `alloca` or global in the
  same function, unconditional `br`, `ret`, `call` of a declared function;
- poison may appear only as the result of an operator that the interpreter
  already flags (there are none in this subset, so poison is unreachable);
- no atomics, no `invoke`, no float, no vector, no `getelementptr` with a
  non-constant index.

```lean
theorem emitter_in_subset (m : LNIR0.Module) (arch : TargetArch)
    (ll : LLVMModule) (h : lowerModuleChecked m arch = some ll) :
    InLLVMSubset ll

theorem lower_sim (m : LNIR0.Module) (d : LNIR0.Decl)
    (hsup : InLowerFragment m d) (hdet : ExternDeterministic prog) :
    ∀ fuel, simObs (evalDecl fuel prog d) (execFn fuel ll d.name)
```

`InLowerFragment` is exactly the `LNIR0` the emitter translates into `InLLVMSubset`:
straight-line scalar code plus direct calls. `simObs` relates an `LNIR0`
observation (`ValTree`) to the `LLVMVal` returned by the interpreter, or relates
`timeout` to `outOfFuel`. `ub` on the LLVM side is forbidden by `InLLVMSubset`.

## Hardest lemma

`stepInstr` on a `load` after `store` of an integer through an `alloca` returns
the stored bits, with no poison byte in between. Memory in `Eval.lean` is a byte
list with poison bytes; the lemma is a serialize-then-parse roundtrip for
`i8`/`i16`/`i32`/`i64` only.

Fallback if that lemma fails three times: drop memory from the fragment. The
supported fragment becomes pure scalar SSA (binop, icmp, select, br, ret), and
`InLowerFragment` excludes `alloc`, `proj`, `load`-like ops. State the exclusion
in the theorem, do not weaken `stepInstr`.

## Rejection

Anything outside `InLowerFragment` is not claimed. Proving that
`lowerModuleChecked` returns `none` on it requires editing `LLVMLower.lean`,
which is frozen. First PR is the subset definition plus `emitter_in_subset` for
the scalar fragment the emitter already produces; the rejection proof waits on
the Spec Brief.

## Trusted, unchanged

`clang`, `llc`, `lld` and the CPU. This track proves the interpreter, not LLVM.
