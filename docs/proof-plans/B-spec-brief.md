# Spec Brief (draft): Track B lowering, fail-closed fragment entry and LLVM shim oracle

Status: **draft, not started**. This brief proposes edits to frozen files. No frozen file is edited
until this brief is accepted. Owned by the Lean-Native Prover mission (Thomas's autonomous proof
campaign).

## Why
`lower_sim` (plan: Track B) proves that `LLVMLower` preserves meaning on the checked scalar fragment
`lfCode`. Two facts about the frozen code block a complete statement:

1. `lowerModuleChecked` accepts code outside the fragment. Object code (`imm`, `alloc`, `reuse`,
   `rcInc/rcDec` on objects, object `cases`, `box/unbox/proj*`, shim guards) lowers to
   `lean_native_rt_*` calls.
2. `Backend/LLVMAst/Eval.lean` fixes `extOracle := fun _ _ _ => none`, so every such call is
   `ub "unmodeled external call"`. The smallest counterexample to an unrestricted simulation is
   `f () := x := imm 0; ret x`: `OmniEval` returns `imm 0`, but the lowered `call lean_native_rt_box`
   is `ub`.

## Change 1: fail-closed entry point (`Backend/LLVMLower.lean`, wiring)
- Add `lowerModuleVerified (m) (arch) : Option LLVMModule := if lfModule m then lowerModuleChecked m arch else none`.
  `lfModule` is the `Bool` fragment checker that currently lives in `Proofs/Lowering/LowerSim.lean`;
  it moves to `Backend/LowerFragment.lean`, which is not a proof file.
- Driver: add `--verified-lowering`, which uses `lowerModuleVerified` and errors on `none`. The
  default path is unchanged, so production object code keeps compiling.
- Proof obligations, both in Track B: `lowerModuleVerified_rejects : lfModule m = false → lowerModuleVerified m a = none`,
  plus `lower_sim` stated on `lowerModuleVerified`.
- Rejected alternative: making `lowerModuleChecked` itself fail closed. It would reject every
  object program today.

## Change 2: parametric external oracle (`Backend/LLVMAst/Eval.lean`, read-only for Track B)
- Generalize `runCallWith` and `execFn` over `oracle : String → List LLVMVal → ExecState → Option (Option LLVMVal × ExecState)`,
  and keep `extOracle` as the default argument. All existing theorems instantiate the default, so
  they still hold by `rfl`.
- No shim is assumed correct. Phase 2 of Track B takes a **hypothesis** `ShimOwn oracle R` that mirrors
  `ExtOwn`. For each `lean_native_rt_*` symbol `f` and each related heap/memory pair `R h σ`, the
  oracle result relates to the `OmniEval` heap step of the operation `f` implements
  (`heapAlloc`, `heapRcInc`, `heapRcDec`, `evalPrimOp .box`, …). The hypothesis is stated in the
  theorem, never added to `TRUSTED.md`.
- Validating `ShimOwn` against `runtime/*.c` is out of scope (C semantics). It stays an explicit
  premise of the final Track D theorem.

## Not changed
`Semantics/**`, `TRUSTED.md`, `SPEC_CARDS/**`, `lakefile`, `.github/**`.
