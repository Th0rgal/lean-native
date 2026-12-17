# Wave Next-4: closures, lean4lean translation and multi-ISA CFG validation

- Repository: `lfglabs-dev/lean-native`
- Base Commit: b0d32bc8 (`b0d32bc8754f4982c6f6bda44d9a2096a4869e87`)
- Track: `feat/wave4-closures-lean4lean-cfg-tv`
- Kernel checks: `LeanNative/Proofs/AxiomAudit.lean` and
  `LeanNative/Tests/WaveNext4ClosuresMultiIsaSpecLock.lean`.

## 4A. Closure application

`LeanNative/Semantics/Wave4ClosureSpecs.lean` shares `maxApplyArity` with the fvar
path in `LeanNative/IR/LCNFIngest.lean`: zero arguments mean copy, 1 through 16
select the `lean_apply_1..16` forwarders, and larger calls are rejected.
`LeanNative/Proofs/Lowering/ClosureApplyProofs.lean` proves fuel erasure and
reconstruction (`wave4ApplyFuel_iff`). `closure_apply_omni_correct` gives agreement
with `Wave1Specs.ClosureApplySpec` under the cap; `wave4ApplyShim_rejects_over_cap`
excludes all larger applications. This is a relational heap model, not verification
of the C runtime implementation.

The under witness allocates at 2. Saturating with 8 returns a closure at 1;
applying the remaining 9 returns 9. Increasing the arity or dropping a capture
before shim dispatch changes saturation. Dropping the continuation of the fuel
rule loses the tail result. All three mutants fail their respective postconditions.

## 4B. Structural agreement

`verification/lean4lean-bridge/Lean4LeanBridge/Agreement.lean` and its root audit
cover 114 translation, de Bruijn, application-spine, level and supporting theorems.
For example, `unfoldApps` preserves argument order through translation to `vAppN`.
There is no `evalKernelExpr` evaluator equivalence or full kernel-checker theorem.
`MirroredModel.lean` copies only the `ExprVal` through `isSupportedValueType` slice
of `LeanNative/Semantics/ExprDenote.lean`.

`scripts/check_lean4lean_bridge_sync.py` checks the mirror, manifest and upstream
`VExpr`/`VLevel` digests at `digama0/lean4lean` revision
`d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436` on Lean 4.36.0. Offline conformance
allows an absent checkout; tier1-bridges fetches the pins and builds the package
to run `#verify_lean4lean_bridge_axioms`.

## 4C. Relocated byte images

`LeanNative/Semantics/MultiIsaReloc.lean` and
`LeanNative/Proofs/Continuity/MultiIsaCFGTV.lean` cover x86 PLT32/PC32, A64
CALL26/CONDBR19 and RV32 JAL/BRANCH. `reloc_backward_images` pins signed fields
inside concrete images; `reloc_backward_mutants_refuted` and
`reloc_applicator_off_by_delta` distinguish clamping, wrong bases and wrong targets.
These are aligned, in-range examples with fixed instruction forms. The model
does not validate arbitrary ELF objects, overflow or compiler-emitted code.

- `X86Machine`: `x86_call_witness` and `x86_branch_witness` exercise call and JE.
- `RV32Leaf`: `rv_img_exec` proves for all x, y and ra that the image returns 2
  on equality (five steps), 3 otherwise (four), at `ra & 0xfffffffe`.
  `rv_inv_branch_exec_mutant_refuted` and `rv_bad_jal_exec_mutant_refuted` compare
  returned values. `rv_call_decodes` separately executes a linking JAL and JALR.
- A64 is a fuel-bounded leaf harness with Nat registers, unshifted register CMP,
  equality flag, EQ/NE only, CBZ/CBNZ, shifted MOVZ, BL and RET X30. A return
  to the configured exit PC ends the trace; the BL probe stops at continuation 4.
  Other returns follow X30 without automatic link restoration. The diamond and
  CBZ/CBNZ results quantify over inputs; the BL witness is concrete. There is no
  stack, general ABI, memory, full flag model or architectural refinement claim.
  `a64_leaf_boundaries` tests shifted MOVZ, unsupported conditions and clobbered X30.

Wrong call/branch targets and inverted conditions are refuted on concrete images.
