# Spec Card — Wave 2 Core SIMD: S1 vector lowering to LLVM `<N x iW>`

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `7794c3ead57ff076b656cc97e1bd81e23b641bf9` (S1 lowering, #35, merged as `ed8f11da`)
- **Track**: `feat/wave2-core-simd`
- **Covered files**:
  - `LeanNative/Backend/SimdChoose.lean` — lane count choice, saturation bound, payoff
    threshold, branch-free splat/swap enumeration (F2Simd-shaped step 1).
  - `LeanNative/Backend/LLVMAst/{Syntax,Eval,PP,Parse}.lean` — one additive `vbin` vector
    binop instruction.
  - `LeanNative/Backend/SimdLower.lean` — S1 lowering (emitters indexed by `VBinOp`).
  - `LeanNative/Proofs/SimdCandidates.lean` — spec-op → `VBinOp` maps and the contract candidates
    (kept out of the core because core modules cannot import `LeanNative.Semantics`).
  - `LeanNative/Proofs/SimdLoweringProofs.lean` — contract instances.
  - `LeanNative/Tests/Wave2CoreSimdTests.lean` — executable agreement, mutants, witnesses.

### Spec Card: `LeanNative.Backend.SimdLower` (`lean-native@ed8f11d`)

- **Intent & violation harm:** discharge the S1 part of roadmap gate 1 (`docs/ROADMAP_V3.md:133-150`):
  every `portableShapes` vector op has real LLVM-vector emission and an agreement theorem against the
  scalar `evalPrimOp` reference fixed by `LeanNative.Semantics.Wave2Specs`. This card covers S1 only; the S2
  contracts of the frozen card are not discharged here. A carry between
  lanes, an unmasked shift, a wrapped lane or shuffle index, or a dropped reduction lane returns wrong
  data with no trap.

- **Layering:** `SimdChoose` and `SimdLower` live in the clean core (`LeanNative.Backend`, already
  globbed) and import `IR.Types` / `LLVMAst` only (the `layering` lint forbids `LeanNative.Semantics`
  in core). The `LaneOp`/`ShiftOp`/`ReduceOp` → `VBinOp` maps and the six candidates (`lanewiseCand`, `shiftCand`,
  `extractCand`, `insertCand`, `shuffleCand`, `reduceCand`) live in
  `LeanNative.Proofs.SimdCandidates`. `LNIRType` stays `scalar`/`obj`/`unit` and
  `LLVMLower.lean` stays untouched: the vector must be a runtime value rather than an LNIR0 type, so
  lane selection is a lowering choice recorded by `SimdChoose`, not a type.
  - **When it is even worth emitting SIMD under that representation.** A vector value is a list of
    clamped 64-bit lanes, so it pays packing on entry and unpacking on exit. `SimdChoose` fixes the
    arithmetic rather than asserting it: `expectedPayoff ops n = ops * (n - 1)` is the scalar ops saved
    after one vector op costs one vector op per group of `n` lanes. `chooseLanes` returns the first
    prefix count whose payoff reaches a `threshold`, capped at `saturation`.
    `simdChoice_le_saturation` and `simdPayoff_mono_ops` prove that the search never exceeds the
    saturation bound and that the payoff is monotone in the op count. **Nothing calls `chooseLanes`
    today**: no emitter consults the threshold, so the claim "SIMD is emitted only above a threshold"
    does not hold yet. It becomes a property of the compiler only once `LLVMLower` wiring uses it.
  - **Branch-free enumeration for a future F2Simd-shaped lowering.** `splat`/`select`/`swap` are stated
    as total `Bool`-indexed functions over lane lists, with `select_bswap_vpshufb` turning "is this
    shuffle the byte-reverse permutation at every alignment" into a decidable, branch-free check the
    emitter can evaluate without a runtime branch. This is step 1 of the SIMD shape only; it emits
    nothing and is labelled as such (see below).

- **Contract shape:** the five frozen S1 contracts, with the lowering as candidate:
  `simdLanewiseContract`, `simdShiftContract` (mask = `vbin and` with the `bits-1` splat before the
  shift, never an unmasked amount, since an unmasked over-wide amount is `poison` in LLVM),
  `simdExtractInsertContract`, `simdShuffleContract`, `simdReduceContract` (lane-0-seeded left-fold chain
  of `extractelement` plus scalar `add`/`mul`/`and`/`or`/`xor`, which is exactly the fold `reduceRef?`
  fixes). Real vectors use the additive `LLVMInstr.vbin`, printed as `%d = add <N x iW> %a, %b`; no
  existing constructor changes shape, and the roundtrip proof is extended only with the new case.
  The shift-mask splat is the standard LLVM idiom, emitted in-sequence: `insertelement` of the scalar
  mask into lane `0` of `zeroinitializer`, then `shufflevector` with an all-zero mask. No aggregate
  vector constant is ever emitted.

- **Requirement mapping** (theorems in `LeanNative/Proofs/SimdLoweringProofs.lean`):
  - `S1 (lanewise ALU)` -> `SimdLower.lanewiseInstrs` (one `vbin add/sub/mul/and/or/xor`), `lanewiseCand_contract`
  - `S1 (masked shifts)` -> `SimdLower.splatInstrs` + `shiftInstrs` (`vbin and` with the `shiftMask64` splat, then
    `vbin shl/lshr/ashr`), `shiftCand_contract` (lane identity `shiftLane_facts`, proved bitwise via
    `shlLane`/`lshrLane`/`ashrLane`/`signExtendTo64_eq`, no `bv_decide`)
  - `S1 (extract / insert)` -> existing `extractelement`/`insertelement` (index `i64`), `extractInsertCand_contract`
  - `S1 (shuffle)` -> existing `shufflevector`, `shuffleCand_contract`. `shuffleInstr` returns `none` for a
    mask with any entry `≥ 2^32`: masks print as `i32` constants and LLVM truncates
    `i32 4294967297` to `1`, so emitting it would make the model disagree with clang. The contract is
    unaffected (such entries are already `≥ 2 * lanes`, where it requires `none`).
  - `S1 (reduction)` -> `SimdLower.reduceInstrs`/`reduceGo` (lane `0` seeds the accumulator, lanes `1..N-1`
    are extracted and folded with the scalar op), `reduceGo_sim`, `reduceCand_contract`. There is no
    identity element: `reduceRef?` is lane-0 seeded and every portable shape has `N ≥ 2`.
  - `LLVMAst vector binop` -> `LLVMInstr.vbin` (`Syntax.lean`), `Eval.vbinValue`/`vbinLane?`,
    `PP.ppVBinOp`/`PP.ppInstr`, `Parse.parseVecBinInt`/`parseVecShiftInt`/`WellFormedInstr`,
    `VecOperandWellFormed`; new `vbin` case of `ppModule_roundtrip` in `ModuleRoundtripProofs.lean`
  - `lane choice` -> `SimdChoose.chooseLanes`, `simdChoice_le_saturation`, `simdPayoff_mono_ops`
  - `F2Simd step 1` -> `SimdChoose.select`, `select_bswap_vpshufb`

- **Reachable positive traces (agreement witnesses):** lowered sequences run through the LLVM
  evaluator and return the scalar reference value for the frozen witnesses (`v4i32` add wrap, `v16i8`
  masked `shl` by `9`, `v2i64` extract/insert, `v4i32` shuffle `[0,4,1,5]`, `v4i32` reduction `= 10`),
  and a `vbin`-containing module prints, parses back to the same module, and evaluates to the same
  vector (`LeanNative/Tests/Wave2CoreSimdTests.lean`).

- **Epistemic boundary:**
  - **Proved (`kernel-checked`):** the five contract instances above, for every `portableShapes` shape and
    every admitted lane list (`VecWF`). All of them, plus `shiftLane_facts` and the two `SimdChoose`
    lemmas, are registered in `pureKernelTheorems` (`propext`/`Classical.choice`/`Quot.sound` only; no
    `bv_decide`, so `TRUSTED.md` needs no new entry).
  - **Mutant-refuted (implementation-level, kernel theorems `¬ <frozen contract> mutant` in
    `LeanNative/Proofs/SimdLoweringProofs.lean`, registered in `pureKernelTheorems`, replayed by `#guard`s in
    `LeanNative/Tests/Wave2CoreSimdTests.lean`):** `carryAddMutant_not_contract`,
    `unmaskedShiftMutant_not_contract`, `wrapExtractMutant_not_contract`, `wrapShuffleMutant_not_contract`,
    `dropLaneReduceMutant_not_contract`. Concrete traces below are the `#guard` inputs in
    `Wave2CoreSimdTests.lean`, not the kernel theorems' witnesses: the theorems refute each mutant on
    their own `v2i64` inputs (the same as the `#guard` for `carryAddMutant` and `wrapExtractMutant`;
    `shl [1, 1]` by `[64, 0]`, shuffle mask `[5]` and reduction of `[1, 2]` for the other three):
    `carryAddMutant` (one 128-bit add: `[2^64-1, 0] + [1, 0]` gives `[0, 1]`, the lowering gives `[0, 0]`);
    `unmaskedShiftMutant` (`shl <16 x i8>` by `9` without the mask is `poison`, hence `none`; the masked
    lowering returns a vector); `wrapExtractMutant` (index `3` on a 2-lane vector wraps to lane `1`; the
    lowering returns `none`); `wrapShuffleMutant` (mask entry `9` on `v4i32` wraps to `1`; the lowering
    returns `none`); `dropLaneReduceMutant` (dropping the last lane gives `6`, the reference gives `10`).
    Each mutant is compared against the lowered implementation, not only against the reference.
  - **Unchecked (caller obligations & TCB):**
    - `ppModule_roundtrip` covers `vbin` only for operands satisfying `VecOperandWellFormed`
      (register, global, `zeroinitializer`, `poison`). Aggregate vector constants in a `vbin` operand are
      outside the proved roundtrip fragment; the lowering never emits them.
    - **Poison granularity.** `vbinValue` turns the whole vector into `poison` when any input lane is
      `poison` or any shift lane amount is `≥ W` (`vbinLane?` returns `none`), and `lanesOfVal` rejects a vector with any `poison`
      lane. LLVM poison is per lane, so the model is conservative: it never returns a defined vector LLVM
      would not, but it can reject a vector whose other lanes LLVM would still define.
    - **Lane count.** `vbin`'s evaluator does not compare the operand lane count with the `n` in the
      instruction: lanes are combined with `zipWith`, so mismatched operands are truncated, not rejected.
      The contracts only cover `VecWF` inputs (exactly `s.lanes` lanes), where the two agree.
    - **Register names (must fix before `LLVMLower` wiring).** `SimdLower` uses fixed register names
      (`%ln.simd.a`, `%ln.simd.b`, `%ln.simd.out`, `%ln.simd.splat`, `%ln.simd.masked`, `%ln.simd.tmpname.*`). Two S1
      sequences emitted into one function would define the same register twice, which is not valid SSA.
      The proofs run each sequence in its own state, so they do not see this. Before any `LLVMLower` path
      emits these sequences, the names must take a per-site unique suffix.
    - No LNIR0 declaration lowers to `vbin` yet: there is no `LLVMLower` path producing it, so no LNIR0
      program's result is covered by these theorems. Wiring `SimdChoose` into `LLVMLower` is a later wave.
  - **Outside scope:** F2-linear/vector-search kernels (step 2: broadcast-compared `byte`/`u8` views,
    `vpshufb`-indexed trees, `clmul`), S2 kernels, `Float` lanes, and widths other than 128/256 bits.
    The frozen card places those shape questions outside the per-op agreement lock; they are not claimed
    here.

## What is NOT done

Step 2 of the F2Simd move (byte-view broadcast compare as `bytes == splat(x)`, `clmul` low-64
multiplication, and a `vpshufb`-indexed groupwise tree) is not implemented. There are no new contracts for it and no emission: this PR is the S1 lanewise
`add/sub/mul/and/or/xor` per-op lock plus the `vbin`-based masked shifts, shuffle, extract/insert and
the lane-0-seeded reduction. No theorem in this repository covers F2-shaped SIMD code; the frozen
card `SPEC_CARDS/WAVE2_SIMD_GPU.md` places those shapes outside its per-op lock.

## Frozen-file edit

`LeanNative/Proofs/AxiomAudit.lean` — append-only: one `import` (`LeanNative.Proofs.SimdLoweringProofs`)
and entries appended to `pureKernelTheorems`. Checker logic is unchanged. This
follows the precedent of #19 (`a7b0a17`) and is stated in the PR body.

Follow-up to #35: five more entries appended to `pureKernelTheorems` (the mutant refutations
`*Mutant_not_contract`); no new import (they live in `SimdLoweringProofs`) and checker logic unchanged.
