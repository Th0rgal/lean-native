# Spec Brief: `lean_native_rt_byte_array_uget64le`, a 64-bit little-endian read shim (Phase 2, xxh64Slice)

- **Status**: proposal only. This document adds no Lean, C or script code. It asks for `@Th0rgal` sign-off
  before the frozen and protected files listed in §2 are edited in follow-up `tier:spec-or-tcb-delta` PRs.
- **Owner**: Lean-Native Prover mission (Thomas's autonomous proof campaign).
- **Approval**: on 2026-12-11 (10:15 Lisbon time) Thomas approved opening this brief and accepted an
  **exception to the mission rule "no new `TRUSTED.md` entry"** for exactly this one helper. The exception
  is limited to the symbol below. Nothing here authorises any other new shim.
- **Base**: `main` (Lean `v4.36.0`). Depends on the shim-semantics oracle of
  [`B-spec-brief.md`](B-spec-brief.md) (#149, approved 2026-12-11): the shim's meaning is stated in the
  parametric `ShimOwn` interface that brief introduces.

### Spec Brief
- **Reason**: `spec:relax-constraint`. The runtime ABI is a closed table (`allRuntimeShimAbis`, 165 symbols,
  `TRUSTED.md` "Native C runtime shim"), and the mission forbids growing it. The only large lever left on
  `xxh64Slice` needs one more entry.
- **Property & concrete harm prevented**: a new shim is new trusted code. The brief limits the trust to a
  one-line forwarder whose meaning is *defined* as eight already-modelled byte reads, so a wrong shim cannot
  be hidden behind the benchmark gate. The harm if it were wrong: a mis-ordered byte (big-endian result) or an
  out-of-bounds read would corrupt the xxh64 digest. The gate's `digest match` check and the Lean-level refinement
  lemma (§5) both catch the first. The second is excluded by the precondition in §3.
- **Assumptions & out-of-scope**: the C implementation of the shim is trusted (as the other 165 are). Big-endian
  hosts are out of scope: the C file fails to compile there (`#error`), so the shim cannot silently change meaning.

## 1. Motivation (measured)
`benchmarks/Wave3Dogfood/Xxh64Slice.lean` reads a word with `readWord64LE`: eight proof-indexed
`ByteArray.uget` loads joined by `zext/shl/or`. `lean-native optimize` lowers each to
`lean_native_rt_byte_array_uget`. Notes: `/workspace/phase2/xxh64-plan.md` (Phase 2 working notes).

- The hot loop of `mixBlocksU` does 32 shim calls per 32-byte block, then 4 × `mix64Word`. ThinLTO inlines
  all of them, but nothing combines the loads. Each keeps the checks of `lean_byte_array_uget`.
- Estimated gain from fusing 8 loads into one: **30–45 %** of the sweep (7/8 of the checked loads removed).
- Noise floor on the shared box (A/A spread, N = 11): 1 % to 4.5 %. The benchmark gate (N ≥ 11, gain ≥ 2× the
  A/A spread, `error_count = 0`) therefore needs about ≥ 10 %. The other two candidates found
  (dead `imm` elimination, unboxing the `(u64 × usize)` return) are ≈ 0 % and ≤ 1.5 %: they cannot pass.
- So this is the only rewrite that can land a certified speedup on `xxh64Slice`.

## 2. Exact files touched

| File | Frozen/protected? | Change |
| :--- | :--- | :--- |
| `LeanNative/Backend/RuntimeAbi.lean` | TCB table (line-locked by `TrustedGate`) | add one `RuntimeShimAbi` entry after `lean_native_rt_byte_array_uget` |
| `runtime/lean_native_rt.c` | TCB, listed in `TRUSTED.md` with its line count | +1 prototype, +1 definition, +1 endianness guard (≈ +8 lines) |
| `TRUSTED.md` | protected (line-locked) | "165" → "166" symbols; line count of `runtime/lean_native_rt.c`; one bullet under **Trusted** |
| `scripts/check_runtime_abi_sync.py` | protected (`scripts/**`) | no logic change expected: `uint64_t` → `i64` is already in `C_TO_LLVM`. Add one self-test case that pins the new symbol |
| `LeanNative/Semantics/**` (the shim oracle from #149) | frozen | one new arm: the semantics of the symbol (§3) |
| `LeanNative/Proofs/Wave1SliceWorldLoweringProofs.lean` (or a new `…/ByteUget64Query.lean`) | not frozen | the `ProgEnv.extCall` query + refinement lemma (§5) |
| `LeanNative/Proofs/AxiomAudit.lean` | protected | register the new theorems (§6) |

The pass that introduces the call is **not** part of this brief. It is an ordinary Track A pass change, landed
with its own soundness proof after this brief is accepted.

## 3. Proposed definition and semantics

**C** (`runtime/lean_native_rt.c`):
```c
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "lean_native_rt_byte_array_uget64le requires a little-endian host"
#endif
LEAN_EXPORT uint64_t lean_native_rt_byte_array_uget64le(b_lean_obj_arg a0, size_t a1);
LEAN_EXPORT uint64_t lean_native_rt_byte_array_uget64le(b_lean_obj_arg a0, size_t a1) {
  uint64_t w; memcpy(&w, lean_sarray_cptr(a0) + a1, 8); return w;
}
```
`memcpy` (not a pointer cast) avoids unaligned-access and strict-aliasing UB, and compiles to one load on
x86-64 and arm64. Like `lean_native_rt_byte_array_uget`, it takes the array **borrowed** (`b_lean_obj_arg`)
and performs no bounds check: the caller's proof supplies `i + 8 ≤ size`.

**ABI** (`RuntimeAbi.lean`): `{ symbol := "lean_native_rt_byte_array_uget64le", paramTys := [.ptr 0, .int .i64], retTy := .int .i64 }`.

**Semantics** (shim oracle, in the same style as the existing `byteUgetQuery`):
```lean
/-- `lean_native_rt_byte_array_uget64le(a, i)`: the 8 bytes at `i` (`byteSliceStep h a i 8`), little-endian.
    The heap is unchanged. Undefined (query unsatisfiable) when the 8-byte slice is out of bounds. -/
def byteUget64leQuery (h : Heap) (args : List Val) (Q : Val → Heap → Prop) : Prop :=
  match args with
  | [.ptr base, .word .i64 i] =>
    ∃ bs, byteSliceStep h base i.toNat 8 = some (bs, h) ∧ Q (.word .i64 (leWord bs)) h
  | _ => False
def leWord : List (BitVec 8) → BitVec 64   -- Σ bs[k].zeroExtend 64 <<< (8 k)
```
It is **defined** through `byteSliceStep`, the slice read that already gives `byteUget` its meaning, so no new heap
primitive is introduced.

## 4. What new trust it adds (explicit)
- **One new `TRUSTED.md` entry** (the exception Thomas approved on 2026-12-11): the C function above is trusted
  to implement `byteUget64leQuery`, that is, to read 8 consecutive bytes of the array payload in little-endian order.
  `TRUSTED.md` changes: symbol count 165 → 166, new line count for `runtime/lean_native_rt.c`, one bullet.
- **Not added**: no new `extern` in Lean, no new `axiom`/`opaque`/`unsafe`, no new TCB file. The `TrustedGate`
  rules (`trusted-listed`, `trusted-size`) keep holding because the file is already listed.
- **Unchanged assumptions** (`TRUSTED.md` already lists them): `lean.h` layout of `lean_sarray_object`, `clang`/LLVM,
  single-threaded reference counts (the shim neither reads nor writes `m_rc`).
- The ABI sync check (`check_runtime_abi_sync.py`) verifies arity and slot types only. It cannot check the
  *meaning*. Meaning is covered by §5 (a Lean refinement lemma) and by the benchmark's digest comparison.

## 5. Proof obligations
1. `byteUget64le_refines_bytes`: for `h`, `base`, `i` with `byteSliceStep h base i 8 = some (bs, h)`:
   the shim query equals the value computed by the eight single-byte queries
   `readWord64LE`-style (`b₀ | b₁<<8 | … | b₇<<56`), i.e. `leWord bs` is the `zext/shl/or` fold.
   This is the lemma that makes the call-site rewrite sound.
2. `leWord_eq_fold`: a pure `BitVec` identity on the 8-element list (by `bv_omega`/`simp`, no `bv_decide`).
3. The query is *deterministic and heap-preserving* (`ExternDet`-style), so the existing `ExtRename/ExtGrow/ExtNorm` hypotheses of
   the pass-composition theorem hold for it.
4. A **non-vacuity witness** with concrete bytes: `[0x01,0x02,…,0x08]` reads as `0x0807060504030201`.
5. A **rejection** theorem for the pass (in its own PR): the fusion fires only when the eight offsets are
   `i, i+1, …, i+7` over the same array variable with the eight bound proofs present; any other shape
   (wrong order, a gap, a different array, fewer than eight loads) is left unchanged, with a counterexample
   for the reversed order.

The refinement of the C file itself against §3 is out of scope (C semantics) and stays trusted, as for every other shim.

## 6. CI and AxiomAudit impact
- `check_runtime_abi_sync.py --self-test` and the full run must stay green (new row on both sides).
- `lean-native lint`: `trusted-size` requires the line count of `runtime/lean_native_rt.c` in `TRUSTED.md` to match the new file exactly.
  Run `--fix` and review the diff.
- AxiomAudit (`#verify_lean_native_axioms`): the new theorems of §5 are added to the registered list. Expected: 0 `sorryAx`, 0 custom axioms.
  The audit count (`[true,[],N]`) grows by the number of theorems added.
- `Tier-1 HotPoly optimize sweep` and the benchmark: the first PR using the shim must show `error_count = 0`, matching digests, N ≥ 11 and a
  gain ≥ 2 × the A/A spread on `Xxh64Slice` (Phase 2 gate). It is reported but does not replace the Lean proof.
- Rollback: deleting the symbol from the three tables and the pass is mechanical; no other declaration depends on it.

## 7. Landing plan
1. This brief (docs only), reviewed by Thomas.
2. One PR: C + `RuntimeAbi.lean` + `TRUSTED.md` + sync-script self-test row (`tier:spec-or-tcb-delta`, `spec:relax-constraint`).
3. One PR: the shim-oracle arm and §5 lemmas.
4. One PR: the fusion pass with its soundness theorem and rejection proofs, then the benchmark.
