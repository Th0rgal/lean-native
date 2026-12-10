/-!
# Wave 3 dogfood target 1 — `LeanSys.Hash.xxh64Slice`

Extracted from `Th0rgal/lean-sys@661b5c7` (`LeanSys/Hash.lean`, `LeanSys/Spec.lean:568`
`mix64Word`, `LeanSys/Posix.lean:137` `ByteSlice`) with the `@[csimp]` proofs from
`LeanSys/Wave3.lean` (§5.2), self-contained so it builds with core Lean only.

* `xxh64Slice` — the shipped kernel (`mixWords` strided core), unchanged. The benchmark hashes
  through this function.
* `xxh64SliceFast` — the certified kernel: the shipped kernel with its 32-byte block loop on
  `USize` offsets and proof-indexed `ByteArray.uget` loads (`mixBlocksU`).
* `xxh64Slice_csimp : @xxh64Slice = @xxh64SliceFast` — replaces the verbatim shipped kernel.
* `xxh64SliceRef` / `xxh64SliceOpt` — single-word `List.range` reference and its 32 B/step
  unrolling (`xxh64SliceRef_csimp`); `xxh64SliceRef_eq_shipped` ties the reference to the shipped
  kernel on in-bounds slices.
-/

namespace Wave3Dogfood.Xxh64

/-- `LeanSys.Posix.ByteSlice`: zero-copy view `ba[off, off + len)`. -/
structure ByteSlice where
  ba  : ByteArray
  off : Nat
  len : Nat

/-- `LeanSys.Spec.mix64Word` (`leansys_mix64_word`). -/
@[inline]
def mix64Word (acc word : UInt64) : UInt64 :=
  let z := (acc ^^^ (word * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  let z1 := (z ^^^ (z >>> 30)) * 0x94D049BB133111EB
  z1 ^^^ (z1 >>> 31)

/-- Total byte read: `ba[i]` when in bounds, else `0`. -/
@[inline]
def byteAt (ba : ByteArray) (i : Nat) : UInt8 :=
  if h : i < ba.size then ba[i] else 0

/-- 8-byte little-endian `UInt64` load at `off`, fully unrolled; out-of-range bytes read as `0`. -/
@[inline]
def readWord64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  if h : off + 8 ≤ ba.size then
    (ba[off]).toUInt64 |||
    ((ba[off + 1]).toUInt64 <<< 8) |||
    ((ba[off + 2]).toUInt64 <<< 16) |||
    ((ba[off + 3]).toUInt64 <<< 24) |||
    ((ba[off + 4]).toUInt64 <<< 32) |||
    ((ba[off + 5]).toUInt64 <<< 40) |||
    ((ba[off + 6]).toUInt64 <<< 48) |||
    ((ba[off + 7]).toUInt64 <<< 56)
  else
    (byteAt ba off).toUInt64 |||
    ((byteAt ba (off + 1)).toUInt64 <<< 8) |||
    ((byteAt ba (off + 2)).toUInt64 <<< 16) |||
    ((byteAt ba (off + 3)).toUInt64 <<< 24) |||
    ((byteAt ba (off + 4)).toUInt64 <<< 32) |||
    ((byteAt ba (off + 5)).toUInt64 <<< 40) |||
    ((byteAt ba (off + 6)).toUInt64 <<< 48) |||
    ((byteAt ba (off + 7)).toUInt64 <<< 56)

/-- Strided core: mixes 32-byte blocks (4 unrolled words), then single words. -/
@[specialize]
def mixWords (ba : ByteArray) (endOff : Nat) (i : Nat) (acc : UInt64) : UInt64 × Nat :=
  if h : i + 32 ≤ endOff ∧ endOff ≤ ba.size then
    let a1 := mix64Word acc (readWord64LE ba i)
    let a2 := mix64Word a1 (readWord64LE ba (i + 8))
    let a3 := mix64Word a2 (readWord64LE ba (i + 16))
    let a4 := mix64Word a3 (readWord64LE ba (i + 24))
    mixWords ba endOff (i + 32) a4
  else if i + 8 ≤ endOff then
    mixWords ba endOff (i + 8) (mix64Word acc (readWord64LE ba i))
  else (acc, i)
termination_by endOff - i
decreasing_by all_goals omega

/--
  High-throughput 64-bit word-strided hash over a zero-copy `ByteSlice` (`xxh64Slice`),
  processing 8 bytes per step via `LeanSys.Spec.mix64Word` (`leansys_mix64_word`).
  Guaranteed non-zero output (`if acc == 0 then 1 else acc`) for CAS digest compatibility.
-/
def xxh64Slice (s : ByteSlice) (seed : UInt64) : UInt64 :=
  let ba := s.ba
  let endOff := Nat.min (s.off + s.len) ba.size
  let (acc, i) := mixWords ba endOff s.off (seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9))
  let rem := endOff - i
  let acc :=
    if rem == 0 then acc
    else
      let w := readWord64LE ba i
      mix64Word acc (w &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- **Slow reference** (`@X_ref`): 8-byte little-endian load by folding `List.range 8`
    (`k ↦ ba[off+k] <<< 8k`), reusing the total `byteAt` helper. -/
def readWord64LERef (ba : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| ((byteAt ba (off + k)).toUInt64 <<< (k.toUInt64 * 8))) 0

/-- **Fast optimized** (`@X_opt`): fully unrolled eight-byte shift-or — the `@[csimp]` RHS. -/
def readWord64LEOpt (ba : ByteArray) (off : Nat) : UInt64 :=
  (byteAt ba off).toUInt64
    ||| ((byteAt ba (off + 1)).toUInt64 <<< 8)
    ||| ((byteAt ba (off + 2)).toUInt64 <<< 16)
    ||| ((byteAt ba (off + 3)).toUInt64 <<< 24)
    ||| ((byteAt ba (off + 4)).toUInt64 <<< 32)
    ||| ((byteAt ba (off + 5)).toUInt64 <<< 40)
    ||| ((byteAt ba (off + 6)).toUInt64 <<< 48)
    ||| ((byteAt ba (off + 7)).toUInt64 <<< 56)

/-- The shipped `readWord64LE` kernel and the unrolled `readWord64LEOpt` agree on every input
    (the shipped kernel's in-bounds fast path is the `byteAt` path with the bounds discharged). -/
theorem readWord64LE_eq_opt (ba : ByteArray) (off : Nat) :
    readWord64LE ba off = readWord64LEOpt ba off := by
  unfold readWord64LE readWord64LEOpt
  by_cases h : off + 8 ≤ ba.size
  · simp only [h, ↓reduceDIte, byteAt, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)]
    have h0 : off < ba.size := by omega
    have h1 : off + 1 < ba.size := by omega
    have h2 : off + 2 < ba.size := by omega
    have h3 : off + 3 < ba.size := by omega
    have h4 : off + 4 < ba.size := by omega
    have h5 : off + 5 < ba.size := by omega
    have h6 : off + 6 < ba.size := by omega
    have h7 : off + 7 < ba.size := by omega
    simp [h0, h1, h2, h3, h4, h5, h6]
  · simp only [h, ↓reduceDIte]

/-- `List.range 8` fold ≡ unrolled shift-or by `List.foldl` unfolding. -/
theorem readWord64LERef_eq_opt (ba : ByteArray) (off : Nat) :
    readWord64LERef ba off = readWord64LEOpt ba off := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [readWord64LERef, hr, List.foldl_cons, List.foldl_nil]
  simp [readWord64LEOpt]

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`). -/
@[csimp] theorem readWord64LE_csimp : @readWord64LERef = @readWord64LEOpt := by
  funext ba off
  exact readWord64LERef_eq_opt ba off

/-- Shifting a `List.range` fold: the tail of `range (m + n)` continues at index `m`. -/
private theorem foldl_range_shift {α : Type} (f : α → Nat → α) (a : α) (m n : Nat) :
    (List.range (m + n)).foldl f a
      = (List.range n).foldl (fun acc k => f acc (m + k)) ((List.range m).foldl f a) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]

/-- Unrolling a `List.range` fold four indices per step (`4 * n` = `n` blocks of four). -/
private theorem foldl_range_mul4 {α : Type} (f : α → Nat → α) (a : α) (n : Nat) :
    (List.range (4 * n)).foldl f a
      = (List.range n).foldl
          (fun acc k => f (f (f (f acc (4 * k)) (4 * k + 1)) (4 * k + 2)) (4 * k + 3)) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
    have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
    rw [h4, foldl_range_shift, ih, hr4]
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]

/-- The shipped strided core `mixWords` (`LeanSys/Hash.lean`) is the `List.range` word fold:
    it consumes `⌊(endOff - i) / 8⌋` words at `i + k * 8` and stops at `i + 8 * ⌊(endOff - i) / 8⌋`. -/
private theorem mixWords_eq (ba : ByteArray) (endOff : Nat) (hend : endOff ≤ ba.size) :
    ∀ (d i : Nat) (acc : UInt64), endOff - i = d → i ≤ endOff →
      mixWords ba endOff i acc
        = ((List.range ((endOff - i) / 8)).foldl
            (fun a k => mix64Word a (readWord64LE ba (i + k * 8))) acc,
           i + 8 * ((endOff - i) / 8)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i acc hd hi
    rw [mixWords.eq_1]
    split
    · rename_i h32
      have hrec := ih (endOff - (i + 32)) (by omega) (i + 32)
        (mix64Word
          (mix64Word
            (mix64Word
              (mix64Word acc (readWord64LE ba i)) (readWord64LE ba (i + 8)))
            (readWord64LE ba (i + 16))) (readWord64LE ba (i + 24))) rfl (by omega)
      have h4 : (endOff - i) / 8 = 4 + (endOff - (i + 32)) / 8 := by omega
      have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
      have hblock : (List.range 4).foldl
          (fun a k => mix64Word a (readWord64LE ba (i + k * 8))) acc
          = mix64Word
              (mix64Word
                (mix64Word
                  (mix64Word acc (readWord64LE ba i)) (readWord64LE ba (i + 8)))
                (readWord64LE ba (i + 16))) (readWord64LE ba (i + 24)) := by
        rw [hr4]
        simp only [List.foldl_cons, List.foldl_nil]
        have j0 : i + 0 * 8 = i := by omega
        have j1 : i + 1 * 8 = i + 8 := by omega
        have j2 : i + 2 * 8 = i + 16 := by omega
        have j3 : i + 3 * 8 = i + 24 := by omega
        rw [j0, j1, j2, j3]
      rw [hrec, h4, foldl_range_shift, hblock]
      have hfn : (fun acc k => mix64Word acc (readWord64LE ba (i + (4 + k) * 8)))
          = (fun a k => mix64Word a (readWord64LE ba (i + 32 + k * 8))) := by
        funext a k
        have hk : i + (4 + k) * 8 = i + 32 + k * 8 := by omega
        rw [hk]
      simp only [hfn]
      apply Prod.ext
      · rfl
      · omega
    · split
      · rename_i h8
        have hrec := ih (endOff - (i + 8)) (by omega) (i + 8)
          (mix64Word acc (readWord64LE ba i)) rfl (by omega)
        have h1 : (endOff - i) / 8 = 1 + (endOff - (i + 8)) / 8 := by omega
        have hr1 : List.range 1 = [0] := by decide
        have hblock : (List.range 1).foldl
            (fun a k => mix64Word a (readWord64LE ba (i + k * 8))) acc
            = mix64Word acc (readWord64LE ba i) := by
          rw [hr1]
          simp only [List.foldl_cons, List.foldl_nil]
          have j0 : i + 0 * 8 = i := by omega
          rw [j0]
        rw [hrec, h1, foldl_range_shift, hblock]
        have hfn : (fun acc k => mix64Word acc (readWord64LE ba (i + (1 + k) * 8)))
            = (fun a k => mix64Word a (readWord64LE ba (i + 8 + k * 8))) := by
          funext a k
          have hk : i + (1 + k) * 8 = i + 8 + k * 8 := by omega
          rw [hk]
        simp only [hfn]
        apply Prod.ext
        · rfl
        · omega
      · rename_i h8
        have hz : (endOff - i) / 8 = 0 := by omega
        rw [hz]
        simp only [List.range_zero, List.foldl_nil, Nat.mul_zero, Nat.add_zero]

/-- **Slow reference** (`@X_ref`): the **complete** shipped `xxh64Slice` (`LeanSys/Hash.lean:71`)
    as a single-word (8-byte-per-step) loop — seed init, word loop, masked tail, final mix. -/
def xxh64SliceRef (s : ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 8
  let accW := (List.range n).foldl
    (fun a k => mix64Word a (readWord64LERef s.ba (s.off + k*8))) acc0
  let rem := span % 8
  let acc := if rem == 0 then accW else
    mix64Word accW
      (readWord64LERef s.ba (s.off + n*8) &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- **Fast optimized** (`@X_opt`): `@[csimp]` RHS — same computation but 32 B/step (four unrolled
    `readWord64LEOpt` loads fed to `mix64Word` in word order), same seeded init / tail / final mix. -/
def xxh64SliceOpt (s : ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 32
  let accW := (List.range n).foldl (fun a k =>
      let a := mix64Word a (readWord64LEOpt s.ba (s.off + k*32))
      let a := mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 8))
      let a := mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 16))
      mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 24))) acc0
  let i0 := s.off + n*32
  let m8 := (endOff - i0) / 8
  let acc8 := (List.range m8).foldl
    (fun a k => mix64Word a (readWord64LEOpt s.ba (i0 + k*8))) accW
  let i1 := i0 + m8*8
  let rem := endOff - i1
  let acc := if rem == 0 then acc8 else
    mix64Word acc8
      (readWord64LEOpt s.ba i1 &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- The 8 B/step word fold equals the 32 B/step block fold plus the single-word tail fold, on the
    same `readWord64LE` word sequence `off + k * 8` (loop-unrolling, not a syntactic copy). -/
private theorem xxh64_words_eq (ba : ByteArray) (off span : Nat) (acc0 : UInt64) :
    (List.range (span / 8)).foldl
        (fun a k => mix64Word a (readWord64LERef ba (off + k * 8))) acc0
      = (List.range ((span - (span / 32) * 32) / 8)).foldl
          (fun a k => mix64Word a
            (readWord64LEOpt ba (off + (span / 32) * 32 + k * 8)))
          ((List.range (span / 32)).foldl (fun a k =>
              let a := mix64Word a (readWord64LEOpt ba (off + k * 32))
              let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
              let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
              mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) acc0) := by
  have hn : span / 8 = 4 * (span / 32) + (span - (span / 32) * 32) / 8 := by omega
  have hinner : (List.range (4 * (span / 32))).foldl
      (fun a k => mix64Word a (readWord64LERef ba (off + k * 8))) acc0
      = (List.range (span / 32)).foldl (fun a k =>
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32))
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
          mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) acc0 := by
    rw [foldl_range_mul4]
    dsimp only
    have hfn : (fun acc k => mix64Word
          (mix64Word
            (mix64Word
              (mix64Word acc (readWord64LERef ba (off + (4 * k) * 8)))
              (readWord64LERef ba (off + (4 * k + 1) * 8)))
            (readWord64LERef ba (off + (4 * k + 2) * 8)))
            (readWord64LERef ba (off + (4 * k + 3) * 8)))
        = (fun a k =>
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32))
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
          let a := mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
          mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) := by
      funext a k
      simp only [readWord64LERef_eq_opt]
      have i0 : off + (4 * k) * 8 = off + k * 32 := by omega
      have i1 : off + (4 * k + 1) * 8 = off + k * 32 + 8 := by omega
      have i2 : off + (4 * k + 2) * 8 = off + k * 32 + 16 := by omega
      have i3 : off + (4 * k + 3) * 8 = off + k * 32 + 24 := by omega
      rw [i0, i1, i2, i3]
    simp only [hfn]
  have houter : (fun acc k => mix64Word acc
        (readWord64LERef ba (off + (4 * (span / 32) + k) * 8)))
      = (fun a k => mix64Word a
          (readWord64LEOpt ba (off + (span / 32) * 32 + k * 8))) := by
    funext a k
    simp only [readWord64LERef_eq_opt]
    have hk : off + (4 * (span / 32) + k) * 8 = off + (span / 32) * 32 + k * 8 := by omega
    rw [hk]
  rw [hn, foldl_range_shift, hinner]
  dsimp only
  simp only [houter]

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): both loops fold `mix64Word` over the
    *same* `readWord64LE` word sequence from the same seeded `acc0` and end in the same tail and
    final mix, so the proof is a loop-unrolling induction — **not** a `rfl` syntactic copy. -/
@[csimp] theorem xxh64SliceRef_csimp : @xxh64SliceRef = @xxh64SliceOpt := by
  funext s seed
  simp only [xxh64SliceRef, xxh64SliceOpt]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (s.off + s.len) s.ba.size := ⟨_, rfl⟩
  rw [← hend]
  obtain ⟨span, hspan⟩ : ∃ x, x = endOff - s.off := ⟨_, rfl⟩
  rw [← hspan]
  obtain ⟨acc0, hacc0⟩ : ∃ x, x = seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9) := ⟨_, rfl⟩
  rw [← hacc0]
  obtain ⟨n32, hn32⟩ : ∃ x, x = span / 32 := ⟨_, rfl⟩
  rw [← hn32]
  obtain ⟨i0, hi0⟩ : ∃ x, x = s.off + n32 * 32 := ⟨_, rfl⟩
  rw [← hi0]
  obtain ⟨m8, hm8⟩ : ∃ x, x = (endOff - i0) / 8 := ⟨_, rfl⟩
  rw [← hm8]
  obtain ⟨i1, hi1⟩ : ∃ x, x = i0 + m8 * 8 := ⟨_, rfl⟩
  rw [← hi1]
  have hfold := xxh64_words_eq s.ba s.off span acc0
  have hm8' : (span - (span / 32) * 32) / 8 = m8 := by omega
  have hi0' : i0 = s.off + (span / 32) * 32 := by omega
  have hrem : endOff - i1 = span % 8 := by omega
  have hi1' : i1 = s.off + (span / 8) * 8 := by omega
  simp only [hfold]
  simp only [hm8']
  simp only [hi0']
  simp only [hrem]
  simp only [hi1']
  simp only [← hn32]
  simp only [readWord64LERef_eq_opt]

/-- The `@[csimp]` replacement applied to arguments (plain theorem shape). -/
theorem xxh64SliceRef_eq_opt (s : ByteSlice) (seed : UInt64) :
    xxh64SliceRef s seed = xxh64SliceOpt s seed :=
  congrFun (congrFun xxh64SliceRef_csimp s) seed

/-- **Frozen target obligation (Wave 3):** the single-word reference equals shipped `xxh64Slice`
    (`LeanSys/Hash.lean:71`) on every in-bounds slice. -/
theorem xxh64SliceRef_eq_shipped (s : ByteSlice) (seed : UInt64)
    (h : s.off + s.len ≤ s.ba.size) :
    xxh64SliceRef s seed = xxh64Slice s seed := by
  simp only [xxh64SliceRef, xxh64Slice]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (s.off + s.len) s.ba.size := ⟨_, rfl⟩
  rw [← hend]
  obtain ⟨span, hspan⟩ : ∃ x, x = endOff - s.off := ⟨_, rfl⟩
  rw [← hspan]
  obtain ⟨acc0, hacc0⟩ : ∃ x, x = seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9) := ⟨_, rfl⟩
  rw [← hacc0]
  have hend_le : endOff ≤ s.ba.size := by rw [hend]; exact Nat.min_le_right _ _
  have hend_eq : endOff = s.off + s.len := by rw [hend]; exact Nat.min_eq_left h
  have hoff_le : s.off ≤ endOff := by omega
  have hmw := mixWords_eq s.ba endOff hend_le (endOff - s.off) s.off acc0 rfl hoff_le
  simp only [hmw]
  have hfold : (List.range (span / 8)).foldl
      (fun a k => mix64Word a (readWord64LERef s.ba (s.off + k * 8))) acc0
      = (List.range ((endOff - s.off) / 8)).foldl
          (fun a k => mix64Word a (readWord64LE s.ba (s.off + k * 8))) acc0 := by
    rw [hspan]
    have hfn : (fun a k => mix64Word a (readWord64LERef s.ba (s.off + k * 8)))
        = (fun a k => mix64Word a (readWord64LE s.ba (s.off + k * 8))) := by
      funext a k
      rw [readWord64LERef_eq_opt, ← readWord64LE_eq_opt]
    rw [hfn]
  have hrem : endOff - (s.off + 8 * ((endOff - s.off) / 8)) = span % 8 := by omega
  have hi : s.off + 8 * ((endOff - s.off) / 8) = s.off + (span / 8) * 8 := by omega
  simp only [hfold]
  simp only [hrem]
  simp only [hi]
  simp only [readWord64LERef_eq_opt, ← readWord64LE_eq_opt]

/-- `USize` addition of a small literal does not wrap below `USize.size`. -/
theorem usize_toNat_add (i : USize) (c : Nat) (h : i.toNat + c < USize.size) :
    (i + (OfNat.ofNat c : USize)).toNat = i.toNat + c := by
  have hc : c < USize.size := by omega
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt hc]
  exact Nat.mod_eq_of_lt h

/-- Shipped `readWord64LE` fast path over a `USize` offset: eight proof-indexed `ByteArray.uget`
    loads (`lean_byte_array_uget`), no per-byte bounds test and no `Nat` arithmetic. -/
@[inline]
def readWord64U (ba : ByteArray) (i : USize) (h : i.toNat + 8 ≤ ba.size)
    (hs : i.toNat + 8 < USize.size) : UInt64 :=
  (ba.uget i (by omega)).toUInt64 |||
  ((ba.uget (i + 1) (by rw [usize_toNat_add i 1 (by omega)]; omega)).toUInt64 <<< 8) |||
  ((ba.uget (i + 2) (by rw [usize_toNat_add i 2 (by omega)]; omega)).toUInt64 <<< 16) |||
  ((ba.uget (i + 3) (by rw [usize_toNat_add i 3 (by omega)]; omega)).toUInt64 <<< 24) |||
  ((ba.uget (i + 4) (by rw [usize_toNat_add i 4 (by omega)]; omega)).toUInt64 <<< 32) |||
  ((ba.uget (i + 5) (by rw [usize_toNat_add i 5 (by omega)]; omega)).toUInt64 <<< 40) |||
  ((ba.uget (i + 6) (by rw [usize_toNat_add i 6 (by omega)]; omega)).toUInt64 <<< 48) |||
  ((ba.uget (i + 7) (by rw [usize_toNat_add i 7 (by omega)]; omega)).toUInt64 <<< 56)

theorem uget_eq_getElem (ba : ByteArray) (i : USize) (h : i.toNat < ba.size) :
    ba.uget i h = ba[i.toNat] := by
  cases ba; rfl

/-- The `USize` load is the shipped `readWord64LE` at `i.toNat`. -/
theorem readWord64U_eq (ba : ByteArray) (i : USize) (h : i.toNat + 8 ≤ ba.size)
    (hs : i.toNat + 8 < USize.size) : readWord64U ba i h hs = readWord64LE ba i.toNat := by
  unfold readWord64U readWord64LE
  simp only [h, ↓reduceDIte, uget_eq_getElem]
  have e1 := usize_toNat_add i 1 (by omega)
  have e2 := usize_toNat_add i 2 (by omega)
  have e3 := usize_toNat_add i 3 (by omega)
  have e4 := usize_toNat_add i 4 (by omega)
  have e5 := usize_toNat_add i 5 (by omega)
  have e6 := usize_toNat_add i 6 (by omega)
  have e7 := usize_toNat_add i 7 (by omega)
  simp only [e1, e2, e3, e4, e5, e6, e7]

theorem usize_toNat_32 : (32 : USize).toNat = 32 :=
  USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem nat_toUSize_toNat (n : Nat) (h : n < USize.size) : n.toUSize.toNat = n :=
  USize.toNat_ofNat_of_lt' h

theorem usize_sub_ge_32 {e i : USize} (hi : i.toNat ≤ e.toNat) (h : 32 ≤ e - i) :
    i.toNat + 32 ≤ e.toNat := by
  rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hi),
    usize_toNat_32] at h
  omega

/-- 32-byte block loop of shipped `mixWords` on `USize` offsets: one `32 ≤ e - i` test per block,
    four `readWord64U` loads, `mix64Word` in word order; returns `(acc, i)` at the first short block. -/
def mixBlocksU (ba : ByteArray) (e : USize) (he : e.toNat ≤ ba.size) (i : USize)
    (hi : i.toNat ≤ e.toNat) (acc : UInt64) : UInt64 × USize :=
  if h : 32 ≤ e - i then
    have h32 : i.toNat + 32 ≤ e.toNat := usize_sub_ge_32 hi h
    have hlt := e.toNat_lt_size
    have e8 : (i + 8).toNat = i.toNat + 8 := usize_toNat_add i 8 (by omega)
    have e16 : (i + 16).toNat = i.toNat + 16 := usize_toNat_add i 16 (by omega)
    have e24 : (i + 24).toNat = i.toNat + 24 := usize_toNat_add i 24 (by omega)
    have e32 : (i + 32).toNat = i.toNat + 32 := usize_toNat_add i 32 (by omega)
    let a1 := mix64Word acc (readWord64U ba i (by omega) (by omega))
    let a2 := mix64Word a1 (readWord64U ba (i + 8) (by rw [e8]; omega) (by rw [e8]; omega))
    let a3 := mix64Word a2 (readWord64U ba (i + 16) (by rw [e16]; omega) (by rw [e16]; omega))
    let a4 := mix64Word a3 (readWord64U ba (i + 24) (by rw [e24]; omega) (by rw [e24]; omega))
    mixBlocksU ba e he (i + 32) (by rw [e32]; omega) a4
  else (acc, i)
termination_by e.toNat - i.toNat
decreasing_by
  have := e.toNat_lt_size
  have := usize_sub_ge_32 hi h
  have e32 : (i + 32).toNat = i.toNat + 32 := usize_toNat_add i 32 (by omega)
  rw [e32]
  omega

/-- Shipped `mixWords` with its 32-byte block phase run by `mixBlocksU` (when `endOff` fits in a
    `USize`); the remaining single words go through the shipped `mixWords` itself. -/
@[inline]
def mixWordsFast (ba : ByteArray) (endOff i : Nat) (acc : UInt64) : UInt64 × Nat :=
  if h : endOff ≤ ba.size ∧ endOff < USize.size ∧ i ≤ endOff then
    let r := mixBlocksU ba endOff.toUSize
      (by rw [nat_toUSize_toNat _ h.2.1]; exact h.1) i.toUSize
      (by rw [nat_toUSize_toNat _ h.2.1, nat_toUSize_toNat _ (by omega)]; exact h.2.2) acc
    mixWords ba endOff r.2.toNat r.1
  else mixWords ba endOff i acc

/-- `mixBlocksU` followed by `mixWords` is `mixWords`: each block step is the shipped `h32` branch. -/
theorem mixBlocksU_eq (ba : ByteArray) (e : USize) (he : e.toNat ≤ ba.size) :
    ∀ (d : Nat) (i : USize) (hi : i.toNat ≤ e.toNat) (acc : UInt64), e.toNat - i.toNat = d →
      mixWords ba e.toNat (mixBlocksU ba e he i hi acc).2.toNat (mixBlocksU ba e he i hi acc).1
        = mixWords ba e.toNat i.toNat acc := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hi acc hd
    rw [mixBlocksU.eq_1]
    split
    · rename_i h
      have h32 := usize_sub_ge_32 hi h
      have hlt := e.toNat_lt_size
      have e8 : (i + 8).toNat = i.toNat + 8 := usize_toNat_add i 8 (by omega)
      have e16 : (i + 16).toNat = i.toNat + 16 := usize_toNat_add i 16 (by omega)
      have e24 : (i + 24).toNat = i.toNat + 24 := usize_toNat_add i 24 (by omega)
      have e32 : (i + 32).toNat = i.toNat + 32 := usize_toNat_add i 32 (by omega)
      rw [ih (e.toNat - (i + 32).toNat) (by omega) (i + 32) (by rw [e32]; omega) _ rfl]
      conv => rhs; rw [mixWords.eq_1]
      have hc : i.toNat + 32 ≤ e.toNat ∧ e.toNat ≤ ba.size := ⟨h32, he⟩
      simp only [hc, and_self, ↓reduceDIte, readWord64U_eq, e8, e16, e24, e32]
    · rfl

theorem mixWordsFast_eq (ba : ByteArray) (endOff i : Nat) (acc : UInt64) :
    mixWordsFast ba endOff i acc = mixWords ba endOff i acc := by
  unfold mixWordsFast
  split
  · rename_i h
    have hE : endOff.toUSize.toNat = endOff := nat_toUSize_toNat _ h.2.1
    have hI : i.toUSize.toNat = i := nat_toUSize_toNat _ (by omega)
    have key := mixBlocksU_eq ba endOff.toUSize (by rw [hE]; exact h.1) _ i.toUSize
      (by rw [hE, hI]; exact h.2.2) acc rfl
    simp only [hE, hI] at key
    exact key
  · rfl

/-- **Fast kernel** (`@[csimp]` RHS for shipped `xxh64Slice`): identical to `xxh64Slice`
    (`LeanSys/Hash.lean:71`) except that `mixWords` is replaced by `mixWordsFast`. -/
def xxh64SliceFast (s : ByteSlice) (seed : UInt64) : UInt64 :=
  let ba := s.ba
  let endOff := Nat.min (s.off + s.len) ba.size
  let (acc, i) := mixWordsFast ba endOff s.off (seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9))
  let rem := endOff - i
  let acc :=
    if rem == 0 then acc
    else
      let w := readWord64LE ba i
      mix64Word acc (w &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

@[csimp] theorem xxh64SliceShipped_csimp : @xxh64Slice = @xxh64SliceFast := by
  funext s seed
  simp only [xxh64Slice, xxh64SliceFast, mixWordsFast_eq]

/-- **`@[csimp]` constant replacement against the verbatim shipped kernel**
    (`@LeanSys.Hash.xxh64Slice = @xxh64SliceFast`), for every slice and seed. -/
@[csimp] theorem xxh64Slice_csimp : @xxh64Slice = @xxh64SliceFast := by
  funext s seed
  simp only [xxh64Slice, xxh64SliceFast, mixWordsFast_eq]

/-- The shipped-kernel `@[csimp]` replacement applied to arguments. -/
theorem xxh64Slice_eq_fast (s : ByteSlice) (seed : UInt64) :
    xxh64Slice s seed = xxh64SliceFast s seed :=
  congrFun (congrFun xxh64Slice_csimp s) seed

end Wave3Dogfood.Xxh64

namespace Wave3Dogfood.Xxh64

/-- Deterministic pseudo-random payload (SplitMix64 bytes). -/
def payload (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := 0x2545F4914F6CDD1D
  for _ in [0:n] do
    x := x + 0x9E3779B97F4A7C15
    out := out.push (mix64Word x 0).toUInt8
  return out

/-- Hash `rounds` passes of slices with lengths `0..4095` at shifting offsets (all tail shapes,
    `off > 0`, sub-word and multi-block spans). Returns `(digest, slices hashed, zero hashes)`. -/
def sweep (ba : ByteArray) (rounds : Nat) : UInt64 × Nat × Nat := Id.run do
  let mut acc : UInt64 := 0
  let mut cnt : Nat := 0
  let mut zeros : Nat := 0
  for r in [0:rounds] do
    for len in [0:4096] do
      let off := (len * 7 + r * 13) % 4096
      let h := xxh64Slice ⟨ba, off, len⟩ (0x9E3779B97F4A7C15 + r.toUInt64)
      if h == 0 then zeros := zeros + 1
      acc := mix64Word acc h
      cnt := cnt + 1
  return (acc, cnt, zeros)

end Wave3Dogfood.Xxh64

/-- Bench harness: prints `<work_units> <error_count> <digest>`. -/
def main : IO Unit := do
  let ba := Wave3Dogfood.Xxh64.payload 8192
  let (d, n, z) := Wave3Dogfood.Xxh64.sweep ba 3
  IO.println s!"{n} {z} {d}"
