import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv
import LeanNative.Semantics.Wave1Specs

/-!
# Wave 2 SIMD and GPU Contracts (`LeanNative.Semantics.Wave2Specs`)

Plain-Lean contracts that a Wave 2 lowering must meet before it is accepted:

1. **S1** portable `Vec128` / `Vec256` lane operations (`<2 x i64>`, `<4 x i64>`,
   `<4 x i32>`, `<8 x i32>`, `<16 x i8>`, `<32 x i8>`), each lane checked against the
   scalar `evalPrimOp` reference;
2. **S2** data-parallel 1D `map` / stencil kernels over the existing `Heap`, with an
   `OmniEval`-computed lane body, and barrier epochs for workgroup scratch memory.

This module imports no `LeanNative.CUDA` / `LeanNative.Metal` module: the contracts are
target-independent and the opt-in GPU targets are checked against them later.
Every contract is a `Prop` over a candidate. Positive traces and mutants are separate
theorems.
-/

namespace LeanNative.Semantics.Wave2Specs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs

/-! ## S1. Portable SIMD lanes against the scalar reference. -/

/-- `lanes` lanes of `elem`; each lane is held clamped in a 64-bit word, as `Val.word` is. -/
structure VecShape where
  elem  : ScalarTy
  lanes : Nat
  deriving Repr, DecidableEq

def v2i64 : VecShape := ⟨.i64, 2⟩
def v4i64 : VecShape := ⟨.i64, 4⟩
def v4i32 : VecShape := ⟨.i32, 4⟩
def v8i32 : VecShape := ⟨.i32, 8⟩
def v16i8 : VecShape := ⟨.i8, 16⟩
def v32i8 : VecShape := ⟨.i8, 32⟩

def VecShape.width (s : VecShape) : Nat := s.elem.bits * s.lanes

/-- The shapes Wave 2 lowers. Other shapes stay scalar. -/
def portableShapes : List VecShape := [v2i64, v4i64, v4i32, v8i32, v16i8, v32i8]

theorem portableShapes_width : ∀ s ∈ portableShapes, s.width = 128 ∨ s.width = 256 := by
  decide

/-- A value of shape `s`: exactly `s.lanes` lanes, each already clamped to `s.elem`. -/
def VecWF (s : VecShape) (xs : List (BitVec 64)) : Prop :=
  xs.length = s.lanes ∧ ∀ x ∈ xs, s.elem.clamp x = x

instance (s : VecShape) (xs : List (BitVec 64)) : Decidable (VecWF s xs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Closes `VecWF` on a concrete shape and lane list (`decide` stalls on `BitVec` masks). -/
macro "vec_wf" : tactic =>
  `(tactic| (refine ⟨rfl, ?_⟩; simp [ScalarTy.clamp, ScalarTy.mask64, v2i64, v4i64, v4i32,
    v8i32, v16i8, v32i8]))

/-- LLVM `bitcast` of a vector to one integer: lane `0` in the low `elem.bits` bits. -/
def packVec (s : VecShape) : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ s.elem.bits * packVec s xs

def unpackLanes (w : Nat) : Nat → Nat → List (BitVec 64)
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 64 (n % 2 ^ w) :: unpackLanes w k (n / 2 ^ w)

def unpackVec (s : VecShape) (n : Nat) : List (BitVec 64) :=
  unpackLanes s.elem.bits s.lanes n

theorem toNat_lt_of_clamp {t : ScalarTy} {x : BitVec 64} (h : t.clamp x = x) :
    x.toNat < 2 ^ t.bits := by
  have hx : x.toNat = (x &&& t.mask64).toNat := by
    rw [show x &&& t.mask64 = t.clamp x from rfl, h]
  rw [hx, BitVec.toNat_and]
  have hm : (t.mask64).toNat = 2 ^ t.bits - 1 := by cases t <;> rfl
  have hpos : 0 < 2 ^ t.bits := Nat.two_pow_pos _
  have hle := Nat.and_le_right (n := x.toNat) (m := t.mask64.toNat)
  omega

/-- Unpacking a packed admitted vector gives back its lanes. -/
theorem unpackVec_packVec {s : VecShape} {xs : List (BitVec 64)} (hWF : VecWF s xs) :
    unpackVec s (packVec s xs) = xs := by
  obtain ⟨hLen, hCl⟩ := hWF
  unfold unpackVec
  rw [← hLen]
  clear hLen
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := toNat_lt_of_clamp (hCl x (by simp))
    have hpos : 0 < 2 ^ s.elem.bits := Nat.two_pow_pos _
    simp only [List.length_cons, unpackLanes, packVec]
    have hMod : (x.toNat + 2 ^ s.elem.bits * packVec s xs) % 2 ^ s.elem.bits = x.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hDiv : (x.toNat + 2 ^ s.elem.bits * packVec s xs) / 2 ^ s.elem.bits = packVec s xs := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hMod, hDiv, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      ih (fun y hy => hCl y (List.mem_cons_of_mem _ hy))]

/-- Lanewise ALU operations (`add`, `sub`, `mul`, `and`, `or`, `xor`). -/
inductive LaneOp where
  | add | sub | mul | band | bor | bxor
  deriving Repr, DecidableEq

def LaneOp.prim : LaneOp → ScalarTy → PrimOp
  | .add, t => .add t
  | .sub, t => .sub t
  | .mul, t => .mul t
  | .band, t => .band t
  | .bor, t => .bor t
  | .bxor, t => .bxor t

/-- Lanewise shifts. The scalar reference masks the amount with `bits - 1`. -/
inductive ShiftOp where
  | shl | lshr | ashr
  deriving Repr, DecidableEq

def ShiftOp.prim : ShiftOp → ScalarTy → PrimOp
  | .shl, t => .shl t
  | .lshr, t => .lshr t
  | .ashr, t => .ashr t

/-- One lane of the scalar reference: `evalPrimOp` on two words of type `t`. -/
def laneRef (op : PrimOp) (t : ScalarTy) (a b : BitVec 64) : Option (BitVec 64) :=
  match evalPrimOp op [.word t a, .word t b] {} with
  | some (.word _ r) => some r
  | _ => none

/-- Lane `i` of `xs` and `ys` combined by the scalar reference. -/
def laneAt (op : PrimOp) (t : ScalarTy) (xs ys : List (BitVec 64)) (i : Nat) :
    Option (BitVec 64) := do
  laneRef op t (← xs[i]?) (← ys[i]?)

/-- `zs` has `s.lanes` lanes and lane `i` is the scalar reference on lane `i` of `xs`, `ys`. -/
def LanewiseAgrees (op : PrimOp) (s : VecShape) (xs ys zs : List (BitVec 64)) : Prop :=
  zs.length = s.lanes ∧ ∀ i, i < s.lanes → zs[i]? = laneAt op s.elem xs ys i

/-- On two admitted vectors of a portable shape, `cand` returns a vector, and every
lane is the scalar result. No lane sees another lane (no carry between lanes). -/
def simdLanewiseContract
    (cand : LaneOp → VecShape → List (BitVec 64) → List (BitVec 64) → Option (List (BitVec 64))) :
    Prop :=
  ∀ op s xs ys, s ∈ portableShapes → VecWF s xs → VecWF s ys →
    ∃ zs, cand op s xs ys = some zs ∧ LanewiseAgrees (op.prim s.elem) s xs ys zs

/-- Same shape for shifts. Because the reference masks the amount with `bits - 1`, a
lowering to LLVM `shl` / `lshr` / `ashr <N x iW>` must mask each lane first: an
unmasked lane amount `≥ W` is `poison` in LLVM, and `cand` must return a vector. -/
def simdShiftContract
    (cand : ShiftOp → VecShape → List (BitVec 64) → List (BitVec 64) → Option (List (BitVec 64))) :
    Prop :=
  ∀ op s xs ys, s ∈ portableShapes → VecWF s xs → VecWF s ys →
    ∃ zs, cand op s xs ys = some zs ∧ LanewiseAgrees (op.prim s.elem) s xs ys zs

/-- `extractelement` / `insertelement`: an index `i < lanes` reads or replaces lane `i`;
an index `lanes ≤ i` is rejected (LLVM yields `poison`), never wrapped. -/
def simdExtractInsertContract
    (ext : VecShape → List (BitVec 64) → Nat → Option (BitVec 64))
    (ins : VecShape → List (BitVec 64) → Nat → BitVec 64 → Option (List (BitVec 64))) : Prop :=
  ∀ s xs i v, s ∈ portableShapes → VecWF s xs → s.elem.clamp v = v →
    (i < s.lanes → ext s xs i = xs[i]? ∧ ins s xs i v = some (xs.set i v)) ∧
    (s.lanes ≤ i → ext s xs i = none ∧ ins s xs i v = none)

/-- `shufflevector xs ys mask`: mask entry `j < 2 * lanes` selects lane `j` of `xs ++ ys`.
A mask with any entry `≥ 2 * lanes` is rejected. -/
def simdShuffleContract
    (cand : VecShape → List (BitVec 64) → List (BitVec 64) → List Nat → Option (List (BitVec 64))) :
    Prop :=
  ∀ s xs ys mask, s ∈ portableShapes → VecWF s xs → VecWF s ys →
    ((∀ j ∈ mask, j < 2 * s.lanes) →
      ∃ zs, cand s xs ys mask = some zs ∧ zs.length = mask.length ∧
        ∀ (k j : Nat), mask[k]? = some j → zs[k]? = (xs ++ ys)[j]?) ∧
    ((∃ j ∈ mask, 2 * s.lanes ≤ j) → cand s xs ys mask = none)

/-- Horizontal reductions LLVM provides as `llvm.vector.reduce.{add,mul,and,or,xor}`. -/
inductive ReduceOp where
  | add | mul | band | bor | bxor
  deriving Repr, DecidableEq

def ReduceOp.toLaneOp : ReduceOp → LaneOp
  | .add => .add
  | .mul => .mul
  | .band => .band
  | .bor => .bor
  | .bxor => .bxor

/-- Left fold of the scalar reference from lane `0`. -/
def reduceRef? (op : PrimOp) (t : ScalarTy) : List (BitVec 64) → Option (BitVec 64)
  | [] => none
  | x :: xs => xs.foldlM (laneRef op t) x

/-- The reduction is the scalar left fold. All five operations are associative and
commutative on clamped words, so a tree-shaped lowering also qualifies; proving that
for a given lowering is the implementation's obligation. -/
def simdReduceContract
    (cand : ReduceOp → VecShape → List (BitVec 64) → Option (BitVec 64)) : Prop :=
  ∀ op s xs, s ∈ portableShapes → VecWF s xs →
    cand op s xs = reduceRef? (op.toLaneOp.prim s.elem) s.elem xs

/-! ### S1 reference candidates and positive traces -/

theorem scalarTy_beq_self (t : ScalarTy) : (t == t) = true := by
  cases t <;> rfl

/-- The lane function `evalPrimOp` computes for each `LaneOp`. -/
def laneFn : LaneOp → ScalarTy → BitVec 64 → BitVec 64 → BitVec 64
  | .add, t, a, b => t.clamp (a + b)
  | .sub, t, a, b => t.clamp (a - b)
  | .mul, t, a, b => t.clamp (a * b)
  | .band, t, a, b => t.clamp (a &&& b)
  | .bor, t, a, b => t.clamp (a ||| b)
  | .bxor, t, a, b => t.clamp (a ^^^ b)

theorem laneRef_laneFn (op : LaneOp) (t : ScalarTy) (a b : BitVec 64) :
    laneRef (op.prim t) t a b = some (laneFn op t a b) := by
  cases op <;> simp [laneRef, LaneOp.prim, laneFn, evalPrimOp, scalarTy_beq_self]

def shiftFn : ShiftOp → ScalarTy → BitVec 64 → BitVec 64 → BitVec 64
  | .shl, t, a, b => t.clamp ((t.clamp a) <<< (b &&& t.shiftMask64))
  | .lshr, t, a, b => t.clamp ((t.clamp a) >>> (b &&& t.shiftMask64))
  | .ashr, t, a, b => t.clamp ((t.signExtendTo64 a).sshiftRight' (b &&& t.shiftMask64))

theorem laneRef_shiftFn (op : ShiftOp) (t : ScalarTy) (a b : BitVec 64) :
    laneRef (op.prim t) t a b = some (shiftFn op t a b) := by
  cases op <;> simp [laneRef, ShiftOp.prim, shiftFn, evalPrimOp, scalarTy_beq_self]

/-- A total lane function meets `LanewiseAgrees` lane by lane via `zipWith`. -/
theorem zipWith_agrees {op : PrimOp} {s : VecShape} {xs ys : List (BitVec 64)}
    (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hg : ∀ a b, laneRef op s.elem a b = some (g a b))
    (hx : VecWF s xs) (hy : VecWF s ys) :
    LanewiseAgrees op s xs ys (List.zipWith g xs ys) := by
  refine ⟨by simp [hx.1, hy.1], fun i hi => ?_⟩
  have hxi : i < xs.length := by rw [hx.1]; exact hi
  have hyi : i < ys.length := by rw [hy.1]; exact hi
  simp [laneAt, List.getElem?_zipWith, List.getElem?_eq_getElem hxi,
    List.getElem?_eq_getElem hyi, hg]

def simdLanewiseRef (op : LaneOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  some (List.zipWith (laneFn op s.elem) xs ys)

theorem simdLanewiseRef_contract : simdLanewiseContract simdLanewiseRef := by
  intro op s xs ys _ hx hy
  exact ⟨_, rfl, zipWith_agrees _ (laneRef_laneFn op s.elem) hx hy⟩

def simdShiftRef (op : ShiftOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  some (List.zipWith (shiftFn op s.elem) xs ys)

theorem simdShiftRef_contract : simdShiftContract simdShiftRef := by
  intro op s xs ys _ hx hy
  exact ⟨_, rfl, zipWith_agrees _ (laneRef_shiftFn op s.elem) hx hy⟩

def extractRef (s : VecShape) (xs : List (BitVec 64)) (i : Nat) : Option (BitVec 64) :=
  if i < s.lanes then xs[i]? else none

def insertRef (s : VecShape) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) :
    Option (List (BitVec 64)) :=
  if i < s.lanes then some (xs.set i v) else none

theorem extractInsertRef_contract : simdExtractInsertContract extractRef insertRef := by
  intro s xs i v _ _ _
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · simp [extractRef, insertRef, hi]
  · have : ¬ i < s.lanes := by omega
    simp [extractRef, insertRef, this]

def shuffleRef (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    Option (List (BitVec 64)) :=
  if mask.all (· < 2 * s.lanes) then some (mask.map fun j => (xs ++ ys).getD j 0) else none

theorem shuffleRef_contract : simdShuffleContract shuffleRef := by
  intro s xs ys mask _ hx hy
  have hLen : (xs ++ ys).length = 2 * s.lanes := by simp [hx.1, hy.1]; omega
  refine ⟨fun hAll => ?_, fun ⟨j, hj, hge⟩ => ?_⟩
  · have hAllB : mask.all (· < 2 * s.lanes) = true := by simpa using hAll
    refine ⟨mask.map fun j => (xs ++ ys).getD j 0, by simp [shuffleRef, hAllB], by simp,
      fun k j hk => ?_⟩
    have hjlt : j < 2 * s.lanes := hAll j (List.mem_of_getElem? hk)
    have hjl : j < (xs ++ ys).length := by omega
    simp [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  · have : mask.all (· < 2 * s.lanes) = false := by
      rw [List.all_eq_false]
      exact ⟨j, hj, by simp; omega⟩
    simp [shuffleRef, this]

def reduceRef (op : ReduceOp) (s : VecShape) (xs : List (BitVec 64)) : Option (BitVec 64) :=
  reduceRef? (op.toLaneOp.prim s.elem) s.elem xs

theorem reduceRef_contract : simdReduceContract reduceRef := by
  intro _ _ _ _ _
  rfl

/-- `<4 x i32>` add wraps lane `0` without touching lane `1`. -/
theorem simdAdd_v4i32_posWitness :
    VecWF v4i32 [0xFFFFFFFF#64, 1#64, 2#64, 3#64] ∧ VecWF v4i32 [1#64, 1#64, 1#64, 1#64] ∧
    simdLanewiseRef .add v4i32 [0xFFFFFFFF#64, 1#64, 2#64, 3#64] [1#64, 1#64, 1#64, 1#64] =
      some [0#64, 2#64, 3#64, 4#64] :=
  ⟨by vec_wf, by vec_wf, by decide⟩

/-- `<16 x i8>` shift left by `9` shifts by `9 &&& 7 = 1` in every lane. -/
theorem simdShl_v16i8_maskedPosWitness :
    simdShiftRef .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) =
      some (List.replicate 16 0x82#64) := by
  decide

theorem simdExtractInsert_posWitness :
    extractRef v2i64 [5#64, 6#64] 1 = some 6#64 ∧
    insertRef v2i64 [5#64, 6#64] 0 7#64 = some [7#64, 6#64] := by
  decide

/-- Interleave the low lanes of two `<4 x i32>` vectors (mask `[0, 4, 1, 5]`). -/
theorem simdShuffle_posWitness :
    shuffleRef v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 4, 1, 5] =
      some [1#64, 5#64, 2#64, 6#64] := by
  decide

/-- `<16 x i8>` sum of sixteen `0x80` lanes wraps to `0`; `<4 x i32>` sum is `10`. -/
theorem simdReduce_posWitness :
    reduceRef .add v16i8 (List.replicate 16 0x80#64) = some 0#64 ∧
    reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 10#64 := by
  decide

theorem packVec_v2i64_posWitness :
    packVec v2i64 [1#64, 2#64] = 1 + 2 * 2 ^ 64 ∧
    unpackVec v2i64 (1 + 2 * 2 ^ 64) = [1#64, 2#64] := by
  decide

/-- Splat as `shufflevector (insertelement xs v 0) ys zeroinitializer`: any candidates
meeting the insert and shuffle contracts broadcast `v` to every lane. -/
theorem simdSplat_of_contracts
    {ext : VecShape → List (BitVec 64) → Nat → Option (BitVec 64)}
    {ins : VecShape → List (BitVec 64) → Nat → BitVec 64 → Option (List (BitVec 64))}
    {shuf : VecShape → List (BitVec 64) → List (BitVec 64) → List Nat → Option (List (BitVec 64))}
    (hEI : simdExtractInsertContract ext ins) (hSh : simdShuffleContract shuf)
    {s : VecShape} {xs : List (BitVec 64)} {v : BitVec 64}
    (hs : s ∈ portableShapes) (hx : VecWF s xs) (hv : s.elem.clamp v = v) (hPos : 0 < s.lanes) :
    ∃ xs', ins s xs 0 v = some xs' ∧
      shuf s xs' xs (List.replicate s.lanes 0) = some (List.replicate s.lanes v) := by
  have hIns := ((hEI s xs 0 v hs hx hv).1 hPos).2
  have hx' : VecWF s (xs.set 0 v) := by
    refine ⟨by simp [hx.1], fun y hy => ?_⟩
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hx.2 y h
    · rw [h]; exact hv
  obtain ⟨zs, hz, hzLen, hzLane⟩ :=
    (hSh s (xs.set 0 v) xs (List.replicate s.lanes 0) hs hx' hx).1
      (fun j hj => by rw [List.eq_of_mem_replicate hj]; omega)
  refine ⟨_, hIns, ?_⟩
  rw [hz]
  congr 1
  apply List.ext_getElem?
  intro k
  by_cases hk : k < s.lanes
  · have hm : (List.replicate s.lanes 0)[k]? = some 0 := by simp [hk]
    have hx0 : 0 < xs.length := by rw [hx.1]; exact hPos
    rw [hzLane k 0 hm, List.getElem?_append_left (by simpa using hx0)]
    simp [hk, hx0]
  · have hz' : zs.length ≤ k := by simp at hzLen; omega
    simp [List.getElem?_eq_none hz', hk]

/-! ### S1 mutants -/

/-- Adds the packed vectors as one wide integer, so lane `0` carries into lane `1`. -/
def crossLaneCarryAddMutant (op : LaneOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  if op = .add then some (unpackVec s (packVec s xs + packVec s ys))
  else simdLanewiseRef op s xs ys

theorem crossLaneCarryAddMutant_not_contract :
    ¬ simdLanewiseContract crossLaneCarryAddMutant := by
  intro hC
  obtain ⟨zs, hz, _, hLane⟩ :=
    hC .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] (by decide) (by vec_wf) (by vec_wf)
  have hMut : crossLaneCarryAddMutant .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] =
      some [0#64, 1#64] := by decide
  rw [hMut] at hz
  cases hz
  have h1 := hLane 1 (by decide)
  revert h1
  decide

/-- Lowers `shl` to an unmasked LLVM `shl <N x iW>`: a lane amount `≥ W` makes the lane
`poison`, so no defined vector is returned. -/
def unmaskedSimdShiftMutant (op : ShiftOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  if op = .shl then
    if ys.all (fun b => b.toNat < s.elem.bits) then
      some (List.zipWith (fun a b => s.elem.clamp (a <<< b)) xs ys)
    else none
  else simdShiftRef op s xs ys

theorem unmaskedSimdShiftMutant_not_contract :
    ¬ simdShiftContract unmaskedSimdShiftMutant := by
  intro hC
  obtain ⟨zs, hz, _⟩ :=
    hC .shl v4i32 [1#64, 1#64, 1#64, 1#64] [32#64, 0#64, 0#64, 0#64]
      (by decide) (by vec_wf) (by vec_wf)
  have hMut : unmaskedSimdShiftMutant .shl v4i32 [1#64, 1#64, 1#64, 1#64]
      [32#64, 0#64, 0#64, 0#64] = none := by decide
  rw [hMut] at hz
  cases hz

/-- Wraps an out-of-range extract index modulo the lane count instead of rejecting it. -/
def oobLaneExtractMutant (s : VecShape) (xs : List (BitVec 64)) (i : Nat) : Option (BitVec 64) :=
  xs[i % s.lanes]?

theorem oobLaneExtractMutant_not_contract :
    ¬ simdExtractInsertContract oobLaneExtractMutant insertRef := by
  intro hC
  have h := ((hC v2i64 [5#64, 6#64] 2 0#64 (by decide) (by vec_wf)
    (by simp [ScalarTy.clamp, ScalarTy.mask64, v2i64])).2 (by decide)).1
  revert h
  decide

/-- Wraps every mask entry modulo `2 * lanes` instead of rejecting out-of-range entries. -/
def oobShuffleMaskMutant (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    Option (List (BitVec 64)) :=
  some (mask.map fun j => (xs ++ ys).getD (j % (2 * s.lanes)) 0)

theorem oobShuffleMaskMutant_not_contract :
    ¬ simdShuffleContract oobShuffleMaskMutant := by
  intro hC
  have h := (hC v2i64 [5#64, 6#64] [7#64, 8#64] [4] (by decide) (by vec_wf) (by vec_wf)).2
    ⟨4, by simp, by decide⟩
  revert h
  decide

/-- Stops one lane early (`lanes - 1` loop bound). -/
def droppedLaneReduceMutant (op : ReduceOp) (s : VecShape) (xs : List (BitVec 64)) :
    Option (BitVec 64) :=
  reduceRef? (op.toLaneOp.prim s.elem) s.elem xs.dropLast

theorem droppedLaneReduceMutant_not_contract :
    ¬ simdReduceContract droppedLaneReduceMutant := by
  intro hC
  have h := hC .add v4i32 [1#64, 2#64, 3#64, 4#64] (by decide) (by vec_wf)
  revert h
  decide

/-! ## S2. Data-parallel `map` / stencil kernels and barrier epochs. -/

/-- A 1D launch: lanes `tid < grid` run; the first `n` lanes produce output. -/
structure MapLaunch where
  inAddr  : Addr
  outAddr : Addr
  n       : Nat
  grid    : Nat
  deriving Repr, DecidableEq

def isScalarVal : Val → Bool
  | .ptr _ => false
  | _ => true

/-- Admitted launch: distinct live input and output cells, the output exclusive
(`rc = 1`) and holding only scalars, both payloads covering `n`, and at least `n` lanes.
An output fresh from `heapAlloc` has `rc = 1` and is admitted. -/
def MapPre (h : Heap) (L : MapLaunch) : Prop :=
  L.inAddr ≠ L.outAddr ∧ L.n ≤ L.grid ∧
  (∃ inO, h.lookup? L.inAddr = some inO ∧ L.n ≤ inO.objs.length) ∧
  (∃ outO, h.lookup? L.outAddr = some outO ∧ outO.rc = 1 ∧ L.n ≤ outO.objs.length ∧
    outO.objs.all isScalarVal = true)

/-- What lane `i` reads: `map` reads `in[i]`; `left` reads `in[i - 1]` and `in[i]`
(lane `0` reads `in[0]` twice, as `Nat` subtraction does). -/
inductive Stencil where
  | map | left
  deriving Repr, DecidableEq

def Stencil.args : Stencil → List Val → Nat → Option (List Val)
  | .map, ins, i => do pure [← ins[i]?]
  | .left, ins, i => do pure [← ins[i - 1]?, ← ins[i]?]

/-- The `LNIR0` lane body `body` (parameters `params`) computes `f` on every argument list
in `argSets`: it binds, terminates with `f args`, leaves the heap unchanged, has no other
outcome, and returns a scalar. -/
def LaneBodyComputes (prog : ProgEnv) (params : List Param) (body : Code)
    (f : List Val → Option Val) (h : Heap) (argSets : List (List Val)) : Prop :=
  ∀ args ∈ argSets, ∃ r env, f args = some r ∧ isScalarVal r = true ∧
    bindParamList params args [] = some env ∧
    OmniEval prog env [] h body (fun r' h' => r' = r ∧ h' = h)

/-- Argument lists that lanes `0 .. n - 1` read. -/
def laneArgSets (st : Stencil) (h : Heap) (L : MapLaunch) : List (List Val) :=
  match h.lookup? L.inAddr with
  | some inO => (List.range L.n).filterMap (st.args inO.objs)
  | none => []

/-- After the launch: output lane `i < n` holds `f` of lane `i`'s arguments, output lanes
`n ≤ i` are untouched, the output cell keeps its header, nothing is allocated, and every
other address (the input included) is framed. -/
def KernelPost (st : Stencil) (f : List Val → Option Val) (h h' : Heap) (L : MapLaunch) :
    Prop :=
  ∃ inO outO outO', h.lookup? L.inAddr = some inO ∧ h.lookup? L.outAddr = some outO ∧
    h'.lookup? L.outAddr = some outO' ∧
    outO' = { outO with objs := outO'.objs } ∧
    (∀ i, i < L.n → outO'.objs[i]? = (st.args inO.objs i).bind f) ∧
    (∀ i, L.n ≤ i → outO'.objs[i]? = outO.objs[i]?) ∧
    h'.nextAddr = h.nextAddr ∧ frameExcept h h' L.outAddr

/-- Run lanes in the order `σ`. -/
def runLanes (lane : Nat → Heap → Option Heap) : List Nat → Heap → Option Heap
  | [], h => some h
  | t :: ts, h => (lane t h).bind (runLanes lane ts)

/-- A lowered kernel, given the meaning `f` of its lane body, runs lane `tid` as
`lane f L tid`. For every admitted launch, every `f` that `body` computes on the lanes'
arguments, and every order of the `grid` lanes, the run succeeds and meets `KernelPost`.
Quantifying over every order is how the contract says lanes do not race. -/
def gpuKernelContract (st : Stencil) (prog : ProgEnv) (params : List Param) (body : Code)
    (lane : (List Val → Option Val) → MapLaunch → Nat → Heap → Option Heap) : Prop :=
  ∀ f h L σ, MapPre h L → LaneBodyComputes prog params body f h (laneArgSets st h L) →
    σ.Perm (List.range L.grid) →
    ∃ h', runLanes (lane f L) σ h = some h' ∧ KernelPost st f h h' L

/-- Reference lane: predicated on `tid < n`, reads its arguments from the input cell and
writes output lane `tid`. -/
def refLane (st : Stencil) (f : List Val → Option Val) (L : MapLaunch) (tid : Nat)
    (h : Heap) : Option Heap :=
  if tid < L.n then do
    let inO ← h.lookup? L.inAddr
    let outO ← h.lookup? L.outAddr
    let r ← (st.args inO.objs tid).bind f
    if tid < outO.objs.length then
      some (h.writeCell L.outAddr { outO with objs := outO.objs.set tid r })
    else none
  else some h

/-- Distinct lanes commute on every heap. -/
def LanesCommute (lane : Nat → Heap → Option Heap) : Prop :=
  ∀ x y, x ≠ y → ∀ h, (lane x h).bind (lane y) = (lane y h).bind (lane x)

/-- Pairwise-commuting lanes give the same result in every order of a duplicate-free list. -/
theorem runLanes_perm {lane : Nat → Heap → Option Heap} (hC : LanesCommute lane)
    {l l' : List Nat} (hp : l.Perm l') (hnd : l.Nodup) :
    ∀ h, runLanes lane l h = runLanes lane l' h := by
  induction hp with
  | nil => intro h; rfl
  | cons x _ ih =>
    intro h
    simp only [runLanes]
    cases lane x h with
    | none => rfl
    | some h1 => exact ih (List.nodup_cons.mp hnd).2 h1
  | swap x y l =>
    intro h
    have hxy : y ≠ x := by
      intro hEq; subst hEq; simp at hnd
    simp only [runLanes]
    rw [← Option.bind_assoc, ← Option.bind_assoc, hC y x hxy h]
  | trans h1 _ ih1 ih2 =>
    intro h
    rw [ih1 hnd, ih2 (h1.nodup_iff.mp hnd)]

theorem writeCell_writeCell (h : Heap) (a : Addr) (o1 o2 : HeapObj) :
    (h.writeCell a o1).writeCell a o2 = h.writeCell a o2 := by
  simp [Heap.writeCell, List.filter_filter]

theorem lookup_writeCell_self {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.writeCell, Heap.lookup?, ho]

/-- The reference lanes commute whenever input and output are distinct cells: they read
only the input and write distinct output lanes. -/
theorem refLane_commute (st : Stencil) (f : List Val → Option Val) (L : MapLaunch)
    (hNe : L.inAddr ≠ L.outAddr) : LanesCommute (refLane st f L) := by
  intro x y hxy h
  have hIn : ∀ (h' : Heap) o, (h'.writeCell L.outAddr o).lookup? L.inAddr = h'.lookup? L.inAddr :=
    fun h' o => lookup_writeCell_other h' L.outAddr L.inAddr o hNe
  unfold refLane
  by_cases hx : x < L.n <;> by_cases hy : y < L.n <;> simp only [hx, hy, ite_true, ite_false]
  · cases hI : h.lookup? L.inAddr with
    | none => simp
    | some inO =>
      cases hO : h.lookup? L.outAddr with
      | none => simp
      | some outO =>
        have hSelf : ∀ (h' : Heap) (objs : List Val),
            (h'.writeCell L.outAddr { outO with objs := objs }).lookup? L.outAddr =
              some { outO with objs := objs } :=
          fun h' objs => lookup_writeCell_self (o := { outO with objs := objs })
            (show 1 ≤ outO.rc from lookup_rc_pos hO)
        cases hrx : (st.args inO.objs x).bind f <;> cases hry : (st.args inO.objs y).bind f <;>
          by_cases hlx : x < outO.objs.length <;> by_cases hly : y < outO.objs.length <;>
          simp [hI, hrx, hry, hlx, hly, hIn, hSelf, writeCell_writeCell, List.set_comm _ _ hxy]
  all_goals simp

/-- Shared-memory scratch access by workgroup lane `tid` in barrier epoch `epoch`. -/
structure SharedAccess where
  tid   : Nat
  epoch : Nat
  slot  : Nat
  write : Bool
  deriving Repr, DecidableEq

/-- Two accesses from different lanes to the same slot, at least one a store. -/
def Conflict (a b : SharedAccess) : Prop :=
  a.tid ≠ b.tid ∧ a.slot = b.slot ∧ (a.write = true ∨ b.write = true)

/-- `accesses lanes` is the scratch trace a lowered workgroup of `lanes` lanes issues.
Every pair of conflicting accesses lies in different barrier epochs, so a load of a
neighbour's slot always follows the barrier that publishes the neighbour's store. -/
def barrierEpochContract (accesses : Nat → List SharedAccess) : Prop :=
  ∀ lanes, ∀ a ∈ accesses lanes, ∀ b ∈ accesses lanes, Conflict a b → a.epoch ≠ b.epoch

/-! ### S2 lane bodies, launches, and positive traces -/

/-- `x ↦ x + x` on `i32`: parameter `0`, result `1`. -/
def doubleParams : List Param := [{ id := 0, ty := .scalar .i32 }]
def doubleBody : Code := .letOp 1 (.scalar .i32) (.add .i32) [0, 0] (.ret 1)

def doubleFn : List Val → Option Val
  | [.word .i32 a] => some (.word .i32 (ScalarTy.i32.clamp (a + a)))
  | _ => none

/-- `(a, b) ↦ a + b` on `i32`: parameters `0`, `1`, result `2`. -/
def sumParams : List Param := [{ id := 0, ty := .scalar .i32 }, { id := 1, ty := .scalar .i32 }]
def sumBody : Code := .letOp 2 (.scalar .i32) (.add .i32) [0, 1] (.ret 2)

def sumFn : List Val → Option Val
  | [.word .i32 a, .word .i32 b] => some (.word .i32 (ScalarTy.i32.clamp (a + b)))
  | _ => none

def laneProg : ProgEnv := {}

theorem doubleBody_computes (h : Heap) (argSets : List (List Val))
    (hArgs : ∀ args ∈ argSets, ∃ a, args = [.word .i32 a]) :
    LaneBodyComputes laneProg doubleParams doubleBody doubleFn h argSets := by
  intro args hMem
  obtain ⟨a, rfl⟩ := hArgs args hMem
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  exact OmniEval.letOp (argVals := [.word .i32 a, .word .i32 a])
    (v := .word .i32 (ScalarTy.i32.clamp (a + a))) (by simp [VarEnv.lookup?, VarEnv.bind])
    (by simp [evalPrimOp, scalarTy_beq_self])
    (OmniEval.ret (by simp [VarEnv.lookup?, VarEnv.bind]) rfl ⟨rfl, rfl⟩)

theorem sumBody_computes (h : Heap) (argSets : List (List Val))
    (hArgs : ∀ args ∈ argSets, ∃ a b, args = [.word .i32 a, .word .i32 b]) :
    LaneBodyComputes laneProg sumParams sumBody sumFn h argSets := by
  intro args hMem
  obtain ⟨a, b, rfl⟩ := hArgs args hMem
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  exact OmniEval.letOp (argVals := [.word .i32 a, .word .i32 b])
    (v := .word .i32 (ScalarTy.i32.clamp (a + b))) (by simp [VarEnv.lookup?, VarEnv.bind])
    (by simp [evalPrimOp, scalarTy_beq_self])
    (OmniEval.ret (by simp [VarEnv.lookup?, VarEnv.bind]) rfl ⟨rfl, rfl⟩)

def w32 (n : Nat) : Val := .word .i32 (BitVec.ofNat 64 n)

/-- Input cell `0` is shared with the caller (`rc = 2`); output cell `1` is exclusive and
its last two lanes (`9`) lie past `n`. -/
def gpuHeap : Heap :=
  { cells :=
      [ (0, { rc := 2, tag := 0, objs := [w32 1, w32 2, w32 3, w32 4], scalars := [] })
      , (1, { rc := 1, tag := 0, objs := [w32 0, w32 0, w32 9, w32 9], scalars := [] }) ]
    nextAddr := 2 }

/-- Two outputs, launched on a grid of four lanes. -/
def mapLaunch : MapLaunch := { inAddr := 0, outAddr := 1, n := 2, grid := 4 }

/-- Three outputs, launched on a grid of four lanes. -/
def stencilLaunch : MapLaunch := { inAddr := 0, outAddr := 1, n := 3, grid := 4 }

def outCell (objs : List Val) : HeapObj := { rc := 1, tag := 0, objs := objs, scalars := [] }

def inCell : HeapObj :=
  { rc := 2, tag := 0, objs := [w32 1, w32 2, w32 3, w32 4], scalars := [] }

def afterOut (objs : List Val) : Heap :=
  { cells := [(1, outCell objs), (0, inCell)], nextAddr := 2 }

theorem gpuHeap_pre : MapPre gpuHeap mapLaunch ∧ MapPre gpuHeap stencilLaunch := by
  refine ⟨⟨by decide, by decide, ⟨inCell, by decide, by decide⟩,
      ⟨outCell [w32 0, w32 0, w32 9, w32 9], by decide, rfl, by decide, by decide⟩⟩,
    ⟨by decide, by decide, ⟨inCell, by decide, by decide⟩,
      ⟨outCell [w32 0, w32 0, w32 9, w32 9], by decide, rfl, by decide, by decide⟩⟩⟩

/-- Lanes `0 .. 3` in any order give the result of the order `[0, 1, 2, 3]`. -/
theorem runLanes_anyOrder {lane : Nat → Heap → Option Heap} (hC : LanesCommute lane)
    {h h' : Heap} (hRun : runLanes lane [0, 1, 2, 3] h = some h')
    {σ : List Nat} (hσ : σ.Perm (List.range 4)) : runLanes lane σ h = some h' := by
  rw [runLanes_perm hC hσ (hσ.nodup_iff.mpr List.nodup_range) h]
  exact hRun

theorem frameExcept_afterOut (objs : List Val) : frameExcept gpuHeap (afterOut objs) 1 := by
  intro b hb
  by_cases h0 : b = 0
  · subst h0; simp [Heap.lookup?, gpuHeap, afterOut, inCell]
  · have h0' : (0 == b) = false := beq_false_of_ne (Ne.symm h0)
    have h1' : (1 == b) = false := beq_false_of_ne (Ne.symm hb)
    simp [Heap.lookup?, gpuHeap, afterOut, List.find?, h0', h1']

/-- `map (x ↦ x + x)` over `[1, 2]`: every lane order yields `[2, 4, 9, 9]`, and the
untouched tail and the shared input are preserved. -/
theorem gpuMap_allOrdersPosWitness :
    LaneBodyComputes laneProg doubleParams doubleBody doubleFn gpuHeap
      (laneArgSets .map gpuHeap mapLaunch) ∧
    ∀ σ, σ.Perm (List.range mapLaunch.grid) →
      runLanes (refLane .map doubleFn mapLaunch) σ gpuHeap =
        some (afterOut [w32 2, w32 4, w32 9, w32 9]) ∧
      KernelPost .map doubleFn gpuHeap (afterOut [w32 2, w32 4, w32 9, w32 9]) mapLaunch := by
  refine ⟨doubleBody_computes _ _ ?_,
    fun σ hσ =>
      ⟨runLanes_anyOrder (refLane_commute _ _ _ (by decide)) (by decide) hσ, ?_⟩⟩
  · intro args hArgs
    have hSets : laneArgSets .map gpuHeap mapLaunch = [[w32 1], [w32 2]] := by decide
    rw [hSets] at hArgs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hArgs
    rcases hArgs with rfl | rfl <;> exact ⟨_, rfl⟩
  · refine ⟨inCell, outCell [w32 0, w32 0, w32 9, w32 9], outCell [w32 2, w32 4, w32 9, w32 9],
      by decide, by decide, by decide, rfl, fun i hi => ?_, fun i hi => ?_, rfl,
      frameExcept_afterOut _⟩
    · rcases i with _ | _ | i
      · decide
      · decide
      · simp [mapLaunch] at hi <;> omega
    · rcases i with _ | _ | _ | _ | i
      · simp [mapLaunch] at hi <;> omega
      · simp [mapLaunch] at hi <;> omega
      · rfl
      · rfl
      · simp [outCell]

/-- Left stencil `out[i] = in[i - 1] + in[i]` over `[1, 2, 3]`: every lane order yields
`[2, 3, 5, 9]`. -/
theorem gpuStencil_allOrdersPosWitness :
    LaneBodyComputes laneProg sumParams sumBody sumFn gpuHeap
      (laneArgSets .left gpuHeap stencilLaunch) ∧
    ∀ σ, σ.Perm (List.range stencilLaunch.grid) →
      runLanes (refLane .left sumFn stencilLaunch) σ gpuHeap =
        some (afterOut [w32 2, w32 3, w32 5, w32 9]) ∧
      KernelPost .left sumFn gpuHeap (afterOut [w32 2, w32 3, w32 5, w32 9]) stencilLaunch := by
  refine ⟨sumBody_computes _ _ ?_,
    fun σ hσ =>
      ⟨runLanes_anyOrder (refLane_commute _ _ _ (by decide)) (by decide) hσ, ?_⟩⟩
  · intro args hArgs
    have hSets : laneArgSets .left gpuHeap stencilLaunch =
        [[w32 1, w32 1], [w32 1, w32 2], [w32 2, w32 3]] := by decide
    rw [hSets] at hArgs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hArgs
    rcases hArgs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · refine ⟨inCell, outCell [w32 0, w32 0, w32 9, w32 9], outCell [w32 2, w32 3, w32 5, w32 9],
      by decide, by decide, by decide, rfl, fun i hi => ?_, fun i hi => ?_, rfl,
      frameExcept_afterOut _⟩
    · rcases i with _ | _ | _ | i
      · decide
      · decide
      · decide
      · simp [stencilLaunch] at hi <;> omega
    · rcases i with _ | _ | _ | _ | i
      · simp [stencilLaunch] at hi
      · simp [stencilLaunch] at hi
      · simp [stencilLaunch] at hi
      · rfl
      · simp [outCell]

/-! ### S2 mutants -/

/-- Drops the `tid < n` predicate: lanes `n ≤ tid < grid` also write their output lane. -/
def oobGridThreadMutant (st : Stencil) (f : List Val → Option Val) (L : MapLaunch)
    (tid : Nat) (h : Heap) : Option Heap :=
  refLane st f { L with n := L.grid } tid h

theorem oobGridThreadMutant_clobbersTail :
    runLanes (oobGridThreadMutant .map doubleFn mapLaunch) [0, 1, 2, 3] gpuHeap =
      some (afterOut [w32 2, w32 4, w32 6, w32 8]) := by
  decide

theorem oobGridThreadMutant_not_contract :
    ¬ gpuKernelContract .map laneProg doubleParams doubleBody (oobGridThreadMutant .map) := by
  intro hC
  obtain ⟨h', hRun, _, outO, outO', _, hOut, hOut', _, _, hTail, _⟩ :=
    hC doubleFn gpuHeap mapLaunch [0, 1, 2, 3] gpuHeap_pre.1 gpuMap_allOrdersPosWitness.1
      (List.Perm.refl _)
  rw [oobGridThreadMutant_clobbersTail] at hRun
  cases hRun
  rw [show gpuHeap.lookup? mapLaunch.outAddr = some (outCell [w32 0, w32 0, w32 9, w32 9]) by decide] at hOut
  cases hOut
  rw [show (afterOut [w32 2, w32 4, w32 6, w32 8]).lookup? mapLaunch.outAddr =
      some (outCell [w32 2, w32 4, w32 6, w32 8]) by decide] at hOut'
  cases hOut'
  have hT := hTail 2 (by decide)
  revert hT
  decide

/-- Writes each result into the input cell, as an in-place lowering of
`inAddr = outAddr` would: later lanes read neighbours that are already overwritten, and
the caller's shared (`rc = 2`) input changes. -/
def aliasedInOutBufferMutant (st : Stencil) (f : List Val → Option Val) (L : MapLaunch)
    (tid : Nat) (h : Heap) : Option Heap :=
  refLane st f { L with outAddr := L.inAddr } tid h

def aliasedAfter : Heap :=
  { cells := [ (0, { inCell with objs := [w32 2, w32 4, w32 7, w32 4] })
             , (1, outCell [w32 0, w32 0, w32 9, w32 9]) ]
    nextAddr := 2 }

/-- Lane `1` reads the already-written `in[0] = 2` and stores `4`, where the reference
stores `1 + 2 = 3`; the caller's root `0` observes the change. -/
theorem aliasedInOutBufferMutant_corrupts_observe :
    runLanes (aliasedInOutBufferMutant .left sumFn stencilLaunch) [0, 1, 2, 3] gpuHeap =
      some aliasedAfter ∧
    observe [0] .unit aliasedAfter ≠ observe [0] .unit gpuHeap := by
  constructor
  · decide
  · simp [observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?, aliasedAfter,
      gpuHeap, inCell, outCell, w32, ScalarTy.clamp, ScalarTy.mask64]

theorem aliasedInOutBufferMutant_not_contract :
    ¬ gpuKernelContract .left laneProg sumParams sumBody (aliasedInOutBufferMutant .left) := by
  intro hC
  obtain ⟨h', hRun, _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
    hC sumFn gpuHeap stencilLaunch [0, 1, 2, 3] gpuHeap_pre.2 gpuStencil_allOrdersPosWitness.1
      (List.Perm.refl _)
  rw [aliasedInOutBufferMutant_corrupts_observe.1] at hRun
  cases hRun
  have hF := hFrame 0 (by decide)
  revert hF
  decide

/-- Two-phase neighbour exchange: in epoch `0` lane `t` stores slot `t`; in the next
phase lane `t` loads slot `t + 1` (the last lane loads its own slot). With `barrier` the
loads run in epoch `1`; without it they share epoch `0` with the stores. -/
def neighborExchange (barrier : Bool) (lanes : Nat) : List SharedAccess :=
  (List.range lanes).map (fun t => ⟨t, 0, t, true⟩) ++
  (List.range lanes).map (fun t =>
    ⟨t, if barrier then 1 else 0, if t + 1 < lanes then t + 1 else t, false⟩)

theorem neighborExchange_barrier_contract : barrierEpochContract (neighborExchange true) := by
  intro lanes a ha b hb ⟨hTid, hSlot, hW⟩
  simp only [neighborExchange, List.mem_append, List.mem_map, List.mem_range, ite_true] at ha hb
  rcases ha with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;> rcases hb with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ <;>
    simp_all

/-- `neighborExchange_barrier_contract` at `lanes = 1`: the only lane stores slot `0` and then
loads its own slot, so its store and its load share a `tid` and `Conflict` never fires. -/
theorem neighborExchange_barrier_contract_lanes1 :
    ∀ a ∈ neighborExchange true 1, ∀ b ∈ neighborExchange true 1,
      Conflict a b → a.epoch ≠ b.epoch :=
  neighborExchange_barrier_contract 1

/-- `neighborExchange_barrier_contract` at `lanes = 3`. -/
theorem neighborExchange_barrier_contract_lanes3 :
    ∀ a ∈ neighborExchange true 3, ∀ b ∈ neighborExchange true 3,
      Conflict a b → a.epoch ≠ b.epoch :=
  neighborExchange_barrier_contract 3

/-- `neighborExchange_barrier_contract` at `lanes = 5`. -/
theorem neighborExchange_barrier_contract_lanes5 :
    ∀ a ∈ neighborExchange true 5, ∀ b ∈ neighborExchange true 5,
      Conflict a b → a.epoch ≠ b.epoch :=
  neighborExchange_barrier_contract 5

/-- One scratch access: a store writes lane `tid`'s value; a load records what it saw. -/
def stepShared (vals : Nat → Val) (st : List Val × List (Nat × Val)) (a : SharedAccess) :
    List Val × List (Nat × Val) :=
  if a.write then (st.1.set a.slot (vals a.tid), st.2)
  else (st.1, st.2 ++ [(a.tid, st.1.getD a.slot .unit)])

/-- Run scratch accesses in order from `scratch`: final scratch and every load's value. -/
def runShared (vals : Nat → Val) (scratch : List Val) (σ : List SharedAccess) :
    List Val × List (Nat × Val) :=
  σ.foldl (stepShared vals) (scratch, [])

/-- With the barrier, the epoch order lets lane `0` load lane `1`'s store. -/
theorem neighborExchange_barrierPosWitness :
    runShared w32 [.unit, .unit] (neighborExchange true 2) =
      ([w32 0, w32 1], [(0, w32 1), (1, w32 1)]) := by
  decide

/-- Omits the barrier: neighbour loads share epoch `0` with the stores. -/
def missingBarrierMutant : Nat → List SharedAccess := neighborExchange false

/-- Lane `1`'s store of slot `1` and lane `0`'s load of slot `1` share epoch `0`. -/
theorem missingBarrierMutant_not_contract : ¬ barrierEpochContract missingBarrierMutant := by
  intro hC
  exact hC 2 ⟨1, 0, 1, true⟩ (by decide) ⟨0, 0, 1, false⟩ (by decide)
    ⟨by decide, rfl, Or.inl rfl⟩ rfl

/-- Without the barrier the order `[store 0, load 0, store 1, load 1]` is a valid
interleaving of the mutant's accesses (each lane stores before it loads), and lane `0`
loads slot `1` before lane `1` stores it: it sees the stale `.unit`, not `w32 1`. -/
theorem missingBarrierMutant_readsStale :
    List.Perm [⟨0, 0, 0, true⟩, ⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 0, 1, false⟩]
      (missingBarrierMutant 2) ∧
    runShared w32 [.unit, .unit]
        [⟨0, 0, 0, true⟩, ⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 0, 1, false⟩] =
      ([w32 0, w32 1], [(0, .unit), (1, w32 1)]) := by
  constructor <;> decide

end LeanNative.Semantics.Wave2Specs
