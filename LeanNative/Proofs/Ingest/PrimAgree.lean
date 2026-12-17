import LeanNative.Semantics.LCNFPrim
import LeanNative.IR.LCNFIngest

/-!
# Scalar `fap` agreement: `lcnfScalarFap` vs. the ingest image (`LeanNative.Proofs.Ingest.PrimAgree`)

For every intrinsic `f` with `matchScalarPrimOp? f = some (op, opTy)`, `LCNFIngest.lowerImpureCode`
emits `letOp dst opTy op argIds` (value ops), or, for comparisons (`opTy = .scalar .i1`),
`letOp cmp i1 op argIds; letOp dst i8 (zext i1 i8) [cmp]`. The argument list is passed unchanged
(no erasure or reordering: `resolveArgs` keeps every argument in order, and an `.erased` argument is
the value `.imm 0`, which both sides reject).

`lcnfScalarFap_agree_val` / `lcnfScalarFap_agree_cmp` state that the `evalPrimOp` image computes
*exactly* `lcnfScalarFap f args`, for **all** argument lists and heaps (both sides are `none` on
ill-typed arguments). `lcnfScalarFap_none_of_match_none` covers the other side: a name ingest lowers as a
call is never a scalar intrinsic for the LCNF semantics. `lcnfScalarFap` is defined from Lean's `UIntN` operations, so this is a real
bit-vector agreement proof per intrinsic, not a restatement.
-/

namespace LeanNative.Proofs.Ingest.PrimAgree

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- Shape of a binary `evalPrimOp` case: two words of type `s`, result of type `r`. -/
def wBin (s r : ScalarTy) (g : BitVec 64 → BitVec 64 → BitVec 64) : List Val → Option Val
  | [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word r (g a b)) else none
  | _ => none

/-- Shape of a unary `evalPrimOp` case: one word of type `s`, result of type `r`. -/
def wUn (s r : ScalarTy) (g : BitVec 64 → BitVec 64) : List Val → Option Val
  | [.word s1 a] => if s == s1 then some (.word r (g a)) else none
  | _ => none

theorem clamp_toNat (s : ScalarTy) (x : BitVec 64) : (s.clamp x).toNat = x.toNat % 2 ^ s.bits := by
  cases s <;> simp only [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.bits, BitVec.toNat_and]
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 64
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 64

theorem shiftMask_toNat (s : ScalarTy) (b : BitVec 64) :
    (b &&& s.shiftMask64).toNat = b.toNat % s.bits := by
  cases s <;> simp only [ScalarTy.shiftMask64, ScalarTy.bits, BitVec.toNat_and]
  · simp [Nat.mod_one]
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem toUInt8_toBitVec (c : Bool) :
    (Bool.toUInt8 c).toBitVec.setWidth 64 = (if c = true then 1#64 else 0#64) := by
  cases c <;> rfl

/-- `zext i1 i8` of a comparison bit is the same `0`/`1` byte. -/
theorem zext_cmpBit (c : Bool) (h : Heap) :
    evalPrimOp (.zext .i1 .i8) [.word .i1 (if c = true then 1#64 else 0#64)] h
      = some (.word .i8 (if c = true then 1#64 else 0#64)) := by
  cases c <;> rfl

/-! ## Shapes of the `evalPrimOp` cases used by ingest -/

theorem shape_add (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.add s) args h = wBin s s (fun a b => s.clamp (a + b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_sub (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.sub s) args h = wBin s s (fun a b => s.clamp (a - b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_mul (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.mul s) args h = wBin s s (fun a b => s.clamp (a * b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_band (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.band s) args h = wBin s s (fun a b => s.clamp (a &&& b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_bor (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.bor s) args h = wBin s s (fun a b => s.clamp (a ||| b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_bxor (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.bxor s) args h = wBin s s (fun a b => s.clamp (a ^^^ b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_udiv (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.udiv s) args h = wBin s s (fun a b => if s.clamp b == 0#64 then 0#64 else s.clamp (s.clamp a / s.clamp b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_urem (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.urem s) args h = wBin s s (fun a b => if s.clamp b == 0#64 then s.clamp a else s.clamp (s.clamp a % s.clamp b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_shl (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.shl s) args h = wBin s s (fun a b => s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64))) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_lshr (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.lshr s) args h = wBin s s (fun a b => s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64))) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_not (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.not s) args h = wUn s s (fun a => s.clamp (~~~a)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, rest⟩⟩ <;> (try cases v1) <;> rfl

theorem wBin_zext (s : ScalarTy) (c : BitVec 64 → BitVec 64 → Bool) (args : List Val) (h : Heap) :
    (wBin s .i1 (fun a b => if c a b = true then 1#64 else 0#64) args).bind
        (fun v => evalPrimOp (.zext .i1 .i8) [v] h)
      = wBin s .i8 (fun a b => if c a b = true then 1#64 else 0#64) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;> try rfl
  simp only [wBin]
  split
  · exact zext_cmpBit (c a b) h
  · rfl

theorem shape_eq (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.eq s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a == s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.eq s) args h = wBin s .i1 (fun a b => if (s.clamp a == s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_ult (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.ult s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a).ult (s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.ult s) args h = wBin s .i1 (fun a b => if (s.clamp a).ult (s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_ule (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.ule s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a).ule (s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.ule s) args h = wBin s .i1 (fun a b => if (s.clamp a).ule (s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_trunc_i32_i8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i32 .i8) args h = wUn .i32 .i8 (fun a => ScalarTy.i8.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i16 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i16) args h = wUn .i64 .i16 (fun a => ScalarTy.i16.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i32 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i32) args h = wUn .i64 .i32 (fun a => ScalarTy.i32.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i8) args h = wUn .i64 .i8 (fun a => ScalarTy.i8.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i16_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i16 .i64) args h = wUn .i16 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i16.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i32_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i32 .i64) args h = wUn .i32 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i32.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i64_usize (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i64 .usize) args h = wUn .i64 .usize (fun a => ScalarTy.usize.clamp (ScalarTy.i64.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i8_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i8 .i64) args h = wUn .i8 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i8.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_usize_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .usize .i64) args h = wUn .usize .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.usize.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

/-! ## Reading `UIntN` arguments out of `Val` words -/

theorem width_bin_i8 (r : ScalarTy) (G : BitVec 64 → BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt8 → UInt8 → β)
    (hG : ∀ a b, Val.word r (G a b) = wr (g (UInt8.ofBitVec (a.setWidth 8)) (UInt8.ofBitVec (b.setWidth 8)))) (args : List Val) :
    wBin .i8 r G args = lcBin rdU8 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    (try cases s1) <;> (try cases s2) <;> simp (config := {decide := true}) [wBin, lcBin, rdU8, hG]

theorem width_un_i8 (r : ScalarTy) (G : BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt8 → β)
    (hG : ∀ a, Val.word r (G a) = wr (g (UInt8.ofBitVec (a.setWidth 8)))) (args : List Val) :
    wUn .i8 r G args = lcUn rdU8 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    (try cases s1) <;> simp (config := {decide := true}) [wUn, lcUn, rdU8, hG]

theorem width_bin_i16 (r : ScalarTy) (G : BitVec 64 → BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt16 → UInt16 → β)
    (hG : ∀ a b, Val.word r (G a b) = wr (g (UInt16.ofBitVec (a.setWidth 16)) (UInt16.ofBitVec (b.setWidth 16)))) (args : List Val) :
    wBin .i16 r G args = lcBin rdU16 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    (try cases s1) <;> (try cases s2) <;> simp (config := {decide := true}) [wBin, lcBin, rdU16, hG]

theorem width_un_i16 (r : ScalarTy) (G : BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt16 → β)
    (hG : ∀ a, Val.word r (G a) = wr (g (UInt16.ofBitVec (a.setWidth 16)))) (args : List Val) :
    wUn .i16 r G args = lcUn rdU16 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    (try cases s1) <;> simp (config := {decide := true}) [wUn, lcUn, rdU16, hG]

theorem width_bin_i32 (r : ScalarTy) (G : BitVec 64 → BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt32 → UInt32 → β)
    (hG : ∀ a b, Val.word r (G a b) = wr (g (UInt32.ofBitVec (a.setWidth 32)) (UInt32.ofBitVec (b.setWidth 32)))) (args : List Val) :
    wBin .i32 r G args = lcBin rdU32 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    (try cases s1) <;> (try cases s2) <;> simp (config := {decide := true}) [wBin, lcBin, rdU32, hG]

theorem width_un_i32 (r : ScalarTy) (G : BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt32 → β)
    (hG : ∀ a, Val.word r (G a) = wr (g (UInt32.ofBitVec (a.setWidth 32)))) (args : List Val) :
    wUn .i32 r G args = lcUn rdU32 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    (try cases s1) <;> simp (config := {decide := true}) [wUn, lcUn, rdU32, hG]

theorem width_bin_i64 (r : ScalarTy) (G : BitVec 64 → BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt64 → UInt64 → β)
    (hG : ∀ a b, Val.word r (G a b) = wr (g (UInt64.ofBitVec a) (UInt64.ofBitVec b))) (args : List Val) :
    wBin .i64 r G args = lcBin rdU64 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    (try cases s1) <;> (try cases s2) <;> simp (config := {decide := true}) [wBin, lcBin, rdU64, hG]

theorem width_un_i64 (r : ScalarTy) (G : BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt64 → β)
    (hG : ∀ a, Val.word r (G a) = wr (g (UInt64.ofBitVec a))) (args : List Val) :
    wUn .i64 r G args = lcUn rdU64 wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    (try cases s1) <;> simp (config := {decide := true}) [wUn, lcUn, rdU64, hG]

theorem width_bin_usize (r : ScalarTy) (G : BitVec 64 → BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt64 → UInt64 → β)
    (hG : ∀ a b, Val.word r (G a b) = wr (g (UInt64.ofBitVec a) (UInt64.ofBitVec b))) (args : List Val) :
    wBin .usize r G args = lcBin rdUSize wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    (try cases s1) <;> (try cases s2) <;> simp (config := {decide := true}) [wBin, lcBin, rdUSize, hG]

theorem width_un_usize (r : ScalarTy) (G : BitVec 64 → BitVec 64) {β : Type}
    (wr : β → Val) (g : UInt64 → β)
    (hG : ∀ a, Val.word r (G a) = wr (g (UInt64.ofBitVec a))) (args : List Val) :
    wUn .usize r G args = lcUn rdUSize wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    (try cases s1) <;> simp (config := {decide := true}) [wUn, lcUn, rdUSize, hG]

/-! ## Bit-vector identities -/

theorem udiv_simp (s : ScalarTy) (a b : BitVec 64) :
    (if s.clamp b == 0#64 then 0#64 else s.clamp (s.clamp a / s.clamp b)) = s.clamp (s.clamp a / s.clamp b) := by
  split <;> simp_all [BitVec.udiv_zero, ScalarTy.clamp]
theorem urem_simp (s : ScalarTy) (a b : BitVec 64) :
    (if s.clamp b == 0#64 then s.clamp a else s.clamp (s.clamp a % s.clamp b)) = s.clamp (s.clamp a % s.clamp b) := by
  split
  · rename_i hb; simp only [beq_iff_eq] at hb; rw [hb, BitVec.umod_zero]
    apply BitVec.eq_of_toNat_eq; simp [clamp_toNat]
  · rfl
theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  apply BitVec.eq_of_toNat_eq; rw [clamp_toNat]; exact Nat.mod_eq_of_lt x.isLt
theorem clamp_usize (x : BitVec 64) : ScalarTy.usize.clamp x = x := by
  apply BitVec.eq_of_toNat_eq; rw [clamp_toNat]; exact Nat.mod_eq_of_lt x.isLt
theorem mask_i64 (b : BitVec 64) : b &&& ScalarTy.i64.shiftMask64 = b % 64#64 := by
  apply BitVec.eq_of_toNat_eq; rw [shiftMask_toNat, BitVec.toNat_umod]; rfl
theorem mask_usize (b : BitVec 64) : b &&& ScalarTy.usize.shiftMask64 = b % 64#64 := by
  apply BitVec.eq_of_toNat_eq; rw [shiftMask_toNat, BitVec.toNat_umod]; rfl
theorem clamp_sw (s : ScalarTy) (x : BitVec 64) : s.clamp x = (x.setWidth s.bits).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [clamp_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (ScalarTy.bits_le_64 s)))).symm
theorem sw_udiv32 (x y : BitVec 32) : (x.setWidth 64 / y.setWidth 64).setWidth 32 = x / y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)
theorem sw_umod32 (x y : BitVec 32) : (x.setWidth 64 % y.setWidth 64).setWidth 32 = x % y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)
theorem sw_shl32 (x : BitVec 32) (b : BitVec 64) :
    ((x.setWidth 64 <<< (b &&& ScalarTy.i32.shiftMask64)).setWidth 32)
      = x <<< (b.setWidth 32 % 32#32) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, shiftMask_toNat,
    BitVec.toNat_umod, ScalarTy.bits]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
  have : b.toNat % 2 ^ 32 % (32#32).toNat = b.toNat % 32 := by
    rw [show (32#32).toNat = 32 from rfl]; omega
  rw [this]
theorem sw_lshr32 (x : BitVec 32) (b : BitVec 64) :
    ((x.setWidth 64 >>> (b &&& ScalarTy.i32.shiftMask64)).setWidth 32)
      = x >>> (b.setWidth 32 % 32#32) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.ushiftRight_eq', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, shiftMask_toNat,
    BitVec.toNat_umod, ScalarTy.bits, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  have : b.toNat % 2 ^ 32 % (32#32).toNat = b.toNat % 32 := by
    rw [show (32#32).toNat = 32 from rfl]; omega
  rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
macro "prim_bv" : tactic => `(tactic| (
  (try simp only [udiv_simp, urem_simp])
  (try simp only [clamp_i64, clamp_usize, mask_i64, mask_usize])
  first
  | rfl
  | (simp only [clamp_sw, ScalarTy.bits, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_add, BitVec.setWidth_mul,
        BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor, sw_udiv32, sw_umod32, sw_shl32, sw_lshr32,
        Nat.le_refl, Nat.reduceLeDiff]
     done)
  | (simp only [clamp_sw, ScalarTy.bits, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_add, BitVec.setWidth_mul,
        BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor, sw_udiv32, sw_umod32, sw_shl32, sw_lshr32,
        Nat.le_refl, Nat.reduceLeDiff]
     rfl)
  | (apply BitVec.eq_of_toNat_eq
     simp [clamp_toNat, ScalarTy.bits, BitVec.toNat_setWidth, BitVec.toNat_sub]
     omega)))

/-- Comparison closing tactic: both conditions denote the same `Nat` comparison. -/
macro "prim_cmp" : tactic => `(tactic| (
  split <;> split <;> first
  | rfl
  | (exfalso
     simp_all [BitVec.toNat_eq, clamp_toNat, BitVec.ult, BitVec.ule, ScalarTy.bits, BitVec.toNat_setWidth,
       UInt8.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
       UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le,
       UInt8.toNat, UInt16.toNat, UInt32.toNat, UInt64.toNat, UInt8.toBitVec_inj, UInt16.toBitVec_inj, UInt32.toBitVec_inj,
       UInt64.toBitVec_inj]
     try omega)))

theorem agree_UInt64_add (args : List Val) (h : Heap) :
    evalPrimOp (.add .i64) args h = lcnfScalarFap ``UInt64.add args := by
  rw [shape_add, show lcnfScalarFap ``UInt64.add args = lcBin rdU64 wrU64 (· + ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_sub (args : List Val) (h : Heap) :
    evalPrimOp (.sub .i64) args h = lcnfScalarFap ``UInt64.sub args := by
  rw [shape_sub, show lcnfScalarFap ``UInt64.sub args = lcBin rdU64 wrU64 (· - ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_mul (args : List Val) (h : Heap) :
    evalPrimOp (.mul .i64) args h = lcnfScalarFap ``UInt64.mul args := by
  rw [shape_mul, show lcnfScalarFap ``UInt64.mul args = lcBin rdU64 wrU64 (· * ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_div (args : List Val) (h : Heap) :
    evalPrimOp (.udiv .i64) args h = lcnfScalarFap ``UInt64.div args := by
  rw [shape_udiv, show lcnfScalarFap ``UInt64.div args = lcBin rdU64 wrU64 (· / ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_mod (args : List Val) (h : Heap) :
    evalPrimOp (.urem .i64) args h = lcnfScalarFap ``UInt64.mod args := by
  rw [shape_urem, show lcnfScalarFap ``UInt64.mod args = lcBin rdU64 wrU64 (· % ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_land (args : List Val) (h : Heap) :
    evalPrimOp (.band .i64) args h = lcnfScalarFap ``UInt64.land args := by
  rw [shape_band, show lcnfScalarFap ``UInt64.land args = lcBin rdU64 wrU64 (· &&& ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_lor (args : List Val) (h : Heap) :
    evalPrimOp (.bor .i64) args h = lcnfScalarFap ``UInt64.lor args := by
  rw [shape_bor, show lcnfScalarFap ``UInt64.lor args = lcBin rdU64 wrU64 (· ||| ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_xor (args : List Val) (h : Heap) :
    evalPrimOp (.bxor .i64) args h = lcnfScalarFap ``UInt64.xor args := by
  rw [shape_bxor, show lcnfScalarFap ``UInt64.xor args = lcBin rdU64 wrU64 (· ^^^ ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_shiftLeft (args : List Val) (h : Heap) :
    evalPrimOp (.shl .i64) args h = lcnfScalarFap ``UInt64.shiftLeft args := by
  rw [shape_shl, show lcnfScalarFap ``UInt64.shiftLeft args = lcBin rdU64 wrU64 (· <<< ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_shiftRight (args : List Val) (h : Heap) :
    evalPrimOp (.lshr .i64) args h = lcnfScalarFap ``UInt64.shiftRight args := by
  rw [shape_lshr, show lcnfScalarFap ``UInt64.shiftRight args = lcBin rdU64 wrU64 (· >>> ·) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_complement (args : List Val) (h : Heap) :
    evalPrimOp (.not .i64) args h = lcnfScalarFap ``UInt64.complement args := by
  rw [shape_not, show lcnfScalarFap ``UInt64.complement args = lcUn rdU64 wrU64 (~~~ ·) args from rfl]
  exact width_un_i64 _ _ _ _ (fun a => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_decEq (args : List Val) (h : Heap) :
    (evalPrimOp (.eq .i64) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt64.decEq args := by
  rw [shape_eq, show lcnfScalarFap ``UInt64.decEq args = lcBin rdU64 wrBool (fun a b => decide (a = b)) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt64_decLt (args : List Val) (h : Heap) :
    (evalPrimOp (.ult .i64) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt64.decLt args := by
  rw [shape_ult, show lcnfScalarFap ``UInt64.decLt args = lcBin rdU64 wrBool (fun a b => decide (a < b)) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt64_decLe (args : List Val) (h : Heap) :
    (evalPrimOp (.ule .i64) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt64.decLe args := by
  rw [shape_ule, show lcnfScalarFap ``UInt64.decLe args = lcBin rdU64 wrBool (fun a b => decide (a ≤ b)) args from rfl]
  exact width_bin_i64 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt32_add (args : List Val) (h : Heap) :
    evalPrimOp (.add .i32) args h = lcnfScalarFap ``UInt32.add args := by
  rw [shape_add, show lcnfScalarFap ``UInt32.add args = lcBin rdU32 wrU32 (· + ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_sub (args : List Val) (h : Heap) :
    evalPrimOp (.sub .i32) args h = lcnfScalarFap ``UInt32.sub args := by
  rw [shape_sub, show lcnfScalarFap ``UInt32.sub args = lcBin rdU32 wrU32 (· - ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_mul (args : List Val) (h : Heap) :
    evalPrimOp (.mul .i32) args h = lcnfScalarFap ``UInt32.mul args := by
  rw [shape_mul, show lcnfScalarFap ``UInt32.mul args = lcBin rdU32 wrU32 (· * ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_div (args : List Val) (h : Heap) :
    evalPrimOp (.udiv .i32) args h = lcnfScalarFap ``UInt32.div args := by
  rw [shape_udiv, show lcnfScalarFap ``UInt32.div args = lcBin rdU32 wrU32 (· / ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_mod (args : List Val) (h : Heap) :
    evalPrimOp (.urem .i32) args h = lcnfScalarFap ``UInt32.mod args := by
  rw [shape_urem, show lcnfScalarFap ``UInt32.mod args = lcBin rdU32 wrU32 (· % ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_land (args : List Val) (h : Heap) :
    evalPrimOp (.band .i32) args h = lcnfScalarFap ``UInt32.land args := by
  rw [shape_band, show lcnfScalarFap ``UInt32.land args = lcBin rdU32 wrU32 (· &&& ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_lor (args : List Val) (h : Heap) :
    evalPrimOp (.bor .i32) args h = lcnfScalarFap ``UInt32.lor args := by
  rw [shape_bor, show lcnfScalarFap ``UInt32.lor args = lcBin rdU32 wrU32 (· ||| ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_xor (args : List Val) (h : Heap) :
    evalPrimOp (.bxor .i32) args h = lcnfScalarFap ``UInt32.xor args := by
  rw [shape_bxor, show lcnfScalarFap ``UInt32.xor args = lcBin rdU32 wrU32 (· ^^^ ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_shiftLeft (args : List Val) (h : Heap) :
    evalPrimOp (.shl .i32) args h = lcnfScalarFap ``UInt32.shiftLeft args := by
  rw [shape_shl, show lcnfScalarFap ``UInt32.shiftLeft args = lcBin rdU32 wrU32 (· <<< ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_shiftRight (args : List Val) (h : Heap) :
    evalPrimOp (.lshr .i32) args h = lcnfScalarFap ``UInt32.shiftRight args := by
  rw [shape_lshr, show lcnfScalarFap ``UInt32.shiftRight args = lcBin rdU32 wrU32 (· >>> ·) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_decEq (args : List Val) (h : Heap) :
    (evalPrimOp (.eq .i32) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt32.decEq args := by
  rw [shape_eq, show lcnfScalarFap ``UInt32.decEq args = lcBin rdU32 wrBool (fun a b => decide (a = b)) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt32_decLt (args : List Val) (h : Heap) :
    (evalPrimOp (.ult .i32) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt32.decLt args := by
  rw [shape_ult, show lcnfScalarFap ``UInt32.decLt args = lcBin rdU32 wrBool (fun a b => decide (a < b)) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt32_decLe (args : List Val) (h : Heap) :
    (evalPrimOp (.ule .i32) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt32.decLe args := by
  rw [shape_ule, show lcnfScalarFap ``UInt32.decLe args = lcBin rdU32 wrBool (fun a b => decide (a ≤ b)) args from rfl]
  exact width_bin_i32 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt16_add (args : List Val) (h : Heap) :
    evalPrimOp (.add .i16) args h = lcnfScalarFap ``UInt16.add args := by
  rw [shape_add, show lcnfScalarFap ``UInt16.add args = lcBin rdU16 wrU16 (· + ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_sub (args : List Val) (h : Heap) :
    evalPrimOp (.sub .i16) args h = lcnfScalarFap ``UInt16.sub args := by
  rw [shape_sub, show lcnfScalarFap ``UInt16.sub args = lcBin rdU16 wrU16 (· - ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_mul (args : List Val) (h : Heap) :
    evalPrimOp (.mul .i16) args h = lcnfScalarFap ``UInt16.mul args := by
  rw [shape_mul, show lcnfScalarFap ``UInt16.mul args = lcBin rdU16 wrU16 (· * ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_land (args : List Val) (h : Heap) :
    evalPrimOp (.band .i16) args h = lcnfScalarFap ``UInt16.land args := by
  rw [shape_band, show lcnfScalarFap ``UInt16.land args = lcBin rdU16 wrU16 (· &&& ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_lor (args : List Val) (h : Heap) :
    evalPrimOp (.bor .i16) args h = lcnfScalarFap ``UInt16.lor args := by
  rw [shape_bor, show lcnfScalarFap ``UInt16.lor args = lcBin rdU16 wrU16 (· ||| ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_xor (args : List Val) (h : Heap) :
    evalPrimOp (.bxor .i16) args h = lcnfScalarFap ``UInt16.xor args := by
  rw [shape_bxor, show lcnfScalarFap ``UInt16.xor args = lcBin rdU16 wrU16 (· ^^^ ·) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_decEq (args : List Val) (h : Heap) :
    (evalPrimOp (.eq .i16) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt16.decEq args := by
  rw [shape_eq, show lcnfScalarFap ``UInt16.decEq args = lcBin rdU16 wrBool (fun a b => decide (a = b)) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt16_decLt (args : List Val) (h : Heap) :
    (evalPrimOp (.ult .i16) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt16.decLt args := by
  rw [shape_ult, show lcnfScalarFap ``UInt16.decLt args = lcBin rdU16 wrBool (fun a b => decide (a < b)) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt16_decLe (args : List Val) (h : Heap) :
    (evalPrimOp (.ule .i16) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt16.decLe args := by
  rw [shape_ule, show lcnfScalarFap ``UInt16.decLe args = lcBin rdU16 wrBool (fun a b => decide (a ≤ b)) args from rfl]
  exact width_bin_i16 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt8_add (args : List Val) (h : Heap) :
    evalPrimOp (.add .i8) args h = lcnfScalarFap ``UInt8.add args := by
  rw [shape_add, show lcnfScalarFap ``UInt8.add args = lcBin rdU8 wrU8 (· + ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_sub (args : List Val) (h : Heap) :
    evalPrimOp (.sub .i8) args h = lcnfScalarFap ``UInt8.sub args := by
  rw [shape_sub, show lcnfScalarFap ``UInt8.sub args = lcBin rdU8 wrU8 (· - ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_mul (args : List Val) (h : Heap) :
    evalPrimOp (.mul .i8) args h = lcnfScalarFap ``UInt8.mul args := by
  rw [shape_mul, show lcnfScalarFap ``UInt8.mul args = lcBin rdU8 wrU8 (· * ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_land (args : List Val) (h : Heap) :
    evalPrimOp (.band .i8) args h = lcnfScalarFap ``UInt8.land args := by
  rw [shape_band, show lcnfScalarFap ``UInt8.land args = lcBin rdU8 wrU8 (· &&& ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_lor (args : List Val) (h : Heap) :
    evalPrimOp (.bor .i8) args h = lcnfScalarFap ``UInt8.lor args := by
  rw [shape_bor, show lcnfScalarFap ``UInt8.lor args = lcBin rdU8 wrU8 (· ||| ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_xor (args : List Val) (h : Heap) :
    evalPrimOp (.bxor .i8) args h = lcnfScalarFap ``UInt8.xor args := by
  rw [shape_bxor, show lcnfScalarFap ``UInt8.xor args = lcBin rdU8 wrU8 (· ^^^ ·) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt8_decEq (args : List Val) (h : Heap) :
    (evalPrimOp (.eq .i8) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt8.decEq args := by
  rw [shape_eq, show lcnfScalarFap ``UInt8.decEq args = lcBin rdU8 wrBool (fun a b => decide (a = b)) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt8_decLt (args : List Val) (h : Heap) :
    (evalPrimOp (.ult .i8) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt8.decLt args := by
  rw [shape_ult, show lcnfScalarFap ``UInt8.decLt args = lcBin rdU8 wrBool (fun a b => decide (a < b)) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt8_decLe (args : List Val) (h : Heap) :
    (evalPrimOp (.ule .i8) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``UInt8.decLe args := by
  rw [shape_ule, show lcnfScalarFap ``UInt8.decLe args = lcBin rdU8 wrBool (fun a b => decide (a ≤ b)) args from rfl]
  exact width_bin_i8 _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_USize_add (args : List Val) (h : Heap) :
    evalPrimOp (.add .usize) args h = lcnfScalarFap ``USize.add args := by
  rw [shape_add, show lcnfScalarFap ``USize.add args = lcBin rdUSize wrUSize (· + ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_sub (args : List Val) (h : Heap) :
    evalPrimOp (.sub .usize) args h = lcnfScalarFap ``USize.sub args := by
  rw [shape_sub, show lcnfScalarFap ``USize.sub args = lcBin rdUSize wrUSize (· - ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_mul (args : List Val) (h : Heap) :
    evalPrimOp (.mul .usize) args h = lcnfScalarFap ``USize.mul args := by
  rw [shape_mul, show lcnfScalarFap ``USize.mul args = lcBin rdUSize wrUSize (· * ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_div (args : List Val) (h : Heap) :
    evalPrimOp (.udiv .usize) args h = lcnfScalarFap ``USize.div args := by
  rw [shape_udiv, show lcnfScalarFap ``USize.div args = lcBin rdUSize wrUSize (· / ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_mod (args : List Val) (h : Heap) :
    evalPrimOp (.urem .usize) args h = lcnfScalarFap ``USize.mod args := by
  rw [shape_urem, show lcnfScalarFap ``USize.mod args = lcBin rdUSize wrUSize (· % ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_land (args : List Val) (h : Heap) :
    evalPrimOp (.band .usize) args h = lcnfScalarFap ``USize.land args := by
  rw [shape_band, show lcnfScalarFap ``USize.land args = lcBin rdUSize wrUSize (· &&& ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_lor (args : List Val) (h : Heap) :
    evalPrimOp (.bor .usize) args h = lcnfScalarFap ``USize.lor args := by
  rw [shape_bor, show lcnfScalarFap ``USize.lor args = lcBin rdUSize wrUSize (· ||| ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_xor (args : List Val) (h : Heap) :
    evalPrimOp (.bxor .usize) args h = lcnfScalarFap ``USize.xor args := by
  rw [shape_bxor, show lcnfScalarFap ``USize.xor args = lcBin rdUSize wrUSize (· ^^^ ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_shiftLeft (args : List Val) (h : Heap) :
    evalPrimOp (.shl .usize) args h = lcnfScalarFap ``USize.shiftLeft args := by
  rw [shape_shl, show lcnfScalarFap ``USize.shiftLeft args = lcBin rdUSize wrUSize (· <<< ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_shiftRight (args : List Val) (h : Heap) :
    evalPrimOp (.lshr .usize) args h = lcnfScalarFap ``USize.shiftRight args := by
  rw [shape_lshr, show lcnfScalarFap ``USize.shiftRight args = lcBin rdUSize wrUSize (· >>> ·) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_decEq (args : List Val) (h : Heap) :
    (evalPrimOp (.eq .usize) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``USize.decEq args := by
  rw [shape_eq, show lcnfScalarFap ``USize.decEq args = lcBin rdUSize wrBool (fun a b => decide (a = b)) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_USize_decLt (args : List Val) (h : Heap) :
    (evalPrimOp (.ult .usize) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``USize.decLt args := by
  rw [shape_ult, show lcnfScalarFap ``USize.decLt args = lcBin rdUSize wrBool (fun a b => decide (a < b)) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_USize_decLe (args : List Val) (h : Heap) :
    (evalPrimOp (.ule .usize) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = lcnfScalarFap ``USize.decLe args := by
  rw [shape_ule, show lcnfScalarFap ``USize.decLe args = lcBin rdUSize wrBool (fun a b => decide (a ≤ b)) args from rfl]
  exact width_bin_usize _ _ _ _ (fun a b => by simp only [wrBool, wrU8, toUInt8_toBitVec, Val.word.injEq, true_and]; prim_cmp) args

theorem agree_UInt8_toUInt64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i8 .i64) args h = lcnfScalarFap ``UInt8.toUInt64 args := by
  rw [shape_zext_i8_i64, show lcnfScalarFap ``UInt8.toUInt64 args = lcUn rdU8 wrU64 UInt8.toUInt64 args from rfl]
  exact width_un_i8 _ _ _ _ (fun a => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt16_toUInt64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i16 .i64) args h = lcnfScalarFap ``UInt16.toUInt64 args := by
  rw [shape_zext_i16_i64, show lcnfScalarFap ``UInt16.toUInt64 args = lcUn rdU16 wrU64 UInt16.toUInt64 args from rfl]
  exact width_un_i16 _ _ _ _ (fun a => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_toUInt64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i32 .i64) args h = lcnfScalarFap ``UInt32.toUInt64 args := by
  rw [shape_zext_i32_i64, show lcnfScalarFap ``UInt32.toUInt64 args = lcUn rdU32 wrU64 UInt32.toUInt64 args from rfl]
  exact width_un_i32 _ _ _ _ (fun a => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_USize_toUInt64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .usize .i64) args h = lcnfScalarFap ``USize.toUInt64 args := by
  rw [shape_zext_usize_i64, show lcnfScalarFap ``USize.toUInt64 args = lcUn rdUSize wrU64 id args from rfl]
  exact width_un_usize _ _ _ _ (fun a => by simp only [wrU64, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_toUSize (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i64 .usize) args h = lcnfScalarFap ``UInt64.toUSize args := by
  rw [shape_zext_i64_usize, show lcnfScalarFap ``UInt64.toUSize args = lcUn rdU64 wrUSize id args from rfl]
  exact width_un_i64 _ _ _ _ (fun a => by simp only [wrUSize, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_toUInt32 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i32) args h = lcnfScalarFap ``UInt64.toUInt32 args := by
  rw [shape_trunc_i64_i32, show lcnfScalarFap ``UInt64.toUInt32 args = lcUn rdU64 wrU32 UInt64.toUInt32 args from rfl]
  exact width_un_i64 _ _ _ _ (fun a => by simp only [wrU32, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_toUInt16 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i16) args h = lcnfScalarFap ``UInt64.toUInt16 args := by
  rw [shape_trunc_i64_i16, show lcnfScalarFap ``UInt64.toUInt16 args = lcUn rdU64 wrU16 UInt64.toUInt16 args from rfl]
  exact width_un_i64 _ _ _ _ (fun a => by simp only [wrU16, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt64_toUInt8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i8) args h = lcnfScalarFap ``UInt64.toUInt8 args := by
  rw [shape_trunc_i64_i8, show lcnfScalarFap ``UInt64.toUInt8 args = lcUn rdU64 wrU8 UInt64.toUInt8 args from rfl]
  exact width_un_i64 _ _ _ _ (fun a => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

theorem agree_UInt32_toUInt8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i32 .i8) args h = lcnfScalarFap ``UInt32.toUInt8 args := by
  rw [shape_trunc_i32_i8, show lcnfScalarFap ``UInt32.toUInt8 args = lcUn rdU32 wrU8 UInt32.toUInt8 args from rfl]
  exact width_un_i32 _ _ _ _ (fun a => by simp only [wrU8, Val.word.injEq, true_and]; prim_bv) args

/-! ## Agreement for every intrinsic accepted by `matchScalarPrimOp?` -/

set_option hygiene false in
/-- One branch of the `matchScalarPrimOp?` if-chain: either `f` is this intrinsic (close with `t`), or
    peel the branch off `hm`. -/
macro "prim_step " n:term " => " t:tacticSeq : tactic => `(tactic| (
  by_cases hc : (f == $n) = true
  · rw [ite_eq_left hc] at hm
    obtain rfl : f = $n := by simpa using hc
    (cases hm)
    ($t)
  rw [ite_eq_right hc] at hm))

/-- **Agreement, value intrinsics.** If ingest maps `f` to a non-comparison primitive (`letOp dst opTy op`),
    then `evalPrimOp op` computes exactly `lcnfScalarFap f`, on every argument list and heap. -/
theorem lcnfScalarFap_agree_val {f : Lean.Name} {op : PrimOp} {opTy : LNIRType}
    (hm : matchScalarPrimOp? f = some (op, opTy)) (hty : opTy ≠ .scalar .i1)
    (args : List Val) (h : Heap) :
    evalPrimOp op args h = lcnfScalarFap f args := by
  simp (config := {maxSteps := 5000000}) only [matchScalarPrimOp?] at hm
  prim_step ``UInt64.add => exact agree_UInt64_add args h
  prim_step ``UInt64.sub => exact agree_UInt64_sub args h
  prim_step ``UInt64.mul => exact agree_UInt64_mul args h
  prim_step ``UInt64.div => exact agree_UInt64_div args h
  prim_step ``UInt64.mod => exact agree_UInt64_mod args h
  prim_step ``UInt64.land => exact agree_UInt64_land args h
  prim_step ``UInt64.lor => exact agree_UInt64_lor args h
  prim_step ``UInt64.xor => exact agree_UInt64_xor args h
  prim_step ``UInt64.shiftLeft => exact agree_UInt64_shiftLeft args h
  prim_step ``UInt64.shiftRight => exact agree_UInt64_shiftRight args h
  prim_step ``UInt64.complement => exact agree_UInt64_complement args h
  prim_step ``UInt64.decEq => exact absurd rfl hty
  prim_step ``UInt64.decLt => exact absurd rfl hty
  prim_step ``UInt64.decLe => exact absurd rfl hty
  prim_step ``UInt32.add => exact agree_UInt32_add args h
  prim_step ``UInt32.sub => exact agree_UInt32_sub args h
  prim_step ``UInt32.mul => exact agree_UInt32_mul args h
  prim_step ``UInt32.div => exact agree_UInt32_div args h
  prim_step ``UInt32.mod => exact agree_UInt32_mod args h
  prim_step ``UInt32.land => exact agree_UInt32_land args h
  prim_step ``UInt32.lor => exact agree_UInt32_lor args h
  prim_step ``UInt32.xor => exact agree_UInt32_xor args h
  prim_step ``UInt32.shiftLeft => exact agree_UInt32_shiftLeft args h
  prim_step ``UInt32.shiftRight => exact agree_UInt32_shiftRight args h
  prim_step ``UInt32.decEq => exact absurd rfl hty
  prim_step ``UInt32.decLt => exact absurd rfl hty
  prim_step ``UInt32.decLe => exact absurd rfl hty
  prim_step ``UInt16.add => exact agree_UInt16_add args h
  prim_step ``UInt16.sub => exact agree_UInt16_sub args h
  prim_step ``UInt16.mul => exact agree_UInt16_mul args h
  prim_step ``UInt16.land => exact agree_UInt16_land args h
  prim_step ``UInt16.lor => exact agree_UInt16_lor args h
  prim_step ``UInt16.xor => exact agree_UInt16_xor args h
  prim_step ``UInt16.decEq => exact absurd rfl hty
  prim_step ``UInt16.decLt => exact absurd rfl hty
  prim_step ``UInt16.decLe => exact absurd rfl hty
  prim_step ``UInt8.add => exact agree_UInt8_add args h
  prim_step ``UInt8.sub => exact agree_UInt8_sub args h
  prim_step ``UInt8.mul => exact agree_UInt8_mul args h
  prim_step ``UInt8.land => exact agree_UInt8_land args h
  prim_step ``UInt8.lor => exact agree_UInt8_lor args h
  prim_step ``UInt8.xor => exact agree_UInt8_xor args h
  prim_step ``UInt8.decEq => exact absurd rfl hty
  prim_step ``UInt8.decLt => exact absurd rfl hty
  prim_step ``UInt8.decLe => exact absurd rfl hty
  prim_step ``USize.add => exact agree_USize_add args h
  prim_step ``USize.sub => exact agree_USize_sub args h
  prim_step ``USize.mul => exact agree_USize_mul args h
  prim_step ``USize.div => exact agree_USize_div args h
  prim_step ``USize.mod => exact agree_USize_mod args h
  prim_step ``USize.land => exact agree_USize_land args h
  prim_step ``USize.lor => exact agree_USize_lor args h
  prim_step ``USize.xor => exact agree_USize_xor args h
  prim_step ``USize.shiftLeft => exact agree_USize_shiftLeft args h
  prim_step ``USize.shiftRight => exact agree_USize_shiftRight args h
  prim_step ``USize.decEq => exact absurd rfl hty
  prim_step ``USize.decLt => exact absurd rfl hty
  prim_step ``USize.decLe => exact absurd rfl hty
  prim_step ``UInt8.toUInt64 => exact agree_UInt8_toUInt64 args h
  prim_step ``UInt16.toUInt64 => exact agree_UInt16_toUInt64 args h
  prim_step ``UInt32.toUInt64 => exact agree_UInt32_toUInt64 args h
  prim_step ``USize.toUInt64 => exact agree_USize_toUInt64 args h
  prim_step ``UInt64.toUSize => exact agree_UInt64_toUSize args h
  prim_step ``UInt64.toUInt32 => exact agree_UInt64_toUInt32 args h
  prim_step ``UInt64.toUInt16 => exact agree_UInt64_toUInt16 args h
  prim_step ``UInt64.toUInt8 => exact agree_UInt64_toUInt8 args h
  prim_step ``UInt32.toUInt8 => exact agree_UInt32_toUInt8 args h
  cases hm

/-- **Agreement, comparison intrinsics.** If ingest maps `f` to a comparison (`opTy = .scalar .i1`, lowered as
    `letOp cmp i1 op args; letOp dst i8 (zext i1 i8) [cmp]`), then that two-step image computes exactly
    `lcnfScalarFap f` (Lean's `Decidable` as a `uint8_t` `0`/`1`), on every argument list and heap. -/
theorem lcnfScalarFap_agree_cmp {f : Lean.Name} {op : PrimOp} {opTy : LNIRType}
    (hm : matchScalarPrimOp? f = some (op, opTy)) (hty : opTy = .scalar .i1)
    (args : List Val) (h : Heap) :
    (evalPrimOp op args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h) = lcnfScalarFap f args := by
  simp (config := {maxSteps := 5000000}) only [matchScalarPrimOp?] at hm
  prim_step ``UInt64.add => cases hty
  prim_step ``UInt64.sub => cases hty
  prim_step ``UInt64.mul => cases hty
  prim_step ``UInt64.div => cases hty
  prim_step ``UInt64.mod => cases hty
  prim_step ``UInt64.land => cases hty
  prim_step ``UInt64.lor => cases hty
  prim_step ``UInt64.xor => cases hty
  prim_step ``UInt64.shiftLeft => cases hty
  prim_step ``UInt64.shiftRight => cases hty
  prim_step ``UInt64.complement => cases hty
  prim_step ``UInt64.decEq => exact agree_UInt64_decEq args h
  prim_step ``UInt64.decLt => exact agree_UInt64_decLt args h
  prim_step ``UInt64.decLe => exact agree_UInt64_decLe args h
  prim_step ``UInt32.add => cases hty
  prim_step ``UInt32.sub => cases hty
  prim_step ``UInt32.mul => cases hty
  prim_step ``UInt32.div => cases hty
  prim_step ``UInt32.mod => cases hty
  prim_step ``UInt32.land => cases hty
  prim_step ``UInt32.lor => cases hty
  prim_step ``UInt32.xor => cases hty
  prim_step ``UInt32.shiftLeft => cases hty
  prim_step ``UInt32.shiftRight => cases hty
  prim_step ``UInt32.decEq => exact agree_UInt32_decEq args h
  prim_step ``UInt32.decLt => exact agree_UInt32_decLt args h
  prim_step ``UInt32.decLe => exact agree_UInt32_decLe args h
  prim_step ``UInt16.add => cases hty
  prim_step ``UInt16.sub => cases hty
  prim_step ``UInt16.mul => cases hty
  prim_step ``UInt16.land => cases hty
  prim_step ``UInt16.lor => cases hty
  prim_step ``UInt16.xor => cases hty
  prim_step ``UInt16.decEq => exact agree_UInt16_decEq args h
  prim_step ``UInt16.decLt => exact agree_UInt16_decLt args h
  prim_step ``UInt16.decLe => exact agree_UInt16_decLe args h
  prim_step ``UInt8.add => cases hty
  prim_step ``UInt8.sub => cases hty
  prim_step ``UInt8.mul => cases hty
  prim_step ``UInt8.land => cases hty
  prim_step ``UInt8.lor => cases hty
  prim_step ``UInt8.xor => cases hty
  prim_step ``UInt8.decEq => exact agree_UInt8_decEq args h
  prim_step ``UInt8.decLt => exact agree_UInt8_decLt args h
  prim_step ``UInt8.decLe => exact agree_UInt8_decLe args h
  prim_step ``USize.add => cases hty
  prim_step ``USize.sub => cases hty
  prim_step ``USize.mul => cases hty
  prim_step ``USize.div => cases hty
  prim_step ``USize.mod => cases hty
  prim_step ``USize.land => cases hty
  prim_step ``USize.lor => cases hty
  prim_step ``USize.xor => cases hty
  prim_step ``USize.shiftLeft => cases hty
  prim_step ``USize.shiftRight => cases hty
  prim_step ``USize.decEq => exact agree_USize_decEq args h
  prim_step ``USize.decLt => exact agree_USize_decLt args h
  prim_step ``USize.decLe => exact agree_USize_decLe args h
  prim_step ``UInt8.toUInt64 => cases hty
  prim_step ``UInt16.toUInt64 => cases hty
  prim_step ``UInt32.toUInt64 => cases hty
  prim_step ``USize.toUInt64 => cases hty
  prim_step ``UInt64.toUSize => cases hty
  prim_step ``UInt64.toUInt32 => cases hty
  prim_step ``UInt64.toUInt16 => cases hty
  prim_step ``UInt64.toUInt8 => cases hty
  prim_step ``UInt32.toUInt8 => cases hty
  cases hm

/-! ## Non-intrinsics: the two name tables coincide -/

set_option hygiene false in
/-- One branch of both if-chains (same order in `matchScalarPrimOp?` and `lcnfScalarFap`). -/
macro "prim_none_step " n:term : tactic => `(tactic| (
  by_cases hc : (f == $n) = true
  · rw [ite_eq_left hc] at hm
    cases hm
  rw [ite_eq_right hc] at hm
  rw [ite_eq_right hc]))

/-- If ingest does not recognise `f` as a scalar intrinsic (so it lowers `fap f` as a call), then the
    LCNF semantics does not treat it as one either: `lcnfScalarFap f` is stuck on every argument list. -/
theorem lcnfScalarFap_none_of_match_none {f : Lean.Name} (hm : matchScalarPrimOp? f = none)
    (args : List Val) : lcnfScalarFap f args = none := by
  simp (config := {maxSteps := 5000000}) only [matchScalarPrimOp?] at hm
  unfold lcnfScalarFap
  prim_none_step ``UInt64.add
  prim_none_step ``UInt64.sub
  prim_none_step ``UInt64.mul
  prim_none_step ``UInt64.div
  prim_none_step ``UInt64.mod
  prim_none_step ``UInt64.land
  prim_none_step ``UInt64.lor
  prim_none_step ``UInt64.xor
  prim_none_step ``UInt64.shiftLeft
  prim_none_step ``UInt64.shiftRight
  prim_none_step ``UInt64.complement
  prim_none_step ``UInt64.decEq
  prim_none_step ``UInt64.decLt
  prim_none_step ``UInt64.decLe
  prim_none_step ``UInt32.add
  prim_none_step ``UInt32.sub
  prim_none_step ``UInt32.mul
  prim_none_step ``UInt32.div
  prim_none_step ``UInt32.mod
  prim_none_step ``UInt32.land
  prim_none_step ``UInt32.lor
  prim_none_step ``UInt32.xor
  prim_none_step ``UInt32.shiftLeft
  prim_none_step ``UInt32.shiftRight
  prim_none_step ``UInt32.decEq
  prim_none_step ``UInt32.decLt
  prim_none_step ``UInt32.decLe
  prim_none_step ``UInt16.add
  prim_none_step ``UInt16.sub
  prim_none_step ``UInt16.mul
  prim_none_step ``UInt16.land
  prim_none_step ``UInt16.lor
  prim_none_step ``UInt16.xor
  prim_none_step ``UInt16.decEq
  prim_none_step ``UInt16.decLt
  prim_none_step ``UInt16.decLe
  prim_none_step ``UInt8.add
  prim_none_step ``UInt8.sub
  prim_none_step ``UInt8.mul
  prim_none_step ``UInt8.land
  prim_none_step ``UInt8.lor
  prim_none_step ``UInt8.xor
  prim_none_step ``UInt8.decEq
  prim_none_step ``UInt8.decLt
  prim_none_step ``UInt8.decLe
  prim_none_step ``USize.add
  prim_none_step ``USize.sub
  prim_none_step ``USize.mul
  prim_none_step ``USize.div
  prim_none_step ``USize.mod
  prim_none_step ``USize.land
  prim_none_step ``USize.lor
  prim_none_step ``USize.xor
  prim_none_step ``USize.shiftLeft
  prim_none_step ``USize.shiftRight
  prim_none_step ``USize.decEq
  prim_none_step ``USize.decLt
  prim_none_step ``USize.decLe
  prim_none_step ``UInt8.toUInt64
  prim_none_step ``UInt16.toUInt64
  prim_none_step ``UInt32.toUInt64
  prim_none_step ``USize.toUInt64
  prim_none_step ``UInt64.toUSize
  prim_none_step ``UInt64.toUInt32
  prim_none_step ``UInt64.toUInt16
  prim_none_step ``UInt64.toUInt8
  prim_none_step ``UInt32.toUInt8

/-! ## Positive witness and refuted mutants -/

/-- The hypothesis is reachable: ingest maps `UInt64.sub` to `.sub .i64`, and the agreement then
    yields the wrapped LCNF result `5 - 7 = 2^64 - 2`. -/
theorem agree_witness_u64_sub :
    matchScalarPrimOp? ``UInt64.sub = some (.sub .i64, .scalar .i64) ∧
    evalPrimOp (.sub .i64) [.word .i64 5#64, .word .i64 7#64] {}
      = lcnfScalarFap ``UInt64.sub [.word .i64 5#64, .word .i64 7#64] ∧
    lcnfScalarFap ``UInt64.sub [.word .i64 5#64, .word .i64 7#64] = some (.word .i64 (-2#64)) :=
  ⟨rfl, agree_UInt64_sub _ _, by decide⟩

/-- The comparison route is reachable: `UInt32.decLt 3 4` lowers to `ult` + `zext i1 i8` and gives `1`. -/
theorem agree_witness_u32_decLt :
    matchScalarPrimOp? ``UInt32.decLt = some (.ult .i32, .scalar .i1) ∧
    (evalPrimOp (.ult .i32) [.word .i32 3#64, .word .i32 4#64] {}).bind
        (fun c => evalPrimOp (.zext .i1 .i8) [c] {}) = some (.word .i8 1#64) := by
  refine ⟨rfl, ?_⟩
  rw [lcnfScalarFap_agree_cmp (f := ``UInt32.decLt) rfl rfl]
  decide

/-- Mutant: an ingest table mapping `UInt64.sub` to `.add .i64` would break agreement. -/
theorem agree_mutant_sub_as_add :
    ¬ ∀ (args : List Val) (h : Heap), evalPrimOp (.add .i64) args h = lcnfScalarFap ``UInt64.sub args := by
  intro hall
  have := hall [.word .i64 5#64, .word .i64 7#64] {}
  revert this; decide

/-- Mutant: an ingest table mapping `UInt64.decLt` to `ule` would break agreement (at `a = b`). -/
theorem agree_mutant_lt_as_le :
    ¬ ∀ (args : List Val) (h : Heap),
      (evalPrimOp (.ule .i64) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
        = lcnfScalarFap ``UInt64.decLt args := by
  intro hall
  have := hall [.word .i64 3#64, .word .i64 3#64] {}
  revert this; decide

/-- Mutant: truncating `UInt64.toUInt8` to 16 bits instead of 8 would break agreement. -/
theorem agree_mutant_trunc_width :
    ¬ ∀ (args : List Val) (h : Heap),
      evalPrimOp (.trunc .i64 .i16) args h = lcnfScalarFap ``UInt64.toUInt8 args := by
  intro hall
  have := hall [.word .i64 0x1FF#64] {}
  revert this; decide

/-- The non-intrinsic hypothesis is reachable: `Nat.add` is a runtime call for ingest and stuck for
    `lcnfScalarFap`. -/
theorem agree_witness_nonintrinsic :
    matchScalarPrimOp? ``Nat.add = none ∧
    lcnfScalarFap ``Nat.add [.word .i64 1#64, .word .i64 2#64] = none :=
  ⟨rfl, lcnfScalarFap_none_of_match_none rfl _⟩

end LeanNative.Proofs.Ingest.PrimAgree
