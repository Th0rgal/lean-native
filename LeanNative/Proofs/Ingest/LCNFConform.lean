import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.Ingest.LCNFProgFrag
import LeanNative.Proofs.Lowering.ObjInv
import LeanNative.Proofs.Ingest.IngestSimPrim
import LeanNative.Proofs.Ingest.IngestUnfoldInputs

/-!
# Track C (stream C1): value conformity of `LCNFEval` (`LeanNative.Proofs.Ingest.LCNFConform`)

`LCNFEval` is untyped, while ingest lowers by declared types. `declTyped` checks the classes statically;
this file proves they are the *runtime* classes:

* `ValConf cls v`: an object-class value is `.imm`/`.ptr`, a `word s` value is `.word s _`, a world token is anything;
* `EnvConf ρ Γ`: every variable of the class environment `Γ` holds a conforming value;
* `HeapConf h`: every object field of every cell is `.imm`/`.ptr` (so `oproj` yields an object).

`conform_main`: under `ProgInFragment prog callees`, a conforming entry (`EnvConf`, `HeapConf`) keeps conforming
along every `LCNFEval` derivation: the outcome `(v, h')` of a declaration body satisfies `ValConf r v ∧ HeapConf h'`
for its declared return class `r`. The one assumption is `ExtResultsConform`, the FFI trust boundary: extern
results have the class of the table's declared return type and extern calls keep `HeapConf`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open Lean.Compiler.LCNF (Code Decl Alt Param LetValue Arg)
open LeanNative.IR LeanNative.IR.LCNFIngest
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure

local instance : ReflBEq FVarId := ⟨irel_fvarId_beq_self _⟩
local instance : LawfulBEq FVarId := { eq_of_beq := irel_fvarId_eq_of_beq }
local instance : DecidableEq FVarId := fun a b => decidable_of_iff (a == b) beq_iff_eq

def isObjVal : Val → Bool
  | .imm _ => true
  | .ptr _ => true
  | _ => false

/-- Clamping is idempotent. -/
theorem clamp_idem (s : ScalarTy) (b : BitVec 64) : s.clamp (s.clamp b) = s.clamp b := by
  unfold ScalarTy.clamp; rw [BitVec.and_assoc, BitVec.and_self]

theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by
  unfold ScalarTy.clamp; exact BitVec.zero_and

/-- A word below `2 ^ bits` is its own clamp. -/
theorem clamp_of_lt (s : ScalarTy) (b : BitVec 64) (h : b.toNat < 2 ^ s.bits) : s.clamp b = b := by
  apply BitVec.eq_of_toNat_eq
  have hm : s.mask64.toNat = 2 ^ s.bits - 1 := by cases s <;> decide
  simp only [ScalarTy.clamp, BitVec.toNat_and, hm]
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt h

theorem clamp_i64 (b : BitVec 64) : ScalarTy.i64.clamp b = b :=
  clamp_of_lt _ _ (by simpa [ScalarTy.bits] using b.isLt)

theorem clamp_usize (b : BitVec 64) : ScalarTy.usize.clamp b = b :=
  clamp_of_lt _ _ (by simpa [ScalarTy.bits] using b.isLt)

theorem clamp_setWidth8 (x : BitVec 8) : ScalarTy.i8.clamp (x.setWidth 64) = x.setWidth 64 := by
  apply clamp_of_lt
  have := x.isLt
  simp only [BitVec.toNat_setWidth, ScalarTy.bits]
  omega

theorem clamp_setWidth16 (x : BitVec 16) : ScalarTy.i16.clamp (x.setWidth 64) = x.setWidth 64 := by
  apply clamp_of_lt
  have := x.isLt
  simp only [BitVec.toNat_setWidth, ScalarTy.bits]
  omega

theorem clamp_setWidth32 (x : BitVec 32) : ScalarTy.i32.clamp (x.setWidth 64) = x.setWidth 64 := by
  apply clamp_of_lt
  have := x.isLt
  simp only [BitVec.toNat_setWidth, ScalarTy.bits]
  omega

theorem clamp_ofNat_lt (s : ScalarTy) (n : Nat) (h : n < 2 ^ s.bits) :
    s.clamp (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply clamp_of_lt
  have : 2 ^ s.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by cases s <;> decide)
  simp only [BitVec.toNat_ofNat]
  omega

/-- Runtime conformity of a value to a class: C4's `valClsB` (canonical words, `lean_box`/pointer for
    objects, the world token `.unit` for `void`). -/
def ValConf (c : TCls) (v : Val) : Prop := valClsB v c = true

/-- Conformity of an *argument* to a parameter class: a `void` parameter is bound to `.unit` by `bindL?`
    whatever is passed, so it is unconstrained. -/
def ArgConf : TCls → Val → Prop
  | .void, _ => True
  | c, v => ValConf c v

theorem ArgConf.of_val {c v} (h : ValConf c v) : ArgConf c v := by
  cases c <;> first | trivial | exact h

theorem isObj_iff (v : Val) : isObjVal v = true ↔ ValConf .obj v := by
  cases v <;> simp [isObjVal, ValConf, valClsB]

theorem valConf_word {s b} (h : b = s.clamp b) : ValConf (.word s) (.word s b) := by
  show (s == s && b == s.clamp b) = true
  rw [beq_self_eq_true, Bool.true_and]
  exact beq_iff_eq.2 h

theorem valConf_canon {s : ScalarTy} {b : BitVec 64} (h : s.clamp b = b) : ValConf (.word s) (.word s b) :=
  valConf_word h.symm

def ValsConf : List TCls → List Val → Prop
  | [], [] => True
  | c :: cs, v :: vs => ArgConf c v ∧ ValsConf cs vs
  | _, _ => False

/-- Every variable of `Γ` holds a value of its class (the first binding of `Γ` is the live one, as in `LEnv`). -/
def EnvConf (ρ : LEnv) (Γ : TEnv) : Prop :=
  ∀ x c, Γ.cls x = some c → ∃ v, ρ.lookup? x = some v ∧ ValConf c v

/-- Every object field of every cell is `lean_box`-ed or a pointer. -/
def HeapConf (h : Heap) : Prop :=
  ∀ p ∈ h.cells, ∀ v ∈ p.2.objs, isObjVal v = true

/-! ## `HeapConf` is preserved by the heap operations -/

theorem HeapConf.lookup {h : Heap} (hc : HeapConf h) {a o} (hl : h.lookup? a = some o) :
    ∀ v ∈ o.objs, isObjVal v = true := by
  unfold Heap.lookup? at hl
  cases hf : h.cells.find? (·.1 == a) with
  | none => simp [hf] at hl
  | some p =>
    obtain ⟨a', o'⟩ := p
    simp only [hf] at hl
    split at hl
    · cases hl; exact hc _ (List.mem_of_find?_eq_some hf)
    · simp at hl

theorem HeapConf.writeCell {h : Heap} (hc : HeapConf h) (a : Addr) {o : HeapObj}
    (ho : ∀ v ∈ o.objs, isObjVal v = true) : HeapConf (h.writeCell a o) := by
  intro p hp v hv
  simp only [Heap.writeCell, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hp, -⟩
  · exact ho v hv
  · exact hc p hp v hv

theorem HeapConf.eraseCell {h : Heap} (hc : HeapConf h) (a : Addr) : HeapConf (h.eraseCell a) := by
  intro p hp v hv
  simp only [Heap.eraseCell, List.mem_filter] at hp
  exact hc p hp.1 v hv

theorem HeapConf.alloc {h h' : Heap} {tag objs sc v} (hc : HeapConf h)
    (ho : ∀ v ∈ objs, isObjVal v = true) (hA : heapAlloc h tag objs sc = some (v, h')) : HeapConf h' := by
  unfold heapAlloc at hA
  split at hA
  · simp at hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    exact (hc.writeCell _ (o := { rc := 1, tag := tag, objs := objs, scalars := sc }) ho)

theorem HeapConf.rcInc {h h' : Heap} {v n} (hc : HeapConf h) (hI : heapRcInc h v n = some h') :
    HeapConf h' := by
  unfold heapRcInc at hI
  split at hI
  · split at hI
    · cases hI; exact hc
    · simp at hI
  · cases v with
    | word => cases hI; exact hc
    | imm => cases hI; exact hc
    | unit => cases hI; exact hc
    | ptr a =>
      simp only at hI
      cases hl : h.lookup? a with
      | none => simp [hl] at hI
      | some o =>
        simp only [hl, Option.some.injEq] at hI
        subst hI
        exact hc.writeCell a (fun v hv => hc.lookup hl v hv)

theorem HeapConf.rcDec {h h' : Heap} {v n} (hc : HeapConf h) (hD : heapRcDec h v n = some h') :
    HeapConf h' := by
  have key := LeanNative.Proofs.Lowering.ObjRel.heapRcDec_preservesW HeapConf
    (fun h b o k hl _ hp => hp.writeCell b (fun v hv => hp.lookup hl v hv))
    (fun h b o _ hp => hp.eraseCell b) h.cells.length
  exact key.1 h v n h' hD hc

theorem HeapConf.release (a : Addr) : ∀ (n : Nat) {h h' : Heap}, HeapConf h →
    releaseFields h a n = some h' → HeapConf h'
  | 0, h, h', hc, H => by simp only [releaseFields, Option.some.injEq] at H; subst H; exact hc
  | i + 1, h, h', hc, H => by
    simp only [releaseFields, bind, Option.bind_eq_some_iff] at H
    obtain ⟨h1, hr, o, hl1, v, hv, h2, hd, o2, hl2, hE⟩ := H
    have hc1 := HeapConf.release a i hc hr
    have hc2 := hc1.rcDec hd
    cases hE
    refine hc2.writeCell a (fun x hx => ?_)
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hc2.lookup hl2 x hx
    · rfl

theorem HeapConf.reuseInPlace {h h' : Heap} {a c u objs} (hc : HeapConf h)
    (ho : ∀ v ∈ objs, isObjVal v = true) (H : reuseInPlace h a c u objs = some h') : HeapConf h' := by
  simp only [LeanNative.Semantics.LCNFImpure.reuseInPlace, bind, Option.bind_eq_some_iff] at H
  obtain ⟨o, hl, H⟩ := H
  split at H
  · cases H; exact hc.writeCell a ho
  · simp at H

theorem HeapConf.objSet {h h' : Heap} {a i v} (hc : HeapConf h) (hv : isObjVal v = true)
    (H : Wave1Specs.heapObjSet h a i v = some h') : HeapConf h' := by
  unfold Wave1Specs.heapObjSet at H
  cases hl : h.lookup? a with
  | none => simp [hl] at H
  | some o =>
    simp only [hl] at H
    split at H
    · split at H
      · split at H
        · cases H
          refine hc.writeCell a (fun x hx => ?_)
          rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · exact hc.lookup hl x hx
          · exact hv
        · simp at H
      · simp at H
    · simp at H

theorem HeapConf.scalarSet {h h' : Heap} {a j ty bv} (hc : HeapConf h)
    (H : Wave1Specs.heapScalarSet h a j ty bv = some h') : HeapConf h' := by
  unfold Wave1Specs.heapScalarSet at H
  cases hl : h.lookup? a with
  | none => simp [hl] at H
  | some o =>
    simp only [hl] at H
    split at H
    · split at H
      · split at H
        · cases H; exact hc.writeCell a (fun x hx => hc.lookup hl x hx)
        · simp at H
      · simp at H
    · simp at H

theorem HeapConf.writeLcnfScalar {h h' : Heap} {a off s bv} (hc : HeapConf h)
    (H : writeLcnfScalar? h a off s bv = some h') : HeapConf h' := by
  simp only [writeLcnfScalar?, bind, Option.bind_eq_some_iff] at H
  obtain ⟨o, hl, H⟩ := H
  split at H
  · cases H
  · split at H
    · cases H
    · split at H
      · rw [Option.bind_eq_some_iff] at H
        obtain ⟨sc', -, he⟩ := H
        cases he
        exact hc.writeCell a (fun x hx => hc.lookup hl x hx)
      · rw [Option.bind_eq_some_iff] at H
        obtain ⟨j, -, hs⟩ := H
        exact hc.scalarSet hs

theorem HeapConf.tagSet {h h' : Heap} {a t} (hc : HeapConf h)
    (H : Wave1Specs.heapTagSet h a t = some h') : HeapConf h' := by
  unfold Wave1Specs.heapTagSet at H
  cases hl : h.lookup? a with
  | none => simp [hl] at H
  | some o =>
    simp only [hl] at H
    split at H
    · cases H; exact hc.writeCell a (fun x hx => hc.lookup hl x hx)
    · simp at H

/-! ## Scalar intrinsics return the class `primCls?` -/

theorem lcBin_some {α β : Type} {rd : Val → Option α} {wr : β → Val} {g : α → α → β} {args v}
    (h : lcBin rd wr g args = some v) : ∃ y, v = wr y := by
  unfold lcBin at h
  split at h <;> try simp at h
  split at h <;> simp_all
  exact ⟨_, h.symm⟩

theorem lcUn_some {α β : Type} {rd : Val → Option α} {wr : β → Val} {g : α → β} {args v}
    (h : lcUn rd wr g args = some v) : ∃ y, v = wr y := by
  unfold lcUn at h
  split at h <;> try simp at h
  split at h <;> simp_all
  exact ⟨_, h.symm⟩

set_option hygiene false in
macro "cls_step " n:term : tactic => `(tactic| (
  by_cases hc : (f == $n) = true
  · rw [ite_eq_left hc] at h
    obtain rfl : f = $n := by simpa using hc
    first
    | (obtain ⟨y, rfl⟩ := lcBin_some h; exact ⟨_, _, rfl, by first | exact clamp_setWidth8 _ | exact clamp_setWidth16 _ | exact clamp_setWidth32 _ | exact clamp_i64 _ | exact clamp_usize _, by decide⟩)
    | (obtain ⟨y, rfl⟩ := lcUn_some h; exact ⟨_, _, rfl, by first | exact clamp_setWidth8 _ | exact clamp_setWidth16 _ | exact clamp_setWidth32 _ | exact clamp_i64 _ | exact clamp_usize _, by decide⟩)
  rw [ite_eq_right hc] at h))

/-- A scalar intrinsic returns a word of the class `primCls?` gives. -/
theorem lcnfScalarFap_class {f : Lean.Name} {vs : List Val} {v : Val}
    (h : lcnfScalarFap f vs = some v) : ∃ s b, v = .word s b ∧ s.clamp b = b ∧ primCls? f = some (.word s) := by
  unfold lcnfScalarFap at h
  cls_step ``UInt64.add
  cls_step ``UInt64.sub
  cls_step ``UInt64.mul
  cls_step ``UInt64.div
  cls_step ``UInt64.mod
  cls_step ``UInt64.land
  cls_step ``UInt64.lor
  cls_step ``UInt64.xor
  cls_step ``UInt64.shiftLeft
  cls_step ``UInt64.shiftRight
  cls_step ``UInt64.complement
  cls_step ``UInt64.decEq
  cls_step ``UInt64.decLt
  cls_step ``UInt64.decLe
  cls_step ``UInt32.add
  cls_step ``UInt32.sub
  cls_step ``UInt32.mul
  cls_step ``UInt32.div
  cls_step ``UInt32.mod
  cls_step ``UInt32.land
  cls_step ``UInt32.lor
  cls_step ``UInt32.xor
  cls_step ``UInt32.shiftLeft
  cls_step ``UInt32.shiftRight
  cls_step ``UInt32.decEq
  cls_step ``UInt32.decLt
  cls_step ``UInt32.decLe
  cls_step ``UInt16.add
  cls_step ``UInt16.sub
  cls_step ``UInt16.mul
  cls_step ``UInt16.land
  cls_step ``UInt16.lor
  cls_step ``UInt16.xor
  cls_step ``UInt16.decEq
  cls_step ``UInt16.decLt
  cls_step ``UInt16.decLe
  cls_step ``UInt8.add
  cls_step ``UInt8.sub
  cls_step ``UInt8.mul
  cls_step ``UInt8.land
  cls_step ``UInt8.lor
  cls_step ``UInt8.xor
  cls_step ``UInt8.decEq
  cls_step ``UInt8.decLt
  cls_step ``UInt8.decLe
  cls_step ``USize.add
  cls_step ``USize.sub
  cls_step ``USize.mul
  cls_step ``USize.div
  cls_step ``USize.mod
  cls_step ``USize.land
  cls_step ``USize.lor
  cls_step ``USize.xor
  cls_step ``USize.shiftLeft
  cls_step ``USize.shiftRight
  cls_step ``USize.decEq
  cls_step ``USize.decLt
  cls_step ``USize.decLe
  cls_step ``UInt8.toUInt64
  cls_step ``UInt16.toUInt64
  cls_step ``UInt32.toUInt64
  cls_step ``USize.toUInt64
  cls_step ``UInt64.toUSize
  cls_step ``UInt64.toUInt32
  cls_step ``UInt64.toUInt16
  cls_step ``UInt64.toUInt8
  cls_step ``UInt32.toUInt8
  cases h


/-! ## Environments and arguments -/

theorem find_filter_ne (x y : FVarId) (hxy : (x == y) = false) :
    ∀ (ρ : LEnv), (ρ.filter (·.1 != x)).find? (·.1 == y) = ρ.find? (·.1 == y)
  | [] => rfl
  | (z, w) :: ρ => by
    by_cases hz : (z == x) = true
    · have hzx := irel_fvarId_eq_of_beq hz
      subst hzx
      have : (z == y) = false := hxy
      simp [List.filter_cons, List.find?_cons, hz, this, find_filter_ne z y hxy ρ]
    · have hz' : (z != x) = true := by simpa using hz
      simp only [List.filter_cons, hz', ite_true, List.find?_cons]
      rw [find_filter_ne x y hxy ρ]

theorem lookup_bind (ρ : LEnv) (x y : FVarId) (v : Val) :
    (ρ.bind x v).lookup? y = if x = y then some v else ρ.lookup? y := by
  by_cases hxy : x = y
  · subst hxy; simp [LEnv.bind, LEnv.lookup?]
  · have hb : (x == y) = false := by simpa using hxy
    simp only [LEnv.bind, LEnv.lookup?, hxy, ite_false, List.find?_cons, hb]
    rw [find_filter_ne x y hb]

theorem cls_cons (Γ : TEnv) (x y : FVarId) (c : TCls) :
    TEnv.cls ((x, c) :: Γ) y = if x = y then some c else TEnv.cls Γ y := by
  by_cases hxy : x = y
  · subst hxy; simp [TEnv.cls]
  · simp [TEnv.cls, hxy, List.find?_cons]

theorem EnvConf.bind {ρ : LEnv} {Γ : TEnv} (hE : EnvConf ρ Γ) (x : FVarId) {c : TCls} {v : Val}
    (hv : ValConf c v) : EnvConf (ρ.bind x v) ((x, c) :: Γ) := by
  intro y d hd
  rw [cls_cons] at hd
  rw [lookup_bind]
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hd ⊢; subst hd; exact ⟨v, rfl, hv⟩
  · simp only [hxy, ite_false] at hd ⊢; exact hE y d hd

theorem argVal_conf {ρ : LEnv} {Γ : TEnv} (hE : EnvConf ρ Γ) {a : Arg .impure} {v c}
    (hv : argVal ρ a = some v) (hc : argCls Γ a = some c) : ValConf c v := by
  cases a with
  | erased => simp only [argVal, argCls, Option.some.injEq] at hv hc; subst hv; subst hc; rfl
  | fvar x =>
    obtain ⟨w, hw, hcw⟩ := hE x c hc
    simp only [argVal] at hv
    rw [hw] at hv; cases hv; exact hcw
  | type e hh => simp [argCls] at hc

theorem argsObj_conf {ρ : LEnv} {Γ : TEnv} (hE : EnvConf ρ Γ) {args : Array (Arg .impure)} {vs}
    (ha : argsObj Γ args = true) (hv : argVals ρ args = some vs) : ∀ v ∈ vs, isObjVal v = true := by
  unfold argsObj at ha
  unfold argVals at hv
  rw [List.all_eq_true] at ha
  generalize args.toList = as at ha hv
  induction as generalizing vs with
  | nil => simp at hv; subst hv; intro v hv; simp at hv
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨w, hw, ws, hws, rfl⟩ := hv
    intro v hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · have := ha a (List.mem_cons_self ..)
      simp only [beq_iff_eq] at this
      exact (isObj_iff _).2 (argVal_conf hE hw this)
    · exact ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hws v hmem

theorem argsCls_conf {ρ : LEnv} {Γ : TEnv} (hE : EnvConf ρ Γ) :
    ∀ (as : List (Arg .impure)) {cs vs}, as.mapM (argCls Γ) = some cs → as.mapM (argVal ρ) = some vs →
      ValsConf cs vs
  | [], cs, vs, hc, hv => by
    simp at hc hv; subst hc; subst hv; trivial
  | a :: as, cs, vs, hc, hv => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hc hv
    obtain ⟨c, hca, cs', hcs, rfl⟩ := hc
    obtain ⟨w, hw, ws, hws, rfl⟩ := hv
    exact ⟨ArgConf.of_val (argVal_conf hE hw hca), argsCls_conf hE as hcs hws⟩

theorem argsFit_conf {ρ : LEnv} {Γ : TEnv} (hE : EnvConf ρ Γ) :
    ∀ (as : List (Arg .impure)) {cs vs}, argsFit (as.map (argCls Γ)) cs = true →
      as.mapM (argVal ρ) = some vs → ValsConf cs vs
  | [], cs, vs, hc, hv => by
    cases cs with
    | nil => simp at hv; subst hv; trivial
    | cons c cs => simp [argsFit] at hc
  | a :: as, cs, vs, hc, hv => by
    cases cs with
    | nil => simp [argsFit] at hc
    | cons c cs =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨w, hw, ws, hws, rfl⟩ := hv
      simp only [List.map_cons] at hc
      cases hac : argCls Γ a with
      | none => simp [argsFit, hac] at hc
      | some ca =>
        simp only [argsFit, hac, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        refine ⟨?_, argsFit_conf hE as hc.2 hws⟩
        rcases hc.1.2 with rfl | rfl
        · trivial
        · exact ArgConf.of_val (argVal_conf hE hw hac)

/-! ## Classes of declared types, parameters, alternatives -/

theorem tclsOf_void {ty : Lean.Expr} (h : isVoidType ty = true) : tclsOf? ty = some .void := by
  cases ty with
  | const n ls =>
    have hn : n = ``lcVoid := by simpa [isVoidType] using h
    subst hn
    simp [tclsOf?, scalarOfType?, isVoidType]
  | _ => simp [isVoidType] at h

theorem tclsOf_isVoid {ty : Lean.Expr} (h : tclsOf? ty = some .void) : isVoidType ty = true := by
  cases ty with
  | const n ls =>
    simp only [tclsOf?] at h
    split at h
    · simp at h
    · cases hs : scalarOfType? (Lean.Expr.const n ls) with
      | none =>
        simp only [hs] at h
        split at h
        · assumption
        · simp at h
      | some s => simp [hs] at h
  | _ =>
    simp only [tclsOf?] at h
    repeat' split at h
    all_goals simp_all

theorem tclsOf_word {ty : Lean.Expr} {s : ScalarTy} (h : tclsOf? ty = some (.word s)) :
    scalarOfType? ty = some s := by
  cases ty with
  | const n ls =>
    simp only [tclsOf?] at h
    split at h
    · simp at h
    · cases hs : scalarOfType? (Lean.Expr.const n ls) with
      | none =>
        simp only [hs] at h
        split at h <;> simp at h
      | some s' => simp only [hs, Option.some.injEq, TCls.word.injEq] at h; rw [h]
  | _ =>
    simp only [tclsOf?] at h
    repeat' split at h
    all_goals simp_all

theorem paramCls_cons {p : Param .impure} {ps cs} (h : paramCls? (p :: ps) = some cs) :
    ∃ c cs', tclsOf? p.type = some c ∧ paramCls? ps = some cs' ∧ cs = c :: cs' := by
  simp only [paramCls?, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨c, hc, cs', hcs, rfl⟩ := h
  exact ⟨c, cs', hc, hcs, rfl⟩

theorem bindL_conf : ∀ (ps : List (Param .impure)) {cs vs ρ0 Γ0 ρ'},
    paramCls? ps = some cs → ValsConf cs vs → bindL? ps vs ρ0 = some ρ' → EnvConf ρ0 Γ0 →
    EnvConf ρ' (bindCls ps cs Γ0)
  | [], cs, vs, ρ0, Γ0, ρ', hp, hv, hb, hE => by
    simp only [paramCls?, List.mapM_nil, pure, Option.some.injEq] at hp
    subst hp
    cases vs with
    | nil => simp only [bindL?, Option.some.injEq] at hb; subst hb; exact hE
    | cons => exact hv.elim
  | p :: ps, cs, vs, ρ0, Γ0, ρ', hp, hv, hb, hE => by
    obtain ⟨c, cs', hc, hcs, rfl⟩ := paramCls_cons hp
    cases vs with
    | nil => exact hv.elim
    | cons v vs' =>
      obtain ⟨hv1, hv2⟩ := hv
      simp only [bindL?] at hb
      have hvc : ValConf c (if isVoidType p.type then Val.unit else v) := by
        by_cases hvd : isVoidType p.type = true
        · rw [if_pos hvd]
          have := tclsOf_void hvd
          rw [hc] at this; cases this; rfl
        · rw [if_neg hvd]
          cases c with
          | void => exact absurd (tclsOf_isVoid hc) hvd
          | obj => exact hv1
          | word s => exact hv1
      have := bindL_conf ps hcs hv2 hb (hE.bind p.fvarId hvc)
      simpa [bindCls] using this

theorem findCtorAlt_mem {t : Nat} : ∀ {alts : List (Alt .impure)} {body : Code .impure},
    findCtorAlt t alts = some body → ∃ alt ∈ alts, alt.getCode = body
  | [], _, h => by simp [findCtorAlt] at h
  | a :: as, body, h => by
    cases a with
    | ctorAlt i k ps =>
      simp only [findCtorAlt] at h
      split at h
      · cases h; exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨alt, hm, he⟩ := findCtorAlt_mem h
        exact ⟨alt, List.mem_cons_of_mem _ hm, he⟩
    | default k =>
      simp only [findCtorAlt] at h
      obtain ⟨alt, hm, he⟩ := findCtorAlt_mem h
      exact ⟨alt, List.mem_cons_of_mem _ hm, he⟩
    | alt n ps c hh => exact absurd hh (by decide)

theorem findDefault_mem : ∀ {alts : List (Alt .impure)} {body : Code .impure},
    findDefault alts = some body → ∃ alt ∈ alts, alt.getCode = body
  | [], _, h => by simp [findDefault] at h
  | a :: as, body, h => by
    cases a with
    | default k => simp only [findDefault, Option.some.injEq] at h; subst h; exact ⟨_, List.mem_cons_self .., rfl⟩
    | ctorAlt i k ps =>
      simp only [findDefault] at h
      obtain ⟨alt, hm, he⟩ := findDefault_mem h
      exact ⟨alt, List.mem_cons_of_mem _ hm, he⟩
    | alt n ps c hh => exact absurd hh (by decide)

theorem selectAlt_mem {t : Nat} {alts : List (Alt .impure)} {body : Code .impure}
    (h : selectAlt t alts = some body) : ∃ alt ∈ alts, alt.getCode = body := by
  unfold selectAlt at h
  cases hf : findCtorAlt t alts with
  | some k => simp only [hf, Option.some.injEq] at h; subst h; exact findCtorAlt_mem hf
  | none => simp only [hf] at h; exact findDefault_mem h

/-! ## The FFI trust boundary -/

/-- **FFI trust boundary (not proved, not in TRUSTED.md: the README section says FFI is trusted).**
    The `LCNF` extern oracle `extL` (the semantics of every non-local callee, i.e. the C code behind
    `@[extern]`/`@[export]` symbols) returns values of the class of the *declared* return type in the callee
    table, and leaves every object field of the heap `lean_box`-ed or a pointer. It is the analogue, on the
    LCNF side, of `OracleAgree` (which relates the two oracles): an external function declared `: UInt64`
    returns a `uint64_t`, one declared to return an object returns a `lean_object*`. -/
def ExtResultsConform (callees : List (Lean.Name × CalleeInfo))
    (extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ fn info, tabled callees fn = some info → ∀ args h Q, HeapConf h → extL fn args h Q →
    extL fn args h (fun v h' => Q v h' ∧ ValConf (lnirCls info.retTy) v ∧ HeapConf h')

/-! ## Join points -/

/-- `S` is a set of (typing, runtime) join-point stacks closed under entering a join point: the entry for
    every typed `fid` exists at run time, is typed against its definition-site class environment `Γc`, and
    the stack inside its body is again in `S`. (Impredicative coinduction: the body sees its own entry.) -/
def JpsClosed (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) (r : TCls)
    (S : List (FVarId × List TCls) → List LJPEntry → Prop) : Prop :=
  ∀ J jps, S J jps → ∀ fid cs, (J.find? (·.1 == fid)).map (·.2) = some cs →
    ∃ ps capEnv capJps body Γc Jc n m,
      jps.find? (fun e => e.id == fid) = some (LJPEntry.mk fid ps capEnv capJps body) ∧
      paramCls? ps = some cs ∧ EnvConf capEnv Γc ∧
      typedAux n (bindCls ps cs Γc) ((fid, cs) :: Jc) r body = true ∧
      callsAux decls callees m (bindCls ps cs Γc) body = true ∧
      S ((fid, cs) :: Jc) (LJPEntry.mk fid ps capEnv capJps body :: capJps.filter (fun e => e.id != fid))

def JpsGood (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) (r : TCls)
    (J : List (FVarId × List TCls)) (jps : List LJPEntry) : Prop :=
  ∃ S, JpsClosed decls callees r S ∧ S J jps

theorem jpsGood_nil (decls callees r) : JpsGood decls callees r [] [] :=
  ⟨fun J _ => J = [], fun J jps hJ fid cs hf => by subst hJ; simp at hf, rfl⟩

/-! ## Inversions of the class checks -/

section Inversions

variable {decls : List (Decl .impure)} {callees : List (Lean.Name × CalleeInfo)}

theorem let_inv {n m Γ J r} {d : Lean.Compiler.LCNF.LetDecl .impure} {k : Code .impure}
    (hT : typedAux n Γ J r (.let d k) = true) (hC : callsAux decls callees m Γ (.let d k) = true) :
    ∃ n' m' dc, tclsOf? d.type = some dc ∧ letClsOK Γ dc d.value = true ∧
      letCallsOK decls callees Γ dc d.value = true ∧
      typedAux n' ((d.fvarId, dc) :: Γ) J r k = true ∧
      callsAux decls callees m' ((d.fvarId, dc) :: Γ) k = true := by
  cases n with
  | zero => simp [typedAux] at hT
  | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
      simp only [typedAux] at hT
      simp only [callsAux] at hC
      cases hd : tclsOf? d.type with
      | none => simp [hd] at hT
      | some dc =>
        simp only [hd, Bool.and_eq_true] at hT hC
        exact ⟨n, m, dc, rfl, hT.1, hC.1, hT.2, hC.2⟩

end Inversions

/-! ## Shapes of the values the rules produce -/

theorem readScalar_conf {o : HeapObj} {off s v} (h : readScalar? o off s = some v) :
    ValConf (.word s) v := by
  simp only [readScalar?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, -, p, -, hv⟩ := h
  cases hv; exact valConf_canon (clamp_idem _ _)

theorem readLcnfScalar_conf {o : HeapObj} {off s v} (h : readLcnfScalar? o off s = some v) :
    ValConf (.word s) v := by
  unfold readLcnfScalar? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · cases h; exact valConf_canon (clamp_idem _ _)
      · cases h
    · split at h
      · split at h
        · cases h; exact valConf_canon (clamp_idem _ _)
        · cases h
      · cases h

theorem boolCtor_conf {c : Lean.Compiler.LCNF.CtorInfo} (h1 : isBoolCtor c = true) (h2 : boolCidxOK c = true) :
    ValConf (.word .i8) (.word .i8 (BitVec.ofNat 64 c.cidx)) := by
  have hlt : c.cidx < 2 ^ ScalarTy.i8.bits := by
    simp only [isBoolCtor, boolCidxOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1 h2
    rcases h1 with h | h <;> simp [h] at h2 <;> simp [ScalarTy.bits] <;> omega
  exact valConf_canon (clamp_ofNat_lt _ _ hlt)

theorem ite01_conf (p : Prop) [Decidable p] :
    ValConf (.word .i8) (.word .i8 (if p then 1#64 else 0#64)) := by
  split <;> exact valConf_canon (by decide)

theorem heapAlloc_ptr {h h' : Heap} {t os sc v} (hA : heapAlloc h t os sc = some (v, h')) :
    ∃ a, v = .ptr a := by
  unfold heapAlloc at hA
  split at hA
  · simp at hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    exact ⟨_, hA.1.symm⟩

theorem lit_conf {Γ dc lv v} (hL : letClsOK Γ dc (.lit lv) = true) (hv : litVal lv = some v) :
    ValConf dc v := by
  cases lv with
  | uint8 x =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal, Option.some.injEq] at hv
    subst hL hv; exact valConf_canon (clamp_ofNat_lt _ _ x.toBitVec.isLt)
  | uint16 x =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal, Option.some.injEq] at hv
    subst hL hv; exact valConf_canon (clamp_ofNat_lt _ _ x.toBitVec.isLt)
  | uint32 x =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal, Option.some.injEq] at hv
    subst hL hv; exact valConf_canon (clamp_ofNat_lt _ _ x.toBitVec.isLt)
  | uint64 x =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal, Option.some.injEq] at hv
    subst hL hv; exact valConf_canon (clamp_i64 _)
  | usize x =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal, Option.some.injEq] at hv
    subst hL hv; exact valConf_canon (clamp_usize _)
  | nat n =>
    simp only [letClsOK, beq_iff_eq] at hL; simp only [litVal] at hv
    subst hL
    split at hv
    · cases hv; rfl
    · simp at hv
  | str _ => simp [letClsOK] at hL

theorem isWord_eq {dc : TCls} (h : isWord dc = true) : ∃ s, dc = .word s := by
  cases dc <;> simp [isWord] at h ⊢

/-! ## Call-site inversions -/

theorem noPrim_of_none {fn : Lean.Name} (h : ∀ ws, lcnfScalarFap fn ws = none) :
    matchScalarPrimOp? fn = none := by
  cases hm : matchScalarPrimOp? fn with
  | none => rfl
  | some p =>
    obtain ⟨ws, hws⟩ := lcnfScalarFap_some_of_match hm
    simp [h ws] at hws

theorem callOK_local {decls callees Γ dc fn args dd} (h : callOK decls callees Γ dc fn args = true)
    (hp : matchScalarPrimOp? fn = none) (hf : findLocalIn decls fn = some dd) :
    ∃ cs r, paramCls? dd.params.toList = some cs ∧
      tclsOf? (retTypeExpr (dd.params.size + 4) dd.type) = some r ∧
      argsFit (args.toList.map (argCls Γ)) cs = true ∧ dc = r := by
  simp only [callOK, hp, hf, Option.isSome_none, Bool.false_eq_true, ite_false, localCallOK] at h
  split at h
  · rename_i cs r hc hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨cs, r, hc, hr, h.1, h.2⟩
  · simp at h

theorem callOK_ext {decls callees Γ dc fn args} (h : callOK decls callees Γ dc fn args = true)
    (hp : matchScalarPrimOp? fn = none) (hf : findLocalIn decls fn = none) :
    ∃ info, tabled callees fn = some info ∧ dc = lnirCls info.retTy := by
  simp only [callOK, hp, hf, Option.isSome_none, Bool.false_eq_true, ite_false] at h
  cases ht : tabled callees fn with
  | none => simp [ht] at h
  | some info =>
    simp only [ht, extCallOK, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨info, rfl, h.2⟩

theorem decl_body {prog : LProg} {callees} (hP : ProgInFragment prog callees = true) {dd : Decl .impure}
    (hd : dd ∈ prog.decls) {body : Code .impure} (hv : dd.value = .code body) {cs r}
    (hc : paramCls? dd.params.toList = some cs)
    (hr : tclsOf? (retTypeExpr (dd.params.size + 4) dd.type) = some r) :
    typedAux 16384 (bindCls dd.params.toList cs []) [] r body = true ∧
      callsAux prog.decls callees 16384 (bindCls dd.params.toList cs []) body = true := by
  obtain ⟨hF, -, hCC⟩ := ProgInFragment_iff.1 hP dd hd
  obtain ⟨-, c, hv', -, hdt, -⟩ := DeclInFragment_iff.1 hF
  rw [hv] at hv'; cases hv'
  refine ⟨?_, ?_⟩
  · simpa [declTyped, hc, hr] using hdt
  · simpa [declCallsOK, hv, hc] using hCC

theorem find_jp_filter {fid fid' : FVarId} (hne : (fid == fid') = false) :
    ∀ (l : List LJPEntry), (l.filter (fun e => e.id != fid)).find? (fun e => e.id == fid') =
      l.find? (fun e => e.id == fid')
  | [] => rfl
  | e :: l => by
    by_cases he : (e.id == fid) = true
    · have h1 : e.id = fid := beq_iff_eq.1 he
      have h2 : (e.id == fid') = false := by rw [h1]; exact hne
      rw [List.filter_cons_of_neg (by simpa using h1), find_jp_filter hne l, List.find?_cons_of_neg (by simp [h2])]
    · have he' : (e.id == fid) = false := by simpa using he
      rw [List.filter_cons_of_pos (by simpa using he'), List.find?_cons, List.find?_cons, find_jp_filter hne l]

/-! ## The invariant -/

theorem conform_main {prog : LProg} {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment prog callees = true) (hX : ExtResultsConform callees prog.extCall)
    {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {c : Code .impure} {Q : Val → Heap → Prop}
    (hEval : LCNFEval prog ρ jps h c Q) :
    ∀ (Γ : TEnv) (J : List (FVarId × List TCls)) (r : TCls) (n m : Nat),
      typedAux n Γ J r c = true → callsAux prog.decls callees m Γ c = true →
      EnvConf ρ Γ → JpsGood prog.decls callees r J jps → HeapConf h →
      LCNFEval prog ρ jps h c (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  induction hEval with
  | ret hx hwf hQ =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
      simp only [typedAux, beq_iff_eq] at hT
      obtain ⟨w, hw, hcw⟩ := hEnv _ _ hT
      rw [hx] at hw; cases hw
      exact .ret hx hwf ⟨hQ, hcw, hH⟩
  | lit h1 h2 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    exact .lit h1 h2 (ih _ J r n' m' hT' hC' (hEnv.bind _ (lit_conf hL h2)) hJ hH)
  | erased h1 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, beq_iff_eq] at hL
    subst hL
    exact .erased h1 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ hH)
  | oproj h1 h2 h3 h4 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    have hv : ValConf .obj _ := (isObj_iff _).1 (hH.lookup h3 _ (List.mem_of_getElem? h4))
    exact .oproj h1 h2 h3 h4 (ih _ J r n' m' hT' hC' (hEnv.bind _ hv) hJ hH)
  | uproj h1 h2 h3 h4 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .uproj h1 h2 h3 h4 (ih _ J r n' m' hT' hC' (hEnv.bind _ (readScalar_conf h4)) hJ hH)
  | sproj h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [h2] at this; cases this
    exact .sproj h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ (readLcnfScalar_conf h5)) hJ hH)
  | ctorBool h1 h2 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, h2, ite_true, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hb⟩ := hL
    exact .ctorBool h1 h2 (ih _ J r n' m' hT' hC' (hEnv.bind _ (boolCtor_conf h2 hb)) hJ hH)
  | ctorNullary h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, h2, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .ctorNullary h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ hH)
  | ctorAlloc h1 h2 h3 h4 h5 h6 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, h2, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hao⟩ := hL
    obtain ⟨a, rfl⟩ := heapAlloc_ptr h6
    have hH' := hH.alloc (argsObj_conf hEnv hao h4) h6
    exact .ctorAlloc h1 h2 h3 h4 h5 h6 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ hH')
  | resetExcl h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .resetExcl h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ
      (HeapConf.release _ _ hH h5))
  | resetShared h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .resetShared h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ
      (hH.rcDec h5))
  | reuseAlloc h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨⟨rfl, -⟩, hao⟩ := hL
    obtain ⟨a, rfl⟩ := heapAlloc_ptr h5
    exact .reuseAlloc h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ
      (hH.alloc (argsObj_conf hEnv hao h3) h5))
  | reuseInPlace h1 h2 h3 h4 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨⟨rfl, -⟩, hao⟩ := hL
    exact .reuseInPlace h1 h2 h3 h4 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ
      (hH.reuseInPlace (argsObj_conf hEnv hao h3) h4))
  | boxSmall h1 h2 h3 h4 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .boxSmall h1 h2 h3 h4 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ hH)
  | boxWide h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    obtain ⟨a, rfl⟩ := heapAlloc_ptr h5
    exact .boxWide h1 h2 h3 h4 h5 (ih _ J r n' m' hT' hC' (hEnv.bind _ rfl) hJ
      (hH.alloc (by simp) h5))
  | unboxSmall h1 h2 h3 h4 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [h2] at this; cases this
    exact .unboxSmall h1 h2 h3 h4 (ih _ J r n' m' hT' hC' (hEnv.bind _ (valConf_canon (clamp_idem _ _))) hJ hH)
  | unboxWide h1 h2 h3 h4 h5 h6 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [h2] at this; cases this
    exact .unboxWide h1 h2 h3 h4 h5 h6 (ih _ J r n' m' hT' hC' (hEnv.bind _ (readScalar_conf h6)) hJ hH)
  | isShared h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    exact .isShared h1 h2 h3 (ih _ J r n' m' hT' hC' (hEnv.bind _ (ite01_conf _)) hJ hH)
  | fvarCopy h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨-, hf⟩ := hL
    obtain ⟨w, hw, hcw⟩ := hEnv _ _ hf
    rw [h2] at hw; cases hw
    exact .fvarCopy h1 h2 h3 (ih _ J r n' m' hT' hC' (hEnv.bind _ hcw) hJ hH)
  | fapPrim h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hL
    obtain ⟨s, b, rfl, hcl, hpc⟩ := lcnfScalarFap_class h3
    simp only [letClsOK, hpc, beq_iff_eq] at hL
    subst hL
    exact .fapPrim h1 h2 h3 (ih _ J r n' m' hT' hC' (hEnv.bind _ (valConf_canon hcl)) hJ hH)
  | @fapLocal ρ jps h d fn args vs dd body ρ' k Q Qmid h1 h2 h3 h4 h5 h6 hB hK ihB ihK =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hLC
    simp only [letCallsOK] at hLC
    have hf : findLocalIn prog.decls fn = some dd := h4
    obtain ⟨cs, rt, hcs, hrt, hfit, hdr⟩ := callOK_local hLC (noPrim_of_none h3) hf
    have hdd : dd ∈ prog.decls := List.mem_of_find?_eq_some h4
    obtain ⟨hTb, hCb⟩ := decl_body hP hdd h5 hcs hrt
    have hvs : ValsConf cs _ := argsFit_conf hEnv _ hfit h2
    have hEnv' := bindL_conf dd.params.toList hcs hvs h6 (show EnvConf [] [] from fun x c hc => by simp [TEnv.cls] at hc)
    exact .fapLocal h1 h2 h3 h4 h5 h6 (ihB _ [] rt 16384 16384 hTb hCb hEnv' (jpsGood_nil _ _ _) hH)
      (fun v hMid hq => ihK v hMid hq.1 _ J r n' m' hT' hC' (hEnv.bind _ (by rw [hdr]; exact hq.2.1)) hJ hq.2.2)
  | @fapExt ρ jps h d fn args vs k Q Qmid h1 h2 h3 h4 h5 hK ihK =>
    intro Γ J r n m hT hC hEnv hJ hH
    obtain ⟨n', m', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    rw [h1] at hLC
    simp only [letCallsOK] at hLC
    have hf : findLocalIn prog.decls fn = none := h4
    obtain ⟨info, ht, rfl⟩ := callOK_ext hLC (noPrim_of_none h3) hf
    exact .fapExt h1 h2 h3 h4 (hX fn info ht _ _ _ hH h5)
      (fun v hMid hq => ihK v hMid hq.1 _ J r n' m' hT' hC' (hEnv.bind _ hq.2.1) hJ hq.2.2)
  | inc h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .inc h1 h2 h3 (ih Γ J r n m hT.2 hC hEnv hJ (hH.rcInc h3))
  | dec h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .dec h1 h2 h3 (ih Γ J r n m hT.2 hC hEnv hJ (hH.rcDec h3))
  | delPtr h1 h2 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .delPtr h1 h2 (ih Γ J r n m hT.2 hC hEnv hJ (hH.eraseCell _))
  | delScalar h1 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .delScalar h1 (ih Γ J r n m hT.2 hC hEnv hJ hH)
  | oset h1 h2 h3 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true, beq_iff_eq] at hT
    simp only [callsAux] at hC
    have hv : isObjVal _ = true := (isObj_iff _).2 (argVal_conf hEnv h2 hT.1.2)
    exact .oset h1 h2 h3 (ih Γ J r n m hT.2 hC hEnv hJ (hH.objSet hv h3))
  | uset h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .uset h1 h2 h3 h4 h5 (ih Γ J r n m hT.2 hC hEnv hJ (hH.scalarSet h5))
  | sset h1 h2 h3 h4 h5 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .sset h1 h2 h3 h4 h5 (ih Γ J r n m hT.2 hC hEnv hJ (hH.writeLcnfScalar h5))
  | setTag h1 h2 hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    exact .setTag h1 h2 (ih Γ J r n m hT.2 hC hEnv hJ (hH.tagSet h2))
  | @cases ρ jps h tn rt x alts v t body Q h1 h2 h3 hb ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    obtain ⟨alt, hmem, hga⟩ := selectAlt_mem h3
    simp only [callsAux, List.all_eq_true] at hC
    simp only [typedAux] at hT
    have hTb : typedAux n Γ J r body = true := by
      rcases hcl : Γ.cls x with _ | c
      · simp [hcl] at hT
      · cases c with
        | obj =>
          simp only [hcl, List.all_eq_true] at hT
          have := hT alt hmem; rwa [hga] at this
        | word s =>
          simp only [hcl, List.all_eq_true, Bool.and_eq_true] at hT
          have := (hT alt hmem).2; rwa [hga] at this
        | void => simp [hcl] at hT
    have hCb := hC alt hmem; rw [hga] at hCb
    exact .cases h1 h2 h3 (ih Γ J r n m hTb hCb hEnv hJ hH)
  | @jp ρ jps h fid bn ps ty body k Q hk ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases m with
    | zero => simp [callsAux] at hC
    | succ m =>
    cases hpc : paramCls? ps.toList with
    | none => simp [typedAux, hpc] at hT
    | some cs =>
    simp only [typedAux, callsAux, hpc, Bool.and_eq_true] at hT hC
    obtain ⟨S, hS, hSJ⟩ := hJ
    refine .jp (ih Γ ((fid, cs) :: J) r n m hT.2 hC.2 hEnv ⟨fun J' jps' => S J' jps' ∨
      (J' = (fid, cs) :: J ∧ jps' = LJPEntry.mk fid ps.toList ρ jps body :: jps.filter (fun e => e.id != fid)),
      ?_, Or.inr ⟨rfl, rfl⟩⟩ hH)
    intro J' jps' hS' fid' cs' hf
    rcases hS' with hS' | ⟨rfl, rfl⟩
    · obtain ⟨ps', capEnv, capJps, body', Γc, Jc, n', m', hfind, hpc', hcap, hty, hca, hS2⟩ :=
        hS J' jps' hS' fid' cs' hf
      exact ⟨ps', capEnv, capJps, body', Γc, Jc, n', m', hfind, hpc', hcap, hty, hca, Or.inl hS2⟩
    · by_cases he : (fid == fid') = true
      · have hef : fid = fid' := beq_iff_eq.1 he
        subst hef
        simp only [List.find?_cons, he, Option.map_some, Option.some.injEq] at hf
        subst hf
        refine ⟨ps.toList, ρ, jps, body, Γ, J, n, m, ?_, hpc, hEnv, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
        · exact List.find?_cons_of_pos (by show (fid == fid) = true; exact he)
        · exact hT.1
        · exact hC.1
      · have hne : (fid == fid') = false := by simpa using he
        simp only [List.find?_cons, hne] at hf
        obtain ⟨ps', capEnv, capJps, body', Γc, Jc, n', m', hfind, hpc', hcap, hty, hca, hS2⟩ :=
          hS J jps hSJ fid' cs' hf
        refine ⟨ps', capEnv, capJps, body', Γc, Jc, n', m', ?_, hpc', hcap, hty, hca, Or.inl hS2⟩
        rw [List.find?_cons_of_neg (by show ¬ (fid == fid') = true; simp [hne]), find_jp_filter hne]
        exact hfind
  | @jmp ρ jps h fid args vs ps capEnv capJps body ρ' Q h1 h2 h3 hb ih =>
    intro Γ J r n m hT hC hEnv hJ hH
    cases n with
    | zero => simp [typedAux] at hT
    | succ n =>
    cases hfj : (J.find? (·.1 == fid)).map (·.2) with
    | none => simp [typedAux, hfj] at hT
    | some cs =>
    simp only [typedAux, hfj, beq_iff_eq] at hT
    obtain ⟨S, hS, hSJ⟩ := hJ
    obtain ⟨ps', capEnv', capJps', body', Γc, Jc, n', m', hfind, hpc', hcap, hty, hca, hS2⟩ :=
      hS J jps hSJ fid cs hfj
    rw [h2] at hfind
    cases hfind
    have hvs : ValsConf cs vs := argsCls_conf hEnv args.toList hT h1
    have hEnv' := bindL_conf ps hpc' hvs h3 hcap
    exact .jmp h1 h2 h3 (ih _ _ r n' m' hty hca hEnv' ⟨S, hS, hS2⟩ hH)

/-! ## Entry: C4's `InputsConform` gives the invariant at a declaration entry -/

theorem argsConformB_valsConf : ∀ (ps : List (Param .impure)) {vs : List Val} {cs : List TCls},
    argsConformB ps vs = true → paramCls? ps = some cs → ValsConf cs vs
  | [], vs, cs, h, hp => by
    simp only [paramCls?, List.mapM_nil, pure, Option.some.injEq] at hp
    subst hp
    cases vs with
    | nil => trivial
    | cons => simp [argsConformB] at h
  | p :: ps, vs, cs, h, hp => by
    obtain ⟨c, cs', hc, hcs, rfl⟩ := paramCls_cons hp
    cases vs with
    | nil => simp [argsConformB] at h
    | cons v vs =>
      simp only [argsConformB, hc, Bool.and_eq_true] at h
      exact ⟨ArgConf.of_val h.1, argsConformB_valsConf ps h.2 hcs⟩

theorem heapConformB_conf {h : Heap} (hc : heapConformB h = true) : HeapConf h := by
  intro p hp v hv
  simp only [heapConformB, List.all_eq_true, Bool.and_eq_true] at hc
  exact (isObj_iff v).2 ((hc p hp).1 v hv)

/-- **Declaration entry/exit.** A call of a fragment declaration `dd` under C4's entry precondition
    `InputsConform dd vs h`: every outcome of the body evaluation also satisfies the strengthening
    `valClsB v r = true ∧ HeapConf h'`, where `r` is the declared return class. This is what ingest's
    simulation consumes. -/
theorem decl_conform {prog : LProg} {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment prog callees = true) (hX : ExtResultsConform callees prog.extCall)
    {dd : Decl .impure} (hd : dd ∈ prog.decls) {body : Code .impure} (hv : dd.value = .code body)
    {cs : List TCls} {r : TCls} (hc : paramCls? dd.params.toList = some cs)
    (hr : tclsOf? (retTypeExpr (dd.params.size + 4) dd.type) = some r)
    {vs : List Val} {ρ' : LEnv} {h : Heap} (hI : InputsConform dd vs h)
    (hb : bindL? dd.params.toList vs [] = some ρ')
    {Q : Val → Heap → Prop} (hE : LCNFEval prog ρ' [] h body Q) :
    LCNFEval prog ρ' [] h body (fun v h' => Q v h' ∧ valClsB v r = true ∧ HeapConf h') := by
  obtain ⟨hTb, hCb⟩ := decl_body hP hd hv hc hr
  have hEnv' := bindL_conf dd.params.toList hc (argsConformB_valsConf _ hI.1 hc) hb
    (show EnvConf [] [] from fun x c hc => by simp [TEnv.cls] at hc)
  exact conform_main hP hX hE _ [] r 16384 16384 hTb hCb hEnv' (jpsGood_nil _ _ _) (heapConformB_conf hI.2)

end LeanNative.Proofs.Ingest
