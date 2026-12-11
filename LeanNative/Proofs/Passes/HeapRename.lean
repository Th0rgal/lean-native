import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Heap renaming: relations and pure congruences (`LeanNative.Proofs.Passes.HeapRename`)

Two runs that allocate a different number of cells give the same objects different addresses.
This file relates such states through an injective partial address map `ρ : Addr → Option Addr`
(reference address ↦ optimized address):

* `ValRel ρ`: words, immediates and `unit` are equal; `.ptr a` is related to `.ptr b` iff
  `ρ a = some b`. `ObjRel`, `OptObjRel` lift it to heap cells.
* `HeapRel n₀ ρ hR hO`: `ρ` is injective, fixes every address below `n₀` (the caller's initial
  `nextAddr`) and moves no other address there, stays below both `nextAddr`s, covers every live cell
  on both sides, and relates the cells at related addresses. Both heaps have positive
  reference counts and duplicate-free addresses.
* `EnvRel ρ D envR envO`: environments agree up to `ρ` on every variable outside the
  dead set `D`.

Congruences: `lookup_rel`, `valWellFormed_rel`, `evalPrimOp_rel`, `mapM_rel`, `bindParamList_rel`,
`evalGuard_rel`. Address-observing operations (`ptrDisjoint`) only compare addresses, and
injectivity preserves that comparison.
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-- Partial address map from reference addresses to optimized addresses. -/
abbrev AMap := Addr → Option Addr

def ValRel (ρ : AMap) : Val → Val → Prop
  | .ptr a, w => ∃ b, ρ a = some b ∧ w = .ptr b
  | .word s x, w => w = .word s x
  | .imm n, w => w = .imm n
  | .unit, w => w = .unit

def OptValRel (ρ : AMap) : Option Val → Option Val → Prop
  | none, none => True
  | some v, some w => ValRel ρ v w
  | _, _ => False

/-- Pointwise `ValRel` on lists of equal length. -/
def ValsRel (ρ : AMap) : List Val → List Val → Prop
  | [], [] => True
  | v :: vs, w :: ws => ValRel ρ v w ∧ ValsRel ρ vs ws
  | _, _ => False

def ObjRel (ρ : AMap) (o o' : HeapObj) : Prop :=
  o'.rc = o.rc ∧ o'.tag = o.tag ∧ o'.scalars = o.scalars ∧ ValsRel ρ o.objs o'.objs

def OptObjRel (ρ : AMap) : Option HeapObj → Option HeapObj → Prop
  | none, none => True
  | some o, some o' => ObjRel ρ o o'
  | _, _ => False

/-- `ρ'` extends `ρ`. -/
def AExt (ρ ρ' : AMap) : Prop := ∀ a b, ρ a = some b → ρ' a = some b

def Inj (ρ : AMap) : Prop := ∀ a1 a2 b, ρ a1 = some b → ρ a2 = some b → a1 = a2

/-- Addresses below `n₀` are fixed, and nothing else is mapped below `n₀`. -/
def Fixes (n₀ : Nat) (ρ : AMap) : Prop := ∀ a b, ρ a = some b → (a < n₀ ∨ b < n₀) → a = b

def CellsPos (h : Heap) : Prop := ∀ c ∈ h.cells, 1 ≤ c.2.rc

def KeysNodup (h : Heap) : Prop := (h.cells.map Prod.fst).Nodup

def HeapRel (n₀ : Nat) (ρ : AMap) (hR hO : Heap) : Prop :=
  Inj ρ ∧ Fixes n₀ ρ ∧ n₀ ≤ hR.nextAddr ∧ n₀ ≤ hO.nextAddr ∧
  (∀ a b, ρ a = some b → a < hR.nextAddr ∧ b < hO.nextAddr) ∧
  (∀ a, hR.isLive a = true → ∃ b, ρ a = some b) ∧
  (∀ b, hO.isLive b = true → ∃ a, ρ a = some b) ∧
  (∀ a b, ρ a = some b → OptObjRel ρ (hR.lookup? a) (hO.lookup? b)) ∧
  CellsPos hR ∧ CellsPos hO ∧ KeysNodup hR ∧ KeysNodup hO

/-- Environments related by `ρ` outside the dead variables `D`. -/
def EnvRel (ρ : AMap) (D : List VarId) (envR envO : VarEnv) : Prop :=
  ∀ x, x ∉ D → OptValRel ρ (envR.lookup? x) (envO.lookup? x)

/-! ## Monotonicity -/

theorem aext_refl (ρ : AMap) : AExt ρ ρ := fun _ _ h => h

theorem aext_trans {ρ1 ρ2 ρ3 : AMap} (h12 : AExt ρ1 ρ2) (h23 : AExt ρ2 ρ3) : AExt ρ1 ρ3 :=
  fun a b h => h23 a b (h12 a b h)

theorem valRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') : ∀ {v w : Val}, ValRel ρ v w → ValRel ρ' v w
  | .ptr _, _, ⟨b, hb, hw⟩ => ⟨b, he _ _ hb, hw⟩
  | .word _ _, _, h => h
  | .imm _, _, h => h
  | .unit, _, h => h

theorem valsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ValsRel ρ' vs ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨valRel_mono he h.1, valsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem valsRel_length {ρ : AMap} : ∀ {vs ws : List Val}, ValsRel ρ vs ws → ws.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [valsRel_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem valsRel_getElem? {ρ : AMap} :
    ∀ {vs ws : List Val} {i : Nat} {v : Val}, ValsRel ρ vs ws → vs[i]? = some v →
      ∃ w, ws[i]? = some w ∧ ValRel ρ v w
  | _ :: _, _ :: _, 0, _, h, hv => by simp at hv; subst hv; exact ⟨_, rfl, h.1⟩
  | _ :: _, _ :: _, i + 1, _, h, hv => by simpa using valsRel_getElem? h.2 (by simpa using hv)
  | [], [], _, _, _, hv => by simp at hv
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem valsRel_append {ρ : AMap} :
    ∀ {vs ws vs' ws' : List Val}, ValsRel ρ vs ws → ValsRel ρ vs' ws' → ValsRel ρ (vs ++ vs') (ws ++ ws')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, valsRel_append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem optValRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {v w : Option Val}, OptValRel ρ v w → OptValRel ρ' v w
  | none, none, _ => trivial
  | some _, some _, h => valRel_mono he h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem envRel_mono {ρ ρ' : AMap} {D D' : List VarId} {envR envO : VarEnv} (he : AExt ρ ρ')
    (hD : ∀ x, x ∈ D → x ∈ D') (h : EnvRel ρ D envR envO) : EnvRel ρ' D' envR envO :=
  fun x hx => optValRel_mono he (h x fun hm => hx (hD x hm))

/-! ## Values -/

/-- A non-pointer value is related only to itself. -/
theorem valRel_nonptr {ρ : AMap} {v w : Val} (hv : ∀ a, v ≠ .ptr a) (h : ValRel ρ v w) : w = v := by
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | word _ _ => exact h
  | imm _ => exact h
  | unit => exact h

theorem valRel_refl_nonptr {ρ : AMap} {v : Val} (hv : ∀ a, v ≠ .ptr a) : ValRel ρ v v := by
  cases v with
  | ptr a => exact absurd rfl (hv a)
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

/-- No pointer occurs in a list of values. -/
def NoPtr (args : List Val) : Prop := ∀ a, Val.ptr a ∉ args

theorem valsRel_noPtr {ρ : AMap} :
    ∀ {vs ws : List Val}, NoPtr vs → ValsRel ρ vs ws → ws = vs
  | [], [], _, _ => rfl
  | v :: vs, w :: ws, hp, h => by
    have hv : ∀ a, v ≠ .ptr a := fun a he => hp a (by simp [he])
    rw [valRel_nonptr hv h.1, valsRel_noPtr (fun a hm => hp a (List.mem_cons_of_mem _ hm)) h.2]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem optValRel_cases {ρ : AMap} {o1 o2 : Option Val} (h : OptValRel ρ o1 o2) :
    (o1 = none ∧ o2 = none) ∨ ∃ v w, o1 = some v ∧ o2 = some w ∧ ValRel ρ v w := by
  cases o1 <;> cases o2
  · exact .inl ⟨rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨_, _, rfl, rfl, h⟩

theorem valRel_cases {ρ : AMap} {v w : Val} (h : ValRel ρ v w) :
    (∃ a b, v = .ptr a ∧ w = .ptr b ∧ ρ a = some b) ∨ (w = v ∧ ∀ a, v ≠ .ptr a) := by
  cases v with
  | ptr a => obtain ⟨b, hb, rfl⟩ := h; exact .inl ⟨a, b, rfl, rfl, hb⟩
  | word _ _ => exact .inr ⟨h, fun _ h => by cases h⟩
  | imm _ => exact .inr ⟨h, fun _ h => by cases h⟩
  | unit => exact .inr ⟨h, fun _ h => by cases h⟩

/-! ## Heap cells -/

theorem find_filter_ne {α : Type} (a a' : Addr) (ha : a ≠ a') :
    ∀ l : List (Addr × α), (l.filter (·.1 != a)).find? (·.1 == a') = l.find? (·.1 == a')
  | [] => rfl
  | (k, o) :: r => by
    by_cases hk : k = a
    · subst hk
      have : (k == a') = false := by simp [ha]
      simp [this, find_filter_ne _ _ ha r]
    · by_cases hk' : k = a'
      · subst hk'; simp [hk]
      · simp [hk, hk', find_filter_ne _ _ ha r]

theorem lookup_writeCell_self (h : Heap) (a : Addr) (o : HeapObj) (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.writeCell, Heap.lookup?, ho]

theorem lookup_writeCell_ne (h : Heap) {a a' : Addr} (o : HeapObj) (ha : a ≠ a') :
    (h.writeCell a o).lookup? a' = h.lookup? a' := by
  have : (a == a') = false := by simp [ha]
  simp only [Heap.writeCell, Heap.lookup?, List.find?_cons, this, find_filter_ne a a' ha]

theorem lookup_eraseCell_self (h : Heap) (a : Addr) : (h.eraseCell a).lookup? a = none := by
  simp only [Heap.eraseCell, Heap.lookup?]
  have : (h.cells.filter (·.1 != a)).find? (·.1 == a) = none := by
    rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2
  rw [this]

theorem lookup_eraseCell_ne (h : Heap) {a a' : Addr} (ha : a ≠ a') :
    (h.eraseCell a).lookup? a' = h.lookup? a' := by
  simp only [Heap.eraseCell, Heap.lookup?, find_filter_ne a a' ha]

/-! ## `HeapRel` projections -/

section Proj
variable {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
include H

theorem HeapRel.inj : Inj ρ := H.1
theorem HeapRel.fixes : Fixes n₀ ρ := H.2.1
theorem HeapRel.n0R : n₀ ≤ hR.nextAddr := H.2.2.1
theorem HeapRel.n0O : n₀ ≤ hO.nextAddr := H.2.2.2.1
theorem HeapRel.bound : ∀ a b, ρ a = some b → a < hR.nextAddr ∧ b < hO.nextAddr := H.2.2.2.2.1
theorem HeapRel.liveR : ∀ a, hR.isLive a = true → ∃ b, ρ a = some b := H.2.2.2.2.2.1
theorem HeapRel.liveO : ∀ b, hO.isLive b = true → ∃ a, ρ a = some b := H.2.2.2.2.2.2.1
theorem HeapRel.corr : ∀ a b, ρ a = some b → OptObjRel ρ (hR.lookup? a) (hO.lookup? b) :=
  H.2.2.2.2.2.2.2.1
theorem HeapRel.posR : CellsPos hR := H.2.2.2.2.2.2.2.2.1
theorem HeapRel.posO : CellsPos hO := H.2.2.2.2.2.2.2.2.2.1
theorem HeapRel.nodupR : KeysNodup hR := H.2.2.2.2.2.2.2.2.2.2.1
theorem HeapRel.nodupO : KeysNodup hO := H.2.2.2.2.2.2.2.2.2.2.2

/-- Liveness is preserved by `ρ`. -/
theorem HeapRel.isLive_eq {a b : Addr} (hab : ρ a = some b) : hO.isLive b = hR.isLive a := by
  have hc := H.corr a b hab
  unfold Heap.isLive
  revert hc
  cases hR.lookup? a <;> cases hO.lookup? b <;> simp [OptObjRel]

theorem valWellFormed_rel {v w : Val} (hv : ValRel ρ v w) : valWellFormed hO w = valWellFormed hR v := by
  cases v with
  | ptr a => obtain ⟨b, hb, rfl⟩ := hv; exact H.isLive_eq hb
  | word _ _ => rw [show w = _ from hv]; rfl
  | imm _ => rw [show w = _ from hv]; rfl
  | unit => rw [show w = _ from hv]; rfl

theorem lookup_rel {a b : Addr} {o : HeapObj} (hab : ρ a = some b) (hl : hR.lookup? a = some o) :
    ∃ o', hO.lookup? b = some o' ∧ ObjRel ρ o o' := by
  have hc := H.corr a b hab
  rw [hl] at hc
  revert hc
  cases hO.lookup? b with
  | none => simp [OptObjRel]
  | some o' => intro hc; exact ⟨o', rfl, hc⟩

theorem lookup_none_rel {a b : Addr} (hab : ρ a = some b) (hl : hR.lookup? a = none) :
    hO.lookup? b = none := by
  have hc := H.corr a b hab
  rw [hl] at hc
  revert hc
  cases hO.lookup? b <;> simp [OptObjRel]

end Proj

/-! ## Primitive operations -/

theorem evalPrimOp_noPtr_indep (op : PrimOp) (args : List Val) (h h' : Heap) (hp : NoPtr args) :
    evalPrimOp op args h = evalPrimOp op args h' := by
  unfold evalPrimOp
  split <;> simp_all [NoPtr]
  rename_i v
  cases v <;> simp_all [valWellFormed]

theorem evalPrimOp_noPtr_res {op : PrimOp} {args : List Val} {h : Heap} {v : Val} (hp : NoPtr args)
    (he : evalPrimOp op args h = some v) : ∀ a, v ≠ .ptr a := by
  intro a
  unfold evalPrimOp at he
  split at he <;> (repeat' split at he) <;> (try simp only [Option.some.injEq] at he) <;>
    (try subst he) <;>
    first
    | (simp_all [NoPtr]; done)
    | (intro hh; exact hp a hh.symm)
    | (intro hh; subst hh; exact hp a (List.mem_singleton_self _))
    | (intro hh; subst hh; split at he <;> (try split at he) <;> simp_all)

theorem evalPrimOp_long_noPtr {op : PrimOp} {args : List Val} {h : Heap} {v : Val}
    (he : evalPrimOp op args h = some v) (hl : 2 ≤ args.length) : NoPtr args := by
  intro a ha
  unfold evalPrimOp at he
  split at he <;> simp_all

theorem evalPrimOp_ptr_rel {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
    {op : PrimOp} {a b : Addr} {v : Val} (hab : ρ a = some b)
    (he : evalPrimOp op [.ptr a] hR = some v) :
    ∃ w, evalPrimOp op [.ptr b] hO = some w ∧ ValRel ρ v w := by
  cases op <;> simp only [evalPrimOp] at he ⊢ <;> try cases he
  case copy =>
    have hl : valWellFormed hO (.ptr b) = valWellFormed hR (.ptr a) :=
      valWellFormed_rel H (v := .ptr a) ⟨b, hab, rfl⟩
    rw [hl]
    by_cases hv : valWellFormed hR (.ptr a) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at he ⊢
      subst he; exact ⟨_, rfl, b, hab, rfl⟩
    · simp [hv] at he
  case projObj idx =>
    cases hl : hR.lookup? a with
    | none => rw [hl] at he; cases he
    | some o =>
      rw [hl] at he
      obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
      rw [ho']
      simp only [Option.bind_some] at he ⊢
      exact valsRel_getElem? hrel.2.2.2 he
  case projScalar off s =>
    cases hl : hR.lookup? a with
    | none => rw [hl] at he; cases he
    | some o =>
      rw [hl] at he
      obtain ⟨o', ho', -, -, hsc, hobjs⟩ := lookup_rel H hab hl
      rw [ho']
      simp only [Option.bind_eq_bind, Option.bind_some] at he ⊢
      rw [hsc, valsRel_length hobjs]
      refine ⟨_, he, ?_⟩
      revert he
      split
      · intro he; cases he
      · intro he
        obtain ⟨bv, -, hv⟩ := Option.bind_eq_some_iff.mp he
        cases hv; rfl
  case ctorTag =>
    cases hl : hR.lookup? a with
    | none => rw [hl] at he; cases he
    | some o =>
      rw [hl] at he
      obtain ⟨o', ho', -, htag, -, -⟩ := lookup_rel H hab hl
      rw [ho']; cases he; simp [htag]; rfl
  case isShared =>
    cases hl : hR.lookup? a with
    | none => rw [hl] at he; cases he
    | some o =>
      rw [hl] at he
      obtain ⟨o', ho', hrc, -, -, -⟩ := lookup_rel H hab hl
      rw [ho']; cases he; simp [hrc]; rfl

/-- `evalPrimOp` respects `ρ`. -/
theorem evalPrimOp_rel {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
    {op : PrimOp} {args args' : List Val} {v : Val} (hA : ValsRel ρ args args')
    (he : evalPrimOp op args hR = some v) :
    ∃ w, evalPrimOp op args' hO = some w ∧ ValRel ρ v w := by
  by_cases hp : NoPtr args
  · rw [valsRel_noPtr hp hA, evalPrimOp_noPtr_indep op args hO hR hp]
    exact ⟨v, he, valRel_refl_nonptr (evalPrimOp_noPtr_res hp he)⟩
  · match args, args', hA with
    | [], [], _ => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | _ :: _ :: _, _ :: _ :: _, _ => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
    | [x], [y], hA =>
      cases x with
      | ptr a => obtain ⟨b, hb, rfl⟩ := hA.1; exact evalPrimOp_ptr_rel H hb he
      | word _ _ => exact absurd (fun _ h => by simp at h) hp
      | imm _ => exact absurd (fun _ h => by simp at h) hp
      | unit => exact absurd (fun _ h => by simp at h) hp
    | [], _ :: _, h => exact h.elim
    | _ :: _, [], h => exact h.elim
    | [_], _ :: _ :: _, h => exact h.2.elim
    | _ :: _ :: _, [_], h => exact h.2.elim

end LeanNative.Proofs.Passes.HeapRename
