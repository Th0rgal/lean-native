import LeanNative.Semantics.RV32SymShift
import LeanNative.Semantics.RV32MappedPermissions

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf RV32Scalar RV32Word

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

def Tree.get {α : Type} : Nat → Tree α → Nat → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i => if i % 2 = 0 then l.get d (i / 2) else r.get d (i / 2)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => l.get 0 0

def Tree.set {α : Type} : Nat → Tree α → Nat → α → Tree α
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, i, v =>
    if i % 2 = 0 then .node (l.set d (i / 2) v) r else .node l (r.set d (i / 2) v)
  | _, t, _, _ => t

def Tree.ofFn {α : Type} : Nat → (Nat → α) → Tree α
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (Tree.ofFn d (fun i => f (2 * i))) (Tree.ofFn d (fun i => f (2 * i + 1)))

def Tree.Full {α : Type} : Nat → Tree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.Full d ∧ r.Full d
  | _, _ => False

theorem Tree.full_ofFn {α : Type} (d : Nat) (f : Nat → α) : (Tree.ofFn d f).Full d := by
  induction d generalizing f with
  | zero => trivial
  | succ d ih => exact ⟨ih _, ih _⟩

theorem Tree.full_set {α : Type} {d : Nat} {t : Tree α} (hf : t.Full d) (i : Nat) (v : α) :
    (t.set d i v).Full d := by
  induction d generalizing t i with
  | zero => cases t <;> trivial
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      by_cases h : i % 2 = 0
      · simp [Tree.set, h, Tree.Full, ih hf.1, hf.2]
      · simp [Tree.set, h, Tree.Full, hf.1, ih hf.2]

theorem Tree.get_ofFn {α : Type} (d : Nat) (f : Nat → α) (i : Nat) (hi : i < 2 ^ d) :
    (Tree.ofFn d f).get d i = f i := by
  induction d generalizing f i with
  | zero =>
    have h0 : i = 0 := by simp at hi; omega
    subst h0; rfl
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : i / 2 < 2 ^ d := by omega
    by_cases h : i % 2 = 0
    · simp only [Tree.ofFn, Tree.get, h, ite_true]
      rw [ih _ (i / 2) hdiv]
      congr 1; omega
    · simp only [Tree.ofFn, Tree.get, h, ite_false]
      rw [ih _ (i / 2) hdiv]
      congr 1; omega

theorem Tree.get_set {α : Type} {d : Nat} {t : Tree α} (hf : t.Full d) (i j : Nat) (v : α)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.set d i v).get d j = if j = i then v else t.get d j := by
  induction d generalizing t i j with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0 hj0; cases t <;> simp [Tree.set, Tree.get]
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have hid : i / 2 < 2 ^ d := by omega
      have hjd : j / 2 < 2 ^ d := by omega
      by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
      · simp only [Tree.set, Tree.get, h1, h2, ite_true]
        rw [ih hf.1 (i / 2) (j / 2) hid hjd]
        by_cases heq : j = i
        · subst heq; simp
        · have hne : j / 2 ≠ i / 2 := by omega
          simp [heq, hne]
      · have hne : j ≠ i := by omega
        simp [Tree.set, Tree.get, h1, h2, hne]
      · have hne : j ≠ i := by omega
        simp [Tree.set, Tree.get, h1, h2, hne]
      · simp only [Tree.set, Tree.get, h1, h2, ite_false]
        rw [ih hf.2 (i / 2) (j / 2) hid hjd]
        by_cases heq : j = i
        · subst heq; simp
        · have hne : j / 2 ≠ i / 2 := by omega
          simp [heq, hne]

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

theorem splitEvenOdd_fst {α : Type} (xs : List α) (i : Nat) :
    (splitEvenOdd xs).1[i]? = xs[2 * i]? := by
  match xs with
  | [] => simp [splitEvenOdd]
  | [a] => cases i <;> simp [splitEvenOdd]
  | a :: b :: rest =>
    cases i with
    | zero => simp [splitEvenOdd]
    | succ i =>
      simp only [splitEvenOdd, List.getElem?_cons_succ]
      rw [splitEvenOdd_fst rest i]
      have : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [this]; rfl

theorem splitEvenOdd_snd {α : Type} (xs : List α) (i : Nat) :
    (splitEvenOdd xs).2[i]? = xs[2 * i + 1]? := by
  match xs with
  | [] => simp [splitEvenOdd]
  | [a] => cases i <;> simp [splitEvenOdd]
  | a :: b :: rest =>
    cases i with
    | zero => simp [splitEvenOdd]
    | succ i =>
      simp only [splitEvenOdd, List.getElem?_cons_succ]
      rw [splitEvenOdd_snd rest i]
      have : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [this]; rfl

def Tree.ofList {α : Type} : Nat → List α → Tree (Option α)
  | 0, xs => .leaf xs.head?
  | d + 1, xs =>
    let p := splitEvenOdd xs
    .node (Tree.ofList d p.1) (Tree.ofList d p.2)

theorem Tree.get_ofList {α : Type} (d : Nat) (xs : List α) (i : Nat) (hi : i < 2 ^ d) :
    (Tree.ofList d xs).get d i = xs[i]? := by
  induction d generalizing xs i with
  | zero =>
    have h0 : i = 0 := by simp at hi; omega
    subst h0; cases xs <;> rfl
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : i / 2 < 2 ^ d := by omega
    by_cases h : i % 2 = 0
    · simp only [Tree.ofList, Tree.get, h, ite_true]
      rw [ih _ (i / 2) hdiv, splitEvenOdd_fst]
      congr 1; omega
    · simp only [Tree.ofList, Tree.get, h, ite_false]
      rw [ih _ (i / 2) hdiv, splitEvenOdd_snd]
      congr 1; omega

def fetchTree (base : UInt32) (d : Nat) (t : Tree (Option UInt8)) : Fetch := fun addr =>
  let off := (addr - base).toNat
  if off < 2 ^ d then t.get d off else none

theorem fetchTree_extends_of_loaded {fetch : Fetch} {base : UInt32} {bytes : List UInt8}
    (loaded : Loaded fetch base bytes) (d : Nat) :
    Extends (fetchTree base d (Tree.ofList d bytes)) fetch := by
  intro addr b h
  simp only [fetchTree] at h
  split at h
  · rename_i hlt
    rw [Tree.get_ofList d bytes _ hlt] at h
    have hfb := (loaded_iff_bytes.mp loaded) (addr - base).toNat b h
    have haddr : base + UInt32.ofNat (addr - base).toNat = addr := by
      rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]
    rwa [haddr] at hfb
  · simp at h

theorem pack4_eq_rv32word (b0 b1 b2 b3 : UInt8) :
    pack4 b0 b1 b2 b3 = ⟨b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec⟩ := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pack4_getLsbD b0 b1 b2 b3 i hi]
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · have h2' : i - 8 < 8 := by omega
      simp [h1, h2, h2']
    · by_cases h3 : i < 24
      · have h2' : ¬ (i - 8 < 8) := by omega
        have h3' : i - 16 < 8 := by omega
        have hsub : i - 8 - 8 = i - 16 := by omega
        simp [h1, h2, h3, h2', hsub, h3']
      · have h2' : ¬ (i - 8 < 8) := by omega
        have h3' : ¬ (i - 8 - 8 < 8) := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h1, h2, h3, h2', h3', hsub]

theorem byteOf_eq_extract (w : UInt32) (k : Nat) (hk : k < 4) :
    byteOf w k = ⟨w.toBitVec.extractLsb' (8 * k) 8⟩ := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byteOf_getLsbD w k i hk hi, BitVec.getLsbD_extractLsb']
  simp [hi, Nat.add_comm]

end LeanNative.RV32Anf
