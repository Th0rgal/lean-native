import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.OwnHeap

/-!
# Facts about the ownership checker's static state (`LeanNative.Proofs.Passes.OwnStatic`)

Lookups, token updates, the shape order `TokLe` (same classes, kinds and parents, fewer tokens)
and the frame's token list `FT`. Usability only grows with tokens (`usableL_mono`), so once a
class is unusable it stays unusable.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

abbrev CList := List (VarId × CInfo)

theorem ifp {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

def keys {α : Type} (l : List (VarId × α)) : List VarId := l.map (·.1)

theorem lk_nil {α : Type} (x : VarId) : lk ([] : List (VarId × α)) x = none := rfl

theorem lk_cons {α : Type} (l : List (VarId × α)) (y x : VarId) (v : α) :
    lk ((y, v) :: l) x = if y = x then some v else lk l x := by
  by_cases h : y = x
  · subst h; simp [lk]
  · simp [lk, h]

theorem lk_append {α : Type} (x : VarId) : ∀ (l1 l2 : List (VarId × α)),
    lk (l1 ++ l2) x = match lk l1 x with | some v => some v | none => lk l2 x
  | [], l2 => rfl
  | (y, v) :: l1, l2 => by
    simp only [List.cons_append, lk_cons]
    split <;> simp [lk_append x l1 l2]

theorem lk_eq_none {α : Type} {l : List (VarId × α)} {x : VarId} (h : x ∉ keys l) : lk l x = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨y, v⟩ := e
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    rw [lk_cons, ifn (Ne.symm h.1)]; exact ih h.2

theorem lk_append_right {α : Type} {l1 l2 : List (VarId × α)} {x : VarId} (h : x ∉ keys l1) :
    lk (l1 ++ l2) x = lk l2 x := by
  rw [lk_append, lk_eq_none h]

theorem mem_keys_of_lk {α : Type} {l : List (VarId × α)} {x : VarId} {v : α} (h : lk l x = some v) :
    x ∈ keys l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨y, w⟩ := e
    rw [lk_cons] at h
    split at h
    · subst_vars; simp [keys]
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_lk {α : Type} {l : List (VarId × α)} {x : VarId} {v : α} (h : lk l x = some v) :
    (x, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨y, w⟩ := e
    rw [lk_cons] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lk_of_mem {α : Type} {l : List (VarId × α)} (hn : (keys l).Nodup) {x : VarId} {v : α}
    (h : (x, v) ∈ l) : lk l x = some v := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨y, w⟩ := e
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    rw [lk_cons]
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have : y ≠ x := fun e => hn.1 (e ▸ (List.mem_map.mpr ⟨_, h, rfl⟩))
      rw [ifn this]; exact ih hn.2 h

/-! ## Token updates -/

theorem keys_setTok (I : CList) (c : VarId) (t : Nat) : keys (setTok I c t) = keys I := by
  induction I with
  | nil => rfl
  | cons e I ih =>
    simp only [setTok, List.map_cons, keys] at ih ⊢
    split <;> simp_all

theorem lk_setTok (I : CList) (c x : VarId) (t : Nat) :
    lk (setTok I c t) x = if x = c then (lk I x).map (fun i => (t, i.2)) else lk I x := by
  induction I with
  | nil => simp [setTok, lk]
  | cons e I ih =>
    obtain ⟨y, ti, ki, pi⟩ := e
    have hs : setTok ((y, ti, ki, pi) :: I) c t =
        (if y == c then (y, t, ki, pi) else (y, ti, ki, pi)) :: setTok I c t := rfl
    rw [hs]
    by_cases hy : y = c
    · subst hy
      simp only [beq_self_eq_true, ↓reduceIte, lk_cons]
      by_cases hx : y = x
      · subst hx; simp
      · simp only [hx, ↓reduceIte, ih]
    · have : (y == c) = false := by simpa using hy
      simp only [this, Bool.false_eq_true, ↓reduceIte, lk_cons, ih]
      by_cases hx : y = x
      · subst hx; simp [hy]
      · simp [hx]

/-! ## The shape order -/

/-- Same classes, kinds and parents in the same order; tokens pointwise below. -/
def TokLe : CList → CList → Prop
  | [], [] => True
  | e :: r, e' :: r' => e.1 = e'.1 ∧ e.2.2 = e'.2.2 ∧ e.2.1 ≤ e'.2.1 ∧ TokLe r r'
  | _, _ => False

/-- Same classes, kinds and parents in the same order. -/
def Shp : CList → CList → Prop
  | [], [] => True
  | e :: r, e' :: r' => e.1 = e'.1 ∧ e.2.2 = e'.2.2 ∧ Shp r r'
  | _, _ => False

theorem tokLe_refl : ∀ (I : CList), TokLe I I
  | [] => trivial
  | _ :: r => ⟨rfl, rfl, Nat.le_refl _, tokLe_refl r⟩

theorem tokLe_trans : ∀ {I1 I2 I3 : CList}, TokLe I1 I2 → TokLe I2 I3 → TokLe I1 I3
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩ =>
    ⟨a1.trans b1, a2.trans b2, Nat.le_trans a3 b3, tokLe_trans a4 b4⟩

theorem shp_refl : ∀ (I : CList), Shp I I
  | [] => trivial
  | _ :: r => ⟨rfl, rfl, shp_refl r⟩

theorem shp_symm : ∀ {I1 I2 : CList}, Shp I1 I2 → Shp I2 I1
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a1, a2, a3⟩ => ⟨a1.symm, a2.symm, shp_symm a3⟩

theorem shp_trans : ∀ {I1 I2 I3 : CList}, Shp I1 I2 → Shp I2 I3 → Shp I1 I3
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ => ⟨a1.trans b1, a2.trans b2, shp_trans a3 b3⟩

theorem shp_of_tokLe : ∀ {I1 I2 : CList}, TokLe I1 I2 → Shp I1 I2
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a1, a2, _, a4⟩ => ⟨a1, a2, shp_of_tokLe a4⟩

theorem keys_shp : ∀ {I1 I2 : CList}, Shp I1 I2 → keys I1 = keys I2
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨a1, _, a3⟩ => by simp [keys] at *; exact ⟨a1, keys_shp a3⟩

theorem shp_setTok (I : CList) (c : VarId) (t : Nat) : Shp (setTok I c t) I := by
  induction I with
  | nil => trivial
  | cons e I ih =>
    show Shp ((if e.1 == c then (e.1, t, e.2.2) else e) :: setTok I c t) (e :: I)
    split <;> exact ⟨rfl, rfl, ih⟩

theorem shp_restrict (I : CList) (rel : List VarId) :
    Shp (I.map (fun e => if rel.contains e.1 then e else (e.1, 0, e.2.2))) I := by
  induction I with
  | nil => trivial
  | cons e I ih => simp only [List.map_cons]; split <;> exact ⟨rfl, rfl, ih⟩

theorem tokLe_restrict (I : CList) (rel : List VarId) :
    TokLe (I.map (fun e => if rel.contains e.1 then e else (e.1, 0, e.2.2))) I := by
  induction I with
  | nil => trivial
  | cons e I ih => simp only [List.map_cons]; split <;> exact ⟨rfl, rfl, by simp, ih⟩

/-- Lowering the tokens of the (unique) entry `c`. -/
theorem tokLe_setTok_le {I : CList} (hn : (keys I).Nodup) {c : VarId} {t t' : Nat} {i : Nat × VarId}
    (hl : lk I c = some (t, i)) (hle : t' ≤ t) : TokLe (setTok I c t') I := by
  induction I with
  | nil => trivial
  | cons e I ih =>
    obtain ⟨y, ty, iy⟩ := e
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    show TokLe ((if y == c then (y, t', iy) else (y, ty, iy)) :: setTok I c t') ((y, ty, iy) :: I)
    rw [lk_cons] at hl
    by_cases hy : y = c
    · subst hy
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨rfl, rfl, hle, ?_⟩
      have : ∀ e ∈ I, e.1 ≠ y := fun e he h => hn.1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      have hs : setTok I y t' = I := by
        unfold setTok
        conv => rhs; rw [← List.map_id I]
        exact List.map_congr_left (fun e he => by simp [this e he])
      rw [hs]; exact tokLe_refl I
    · rw [ifn hy] at hl
      have : (y == c) = false := by simpa using hy
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, Nat.le_refl _, ih hn.2 hl⟩

/-- Raising the tokens of the (unique) entry `c`. -/
theorem tokLe_setTok_ge {I : CList} (hn : (keys I).Nodup) {c : VarId} {t t' : Nat} {i : Nat × VarId}
    (hl : lk I c = some (t, i)) (hle : t ≤ t') : TokLe I (setTok I c t') := by
  induction I with
  | nil => trivial
  | cons e I ih =>
    obtain ⟨y, ty, iy⟩ := e
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    show TokLe ((y, ty, iy) :: I) ((if y == c then (y, t', iy) else (y, ty, iy)) :: setTok I c t')
    rw [lk_cons] at hl
    by_cases hy : y = c
    · subst hy
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨rfl, rfl, hle, ?_⟩
      have : ∀ e ∈ I, e.1 ≠ y := fun e he h => hn.1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      have hs : setTok I y t' = I := by
        unfold setTok
        conv => rhs; rw [← List.map_id I]
        exact List.map_congr_left (fun e he => by simp [this e he])
      rw [hs]; exact tokLe_refl I
    · rw [ifn hy] at hl
      have : (y == c) = false := by simpa using hy
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, Nat.le_refl _, ih hn.2 hl⟩

/-! ## Usability -/

theorem usableL_mono : ∀ {I I' : CList}, TokLe I I' → ∀ {x : VarId}, usableL I x = true → usableL I' x = true
  | [], [], _, _, h => h
  | (c, t, k, p) :: r, (c', t', k', p') :: r', ⟨e1, e2, e3, e4⟩, x, h => by
    simp only at e1 e2 e3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2; subst e1
    unfold usableL at h ⊢
    by_cases hcx : (c == x) = true
    · rw [ifp hcx] at h ⊢
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true] at h ⊢
      rcases h with ((((h | h) | h) | h) | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (by omega))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h1, usableL_mono e4 h2⟩
    · rw [ifn hcx] at h ⊢; exact usableL_mono e4 h

theorem stableL_shp : ∀ {I I' : CList}, Shp I I' → ∀ (x : VarId), stableL I x = stableL I' x
  | [], [], _, _ => rfl
  | (c, t, k, p) :: r, (c', t', k', p') :: r', ⟨e1, e2, e3⟩, x => by
    simp only at e1 e2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2; subst e1
    simp only [stableL, stableL_shp e3]

theorem usableL_append {x : VarId} : ∀ {l1 : CList} (l2 : CList), x ∉ keys l1 →
    usableL (l1 ++ l2) x = usableL l2 x
  | [], _, _ => rfl
  | (c, t, k, p) :: l1, l2, h => by
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    have : (c == x) = false := by simpa using Ne.symm h.1
    simp only [List.cons_append, usableL, this, Bool.false_eq_true, ↓reduceIte]
    exact usableL_append l2 h.2

theorem stableL_append {x : VarId} : ∀ {l1 : CList} (l2 : CList), x ∉ keys l1 →
    stableL (l1 ++ l2) x = stableL l2 x
  | [], _, _ => rfl
  | (c, t, k, p) :: l1, l2, h => by
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    have : (c == x) = false := by simpa using Ne.symm h.1
    simp only [List.cons_append, stableL, this, Bool.false_eq_true, ↓reduceIte]
    exact stableL_append l2 h.2

/-- Stable classes are usable. -/
theorem usableL_of_stableL : ∀ {I : CList} {x : VarId}, stableL I x = true → usableL I x = true
  | [], _, h => h
  | (c, t, k, p) :: r, x, h => by
    unfold stableL at h; unfold usableL
    by_cases hcx : (c == x) = true
    · rw [ifp hcx] at h ⊢
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true] at h ⊢
      rcases h with ((h | h) | h) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h1, usableL_of_stableL h2⟩
    · rw [ifn hcx] at h ⊢; exact usableL_of_stableL h

theorem setTok_of_not_mem {I : CList} {c : VarId} (t : Nat) (h : c ∉ keys I) : setTok I c t = I := by
  unfold setTok
  conv => rhs; rw [← List.map_id I]
  refine List.map_congr_left (fun e he => ?_)
  have : (e.1 == c) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun e' => h (e' ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  simp [this]

/-! ## The frame's tokens -/

/-- The value of a class: the value of its representative variable. -/
def cv (env : VarEnv) (c : VarId) : Val := (env.lookup? c).getD .unit

/-- The frame's tokens: `t` copies of the value of each class with `t` tokens. -/
def FT (I : CList) (env : VarEnv) : List Val := I.flatMap (fun e => List.replicate e.2.1 (cv env e.1))

theorem FT_cons (e : VarId × CInfo) (I : CList) (env : VarEnv) :
    FT (e :: I) env = List.replicate e.2.1 (cv env e.1) ++ FT I env := by simp [FT]

theorem FT_append (I1 I2 : CList) (env : VarEnv) : FT (I1 ++ I2) env = FT I1 env ++ FT I2 env := by
  simp [FT]

theorem FT_congr {env env' : VarEnv} : ∀ {I : CList}, (∀ c ∈ keys I, cv env c = cv env' c) →
    FT I env = FT I env'
  | [], _ => rfl
  | e :: I, h => by
    rw [FT_cons, FT_cons, h e.1 (List.mem_cons_self), FT_congr (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem pc_FT_tokLe {env : VarEnv} (a : Addr) : ∀ {I I' : CList}, TokLe I I' → pc a (FT I env) ≤ pc a (FT I' env)
  | [], [], _ => Nat.le_refl _
  | e :: I, e' :: I', ⟨h1, _, h3, h4⟩ => by
    rw [FT_cons, FT_cons, pc_append, pc_append, pc_replicate, pc_replicate, h1]
    have := pc_FT_tokLe (env := env) a h4
    split <;> omega

/-- Changing the tokens of the (unique) entry `c` from `t` to `t'`. -/
theorem pc_FT_setTok {env : VarEnv} (a : Addr) {I : CList} (hn : (keys I).Nodup) {c : VarId} {t : Nat}
    {i : Nat × VarId} (hl : lk I c = some (t, i)) (t' : Nat) :
    pc a (FT (setTok I c t') env) + pc a (List.replicate t (cv env c)) =
      pc a (FT I env) + pc a (List.replicate t' (cv env c)) := by
  induction I with
  | nil => cases hl
  | cons e I ih =>
    obtain ⟨y, ty, iy⟩ := e
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    have hs : setTok ((y, ty, iy) :: I) c t' =
        (if y == c then (y, t', iy) else (y, ty, iy)) :: setTok I c t' := rfl
    rw [hs, lk_cons] at *
    by_cases hy : y = c
    · subst hy
      simp only [ifp, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [beq_self_eq_true, ↓reduceIte, FT_cons, pc_append]
      rw [setTok_of_not_mem t' hn.1]; omega
    · rw [ifn hy] at hl
      have : (y == c) = false := by simpa using hy
      simp only [this, Bool.false_eq_true, ↓reduceIte, FT_cons, pc_append]
      have := ih hn.2 hl; omega

/-! ## Well-formed static states -/

/-- Class keys are distinct, are their own representatives, and every variable's class (and
    every derived class's parent) is a key. -/
def SWF (S : OSt) : Prop :=
  (keys S.2.1).Nodup ∧ (∀ c ∈ keys S.2.1, lk S.1 c = some c) ∧
    (∀ x c, lk S.1 x = some c → c ∈ keys S.2.1) ∧ (∀ e ∈ S.2.1, e.2.2.1 = 3 → e.2.2.2 ∈ keys S.2.1)

theorem fresh_eq {S S' : OSt} {x : VarId} {i : CInfo} (h : fresh S x i = some S') :
    lk S.1 x = none ∧ S' = ((x, x) :: S.1, (x, i) :: S.2.1, S.2.2) := by
  unfold fresh at h
  split at h
  · cases h
  · rename_i hn; cases h; exact ⟨by simpa using hn, rfl⟩

theorem not_key_of_fresh {S : OSt} (hW : SWF S) {x : VarId} (hx : lk S.1 x = none) : x ∉ keys S.2.1 :=
  fun hm => by rw [hW.2.1 x hm] at hx; cases hx

theorem swf_fresh {S S' : OSt} (hW : SWF S) {x : VarId} {i : CInfo} (h : fresh S x i = some S')
    (hp : i.2.1 = 3 → i.2.2 ∈ keys S.2.1) : SWF S' := by
  obtain ⟨hx, rfl⟩ := fresh_eq h
  have hxk := not_key_of_fresh hW hx
  refine ⟨?_, fun c hc => ?_, fun y c hy => ?_, fun e he hk => ?_⟩
  · simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hxk, hW.1⟩
  · simp only [keys, List.map_cons, List.mem_cons] at hc
    rw [lk_cons]
    rcases hc with rfl | hc
    · simp
    · have : x ≠ c := fun e => hxk (e ▸ hc)
      rw [ifn this]; exact hW.2.1 c hc
  · rw [lk_cons] at hy
    split at hy
    · cases hy; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hW.2.2.1 y c hy)
  · rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_of_mem _ (hp hk)
    · exact List.mem_cons_of_mem _ (hW.2.2.2 e he hk)

theorem alias_eq {S S' : OSt} {x y : VarId} (h : alias S x y = some S') :
    lk S.1 x = none ∧ ∃ c, lk S.1 y = some c ∧ S' = ((x, c) :: S.1, S.2.1, S.2.2) := by
  unfold alias at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i c hc; cases h; exact ⟨by simpa using hn, c, hc, rfl⟩
    · cases h

theorem swf_alias {S S' : OSt} (hW : SWF S) {x y : VarId} (h : alias S x y = some S') : SWF S' := by
  obtain ⟨hx, c, hc, rfl⟩ := alias_eq h
  have hxk := not_key_of_fresh hW hx
  refine ⟨hW.1, fun c' hc' => ?_, fun z c' hz => ?_, hW.2.2.2⟩
  · have : x ≠ c' := fun e => hxk (e ▸ hc')
    show lk ((x, c) :: S.1) c' = some c'
    rw [lk_cons, ifn this]; exact hW.2.1 c' hc'
  · rw [lk_cons] at hz
    split at hz
    · cases hz; exact hW.2.2.1 y c hc
    · exact hW.2.2.1 z c' hz

theorem swf_setTok {S : OSt} (hW : SWF S) (c : VarId) (t : Nat) : SWF (S.1, setTok S.2.1 c t, S.2.2) := by
  have hk := keys_setTok S.2.1 c t
  refine ⟨hk ▸ hW.1, fun c' hc => hW.2.1 c' (hk ▸ hc), fun x c' h => hk ▸ hW.2.2.1 x c' h,
    fun e he h3 => ?_⟩
  simp only [setTok, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  show _ ∈ keys (setTok S.2.1 c t)
  rw [hk]
  split at h3 <;> split <;> simp_all <;> exact hW.2.2.2 e0 he0 h3

/-- `take` either leaves an immediate class alone or lowers the class's tokens; never kind `1`. -/
theorem take_eq {S S' : OSt} {x : VarId} {n : Nat} (h : take S x n = some S') :
    ∃ c t k p, lk S.1 x = some c ∧ lk S.2.1 c = some (t, k, p) ∧ k ≠ 1 ∧
      ((k = 4 ∧ S' = S) ∨ (k ≠ 4 ∧ n ≤ t ∧ S' = (S.1, setTok S.2.1 c (t - n), S.2.2))) := by
  unfold take at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · cases h
    · rename_i t k p hi
      refine ⟨c, t, k, p, hc, hi, ?_⟩
      by_cases h4 : k = 4
      · subst h4; simp at h; exact ⟨by decide, Or.inl ⟨rfl, h.symm⟩⟩
      · have h4' : (k == 4) = false := by simpa using h4
        simp only [h4', Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : k = 1
        · subst h1; simp at h
        · have h1' : (k == 1) = false := by simpa using h1
          simp only [h1', Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h; exact ⟨h1, Or.inr ⟨h4, by assumption, rfl⟩⟩
          · cases h

theorem give_eq {S S' : OSt} {x : VarId} {n : Nat} (h : give S x n = some S') :
    ∃ c t k p, lk S.1 x = some c ∧ lk S.2.1 c = some (t, k, p) ∧
      (((k = 1 ∨ k = 4) ∧ S' = S) ∨ (k ≠ 1 ∧ k ≠ 4 ∧ S' = (S.1, setTok S.2.1 c (t + n), S.2.2))) := by
  unfold give at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · cases h
    · rename_i t k p hi
      refine ⟨c, t, k, p, hc, hi, ?_⟩
      split at h
      · rename_i hk; cases h; left; simp only [Bool.or_eq_true, beq_iff_eq] at hk; exact ⟨hk, rfl⟩
      · rename_i hk; cases h; right; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hk
        exact ⟨hk.1, hk.2, rfl⟩

end LeanNative.Proofs.Passes.Own
