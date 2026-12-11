import LeanNative.Proofs.Passes.WordPeepholeFacts
import LeanNative.Proofs.Passes.WordPeepholeRules2

/-!
# WordPeephole simulation: environments (`LeanNative.Proofs.Passes.WordPeepholeSimEnv`)

Infrastructure for the `OmniEval` simulation of `WordPeephole.peepholeCode`:

* `Agree B envR envO`: the optimized environment agrees with the reference one on every
  variable below `B = maxVar + 1`. Fresh temporaries live at or above `B`
  (`agree_bind_high`); common bindings keep agreement (`agree_bind`, `agree_foldl_bind`,
  `agree_bindParamList`); reads below `B` agree (`agree_mapM`, `agree_scalars`,
  `agree_evalGuard`);
* `Frame xs env env'`: `env'` differs from `env` at most on `xs`; facts erased for `xs` stay
  sound across such a change (`factsSound_foldl_erase_frame`);
* `foldl max` bounds used to read `Code.maxVar < B` off each constructor;
* `rewriteOp_litThenOp` (the strength-reduced operand is an original argument and the
  temporary is a word literal) and `peepholeCode_mono` (fresh counters only grow).
-/

namespace LeanNative.Proofs.Passes.WordPeepholeSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordPeepholeRules
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## `foldl max` bounds -/

theorem foldl_max_ge_init : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | x :: r, a => Nat.le_trans (Nat.le_max_left a x) (foldl_max_ge_init r (max a x))

theorem le_foldl_max : ∀ {l : List Nat} {x : Nat} (a : Nat), x ∈ l → x ≤ l.foldl max a
  | y :: r, x, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge_init r _)
    · exact Nat.le_trans (le_foldl_max (l := r) (max a y) h) (Nat.le_refl _)

theorem foldl_maxf_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), a ≤ l.foldl (fun acc y => max acc (f y)) a
  | [], _ => Nat.le_refl _
  | x :: r, a => Nat.le_trans (Nat.le_max_left a (f x)) (foldl_maxf_ge_init f r _)

theorem le_foldl_maxf {α : Type} (f : α → Nat) :
    ∀ {l : List α} {x : α} (a : Nat), x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) a
  | y :: r, x, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a (f x)) (foldl_maxf_ge_init f r _)
    · exact le_foldl_maxf f (l := r) (max a (f y)) h

/-! ## Agreement below `B` -/

def Agree (B : Nat) (envR envO : VarEnv) : Prop := ∀ x, x < B → envO.lookup? x = envR.lookup? x

theorem agree_bind {B : Nat} {envR envO : VarEnv} (x : VarId) (v : Val) (hA : Agree B envR envO) :
    Agree B (envR.bind x v) (envO.bind x v) := by
  intro y hy
  rw [lookup_bind, lookup_bind]
  split
  · rfl
  · exact hA y hy

theorem agree_bind_high {B : Nat} {envR envO : VarEnv} {x : VarId} (v : Val) (hx : B ≤ x)
    (hA : Agree B envR envO) : Agree B envR (envO.bind x v) := by
  intro y hy
  have hne : y ≠ x := by omega
  simp only [lookup_bind, hne, ite_false]
  exact hA y hy

theorem agree_foldl_bind {B : Nat} : ∀ (l : List (VarId × Val)) {envR envO : VarEnv},
    Agree B envR envO →
    Agree B (l.foldl (fun e (x, v) => e.bind x v) envR) (l.foldl (fun e (x, v) => e.bind x v) envO)
  | [], _, _, hA => hA
  | (x, v) :: r, _, _, hA => agree_foldl_bind r (agree_bind x v hA)

theorem agree_bindParamList {B : Nat} : ∀ {ps : List Param} {vs : List Val} {envR envO r : VarEnv},
    Agree B envR envO → bindParamList ps vs envR = some r →
    ∃ o, bindParamList ps vs envO = some o ∧ Agree B r o
  | [], [], _, _, _, hA, h => by simp [bindParamList] at h; subst h; exact ⟨_, rfl, hA⟩
  | p :: ps, v :: vs, _, _, _, hA, h => by
    simp only [bindParamList] at h ⊢
    exact agree_bindParamList (agree_bind p.id v hA) h
  | [], _ :: _, _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindParamList] at h

theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: r, h => by
    have h1 : f x = g x := h x (by simp)
    have h2 : r.mapM f = r.mapM g := mapM_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.mapM_cons, h1, h2]

theorem agree_mapM {B : Nat} {envR envO : VarEnv} {xs : List VarId} (hA : Agree B envR envO)
    (hx : ∀ x ∈ xs, x < B) : xs.mapM envO.lookup? = xs.mapM envR.lookup? :=
  mapM_congr fun x hm => hA x (hx x hm)

theorem agree_scalars {B : Nat} {envR envO : VarEnv} {scs : List (VarId × ScalarTy)}
    (hA : Agree B envR envO) (hx : ∀ p ∈ scs, p.1 < B) :
    scs.mapM (fun (x, s) => do
        match ← envO.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) =
    scs.mapM (fun (x, s) => do
        match ← envR.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) :=
  mapM_congr fun p hm => by rcases p with ⟨x, s⟩; simp only [hA x (hx _ hm)]

theorem agree_evalGuard {B : Nat} {envR envO : VarEnv} {h : Heap} (hA : Agree B envR envO) :
    ∀ (g : GuardCond), (∀ x ∈ g.readVars, x < B) → evalGuard g envO h = evalGuard g envR h
  | .constBool _, _ => rfl
  | .varTrue v, hx => by simp only [evalGuard, hA v (hx v (by simp [GuardCond.readVars]))]
  | .wordEq _ a b, hx => by
    simp only [evalGuard, hA a (hx a (by simp [GuardCond.readVars])),
      hA b (hx b (by simp [GuardCond.readVars]))]
  | .wordUlt _ a b, hx => by
    simp only [evalGuard, hA a (hx a (by simp [GuardCond.readVars])),
      hA b (hx b (by simp [GuardCond.readVars]))]
  | .nonZero _ v, hx => by simp only [evalGuard, hA v (hx v (by simp [GuardCond.readVars]))]
  | .hasTag v _, hx => by simp only [evalGuard, hA v (hx v (by simp [GuardCond.readVars]))]
  | .isUniqueObj v, hx => by simp only [evalGuard, hA v (hx v (by simp [GuardCond.readVars]))]
  | .ptrDisjoint a b, hx => by
    simp only [evalGuard, hA a (hx a (by simp [GuardCond.readVars])),
      hA b (hx b (by simp [GuardCond.readVars]))]
  | .conj g1 g2, hx => by
    simp only [evalGuard,
      agree_evalGuard hA g1 (fun x hm => hx x (by simp [GuardCond.readVars, hm])),
      agree_evalGuard hA g2 (fun x hm => hx x (by simp [GuardCond.readVars, hm]))]

/-! ## Frames: which variables an environment change may touch -/

def Frame (xs : List VarId) (env env' : VarEnv) : Prop := ∀ y, y ∉ xs → env'.lookup? y = env.lookup? y

theorem frame_trans {xs : List VarId} {e1 e2 e3 : VarEnv} (h12 : Frame xs e1 e2)
    (h23 : Frame xs e2 e3) : Frame xs e1 e3 := fun y hy => (h23 y hy).trans (h12 y hy)

theorem frame_mono {xs ys : List VarId} {e1 e2 : VarEnv} (hsub : ∀ x ∈ xs, x ∈ ys)
    (h : Frame xs e1 e2) : Frame ys e1 e2 := fun y hy => h y (fun hm => hy (hsub y hm))

theorem frame_bind {xs : List VarId} {x : VarId} (hx : x ∈ xs) (env : VarEnv) (v : Val) :
    Frame xs env (env.bind x v) := by
  intro y hy
  have hne : y ≠ x := fun he => hy (he ▸ hx)
  simp only [lookup_bind, hne, ite_false]

theorem frame_foldl_bind : ∀ (l : List (VarId × Val)) (env : VarEnv),
    Frame (l.map Prod.fst) env (l.foldl (fun e (x, v) => e.bind x v) env)
  | [], env => fun _ _ => rfl
  | (x, v) :: r, env => by
    simp only [List.foldl_cons, List.map_cons]
    exact frame_trans (frame_bind (List.mem_cons_self) env v)
      (frame_mono (fun y hy => List.mem_cons_of_mem _ hy) (frame_foldl_bind r _))

theorem frame_bindParamList : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
    bindParamList ps vs env = some env' → Frame (ps.map (·.id)) env env'
  | [], [], _, _, h => by simp [bindParamList] at h; subst h; exact fun _ _ => rfl
  | p :: ps, v :: vs, env, _, h => by
    simp only [bindParamList] at h
    simp only [List.map_cons]
    exact frame_trans (frame_bind (List.mem_cons_self) env v)
      (frame_mono (fun y hy => List.mem_cons_of_mem _ hy) (frame_bindParamList h))
  | [], _ :: _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, h => by simp [bindParamList] at h

theorem mem_foldl_erase : ∀ {xs : List VarId} {w : WordEnv} {p : VarId × WordFact},
    p ∈ xs.foldl eraseFact w → p ∈ w ∧ ∀ x ∈ xs, p.1 ≠ x ∧ factSafeForDst x p.2 = true
  | [], _, _, h => ⟨h, fun _ hx => absurd hx List.not_mem_nil⟩
  | x :: r, w, p, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := mem_foldl_erase h
    obtain ⟨h3, h4, h5⟩ := mem_eraseFact h1
    refine ⟨h3, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h4, h5⟩
    · exact h2 y hy

theorem factHolds_frame {xs : List VarId} {env env' : VarEnv} {y : VarId} {f : WordFact}
    (hfr : Frame xs env env') (hy : ∀ x ∈ xs, y ≠ x ∧ factSafeForDst x f = true)
    (h : FactHolds env y f) : FactHolds env' y f := by
  have hyn : y ∉ xs := fun hm => (hy y hm).1 rfl
  cases f with
  | constWord s bv => simp only [FactHolds] at h ⊢; rw [hfr y hyn, h]
  | xorPair s a b =>
    have ha : a ∉ xs := fun hm => by have := (hy a hm).2; simp [factSafeForDst] at this
    have hb : b ∉ xs := fun hm => by have := (hy b hm).2; simp [factSafeForDst] at this
    obtain ⟨va, vb, h1, h2, h3⟩ := h
    exact ⟨va, vb, by rw [hfr a ha, h1], by rw [hfr b hb, h2], by rw [hfr y hyn, h3]⟩
  | bitNot s a =>
    have ha : a ∉ xs := fun hm => by have := (hy a hm).2; simp [factSafeForDst] at this
    obtain ⟨va, h1, h3⟩ := h
    exact ⟨va, by rw [hfr a ha, h1], by rw [hfr y hyn, h3]⟩
  | arithNeg s a =>
    have ha : a ∉ xs := fun hm => by have := (hy a hm).2; simp [factSafeForDst] at this
    obtain ⟨va, h1, h3⟩ := h
    exact ⟨va, by rw [hfr a ha, h1], by rw [hfr y hyn, h3]⟩

/-- Facts erased for `xs` survive any environment change confined to `xs`. -/
theorem factsSound_foldl_erase_frame {xs : List VarId} {w : WordEnv} {env env' : VarEnv}
    (hF : FactsSound w env) (hfr : Frame xs env env') : FactsSound (xs.foldl eraseFact w) env' := by
  intro p hp
  obtain ⟨hm, hx⟩ := mem_foldl_erase hp
  exact factHolds_frame hfr hx (hF p hm)

/-- Rebinding a variable to its current value changes no lookup. -/
theorem frame_bind_same {env : VarEnv} {x : VarId} {v : Val} (hx : env.lookup? x = some v) :
    Frame [] env (env.bind x v) := by
  intro y _
  rw [lookup_bind]
  split
  · subst_vars; exact hx.symm
  · rfl

/-! ## Facts about the pass itself -/

theorem copy_inv {w v : Val} {h : Heap} (hE : evalPrimOp .copy [w] h = some v) : v = w := by
  simp only [evalPrimOp] at hE
  split at hE
  · cases hE; rfl
  · cases hE

/-- Strength reduction only ever reads an original argument and a word literal. -/
theorem rewriteOp_litThenOp {wenv : WordEnv} {op : PrimOp} {args : List VarId} {l : Lit}
    {o : PrimOp} {a : VarId} (h : rewriteOp wenv op args = .litThenOp l o a) :
    a ∈ args ∧ ∃ s bv, l = .word s bv := by
  unfold rewriteOp at h
  repeat' (first | split at h | (simp only [RewrittenStep.litThenOp.injEq] at h))
  all_goals first
    | (cases h; done)
    | (obtain ⟨rfl, rfl, rfl⟩ := h; simp)

-- Fresh-temporary counters only grow.
mutual
theorem peepholeCode_mono : ∀ (w : WordEnv) (nv : Nat) (c : Code), nv ≤ (peepholeCode w nv c).2
  | w, nv, .letLit dst ty lit k => by
    simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .letOp dst ty op args k => by
    simp only [peepholeCode]
    split
    · exact peepholeCode_mono _ _ k
    · exact peepholeCode_mono _ _ k
    · exact Nat.le_trans (Nat.le_succ nv) (peepholeCode_mono _ _ k)
    · exact Nat.le_trans (Nat.le_succ nv) (peepholeCode_mono _ _ k)
    · exact peepholeCode_mono _ _ k
  | w, nv, .alloc dst tag objs scs k => by simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .reuse dst slot tag objs scs k => by simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .rcInc src n k => by simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .rcDec src n k => by simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .call dst ty fn args k => by simp only [peepholeCode]; exact peepholeCode_mono _ _ k
  | w, nv, .cases scrut alts d => by
    simp only [peepholeCode]
    exact Nat.le_trans (peepholeAltList_mono w nv alts) (peepholeOpt_mono _ _ d)
  | w, nv, .jp id params body k => by
    simp only [peepholeCode]
    exact Nat.le_trans (peepholeCode_mono _ nv body) (peepholeCode_mono _ _ k)
  | w, nv, .jmp id args => by simp only [peepholeCode]; exact Nat.le_refl _
  | w, nv, .guard cond fast rf => by
    simp only [peepholeCode]
    exact Nat.le_trans (peepholeCode_mono _ nv fast) (peepholeCode_mono _ _ rf)
  | w, nv, .ret src => by simp only [peepholeCode]; exact Nat.le_refl _
  | w, nv, .unreachable => by simp only [peepholeCode]; exact Nat.le_refl _

theorem peepholeAlt_mono : ∀ (w : WordEnv) (nv : Nat) (a : Alt Code), nv ≤ (peepholeAlt w nv a).2
  | w, nv, .ctorAlt tag ob sb body => by simp only [peepholeAlt]; exact peepholeCode_mono _ _ body
  | w, nv, .litAlt l body => by simp only [peepholeAlt]; exact peepholeCode_mono _ _ body

theorem peepholeAltList_mono : ∀ (w : WordEnv) (nv : Nat) (as : List (Alt Code)),
    nv ≤ (peepholeAltList w nv as).2
  | w, nv, [] => by simp only [peepholeAltList]; exact Nat.le_refl _
  | w, nv, a :: r => by
    simp only [peepholeAltList]
    exact Nat.le_trans (peepholeAlt_mono w nv a) (peepholeAltList_mono _ _ r)

theorem peepholeOpt_mono : ∀ (w : WordEnv) (nv : Nat) (d : Option Code), nv ≤ (peepholeOpt w nv d).2
  | w, nv, none => by simp only [peepholeOpt]; exact Nat.le_refl _
  | w, nv, some d => by simp only [peepholeOpt]; exact peepholeCode_mono _ _ d
end

end LeanNative.Proofs.Passes.WordPeepholeSim
