import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Word normalization is an `OmniEval` invariant (`LeanNative.Proofs.Passes.ValNorm`)

Several default passes replace an operation whose result is re-clamped (`x + 0`, `x * 1`,
`unbox (box x)`, `~~~(~~~x)`, …) by `copy x`. That is only sound when `x` already holds a
clamped word, because `matchCases` compares `Val`s exactly
(`addZeroCases_unnormalized_not_refines` in `ValNormPost.lean` is the concrete
counterexample). This file:

* defines `ValNorm`, `EnvNorm`, `HeapNorm`, `JpsNorm` and the oracle condition `ExtNorm`;
* proves that every primitive, heap and pattern-matching step preserves them
  (`evalPrimOp_norm`, `heapAlloc_norm`, `heapRcInc_norm`, `heapRcDec_norm`, `heapReuse_norm`);
* `OmniEval.norm_post` (in `ValNormPost.lean`) lifts these to whole executions.
-/

namespace LeanNative.Proofs.Passes.ValNorm

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- A runtime value is normalized when every word is already clamped to its scalar width. -/
def ValNorm : Val → Prop
  | .word s b => s.clamp b = b
  | .imm _ | .ptr _ | .unit => True

theorem clamp_clamp (s : ScalarTy) (b : BitVec 64) : s.clamp (s.clamp b) = s.clamp b := by
  simp [ScalarTy.clamp, BitVec.and_assoc]

theorem valNorm_word_clamp (s : ScalarTy) (b : BitVec 64) : ValNorm (.word s (s.clamp b)) :=
  clamp_clamp s b

theorem valNorm_word_zero (s : ScalarTy) : ValNorm (.word s 0#64) := by
  simp [ValNorm, ScalarTy.clamp]

theorem valNorm_bool (c : Bool) (s : ScalarTy) (hs : s = .i1 ∨ s = .i8) :
    ValNorm (.word s (if c then 1#64 else 0#64)) := by
  simp only [ValNorm]
  rcases hs with rfl | rfl <;> cases c <;> decide

theorem clamp_intMin (s : ScalarTy) : s.clamp s.intMin64 = s.intMin64 := by
  cases s <;> decide

theorem lookupScalarAtByte_clamp : ∀ (off : Nat) (s : ScalarTy) (l : List (ScalarTy × BitVec 64))
    (bv : BitVec 64), lookupScalarAtByte? off s l = some bv → s.clamp bv = bv
  | _, _, [], _, h => by simp [lookupScalarAtByte?] at h
  | 0, s, (s', b) :: _, bv, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h; exact clamp_clamp s b
    · cases h
  | off + 1, s, (s', b) :: rest, bv, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h
    · exact lookupScalarAtByte_clamp _ s rest bv h

/-- Every value stored in a live heap cell is normalized. -/
def HeapNorm (h : Heap) : Prop := ∀ c ∈ h.cells, ∀ v ∈ c.2.objs, ValNorm v

theorem lookup_mem {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    (a, o) ∈ h.cells := by
  unfold Heap.lookup? at hl
  split at hl
  · rename_i o' hf
    split at hl
    · cases hl
      have := List.mem_of_find?_eq_some hf
      have ha := List.find?_some hf
      simp at ha
      rw [ha] at this; exact this
    · cases hl
  · cases hl

theorem evalPrimOp_norm {op : PrimOp} {args : List Val} {h : Heap} {v : Val}
    (hA : ∀ a ∈ args, ValNorm a) (hH : HeapNorm h) (hE : evalPrimOp op args h = some v) :
    ValNorm v := by
  unfold evalPrimOp at hE
  split at hE
  all_goals (repeat' split at hE)
  all_goals (repeat' split at hE)
  all_goals (repeat' split at hE)
  all_goals (try simp only [Option.some.injEq] at hE)
  all_goals (try subst hE)
  all_goals first
    | exact valNorm_word_clamp _ _
    | exact valNorm_word_zero _
    | trivial
    | exact clamp_intMin _
    | (simp only [ValNorm]; decide)
    | (apply valNorm_bool; simp; done)
    | (simp only [ValNorm]; split <;> first | exact clamp_clamp _ _ | simp [ScalarTy.clamp]; done)
    | (apply hA; simp; done)
    | (revert hE; split
       · intro hE; cases hE; first | exact valNorm_word_zero _ | exact valNorm_word_clamp _ _
       · split <;> intro hE <;> cases hE <;>
           first | exact clamp_intMin _ | exact valNorm_word_zero _ | exact valNorm_word_clamp _ _)
    | (obtain ⟨o, hl, ho⟩ := Option.bind_eq_some_iff.mp hE
       exact hH _ (lookup_mem hl) v (List.mem_of_getElem? ho))
    | (obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp hE
       first | exact valNorm_word_clamp _ _ | (apply valNorm_bool; simp))
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hE
       obtain ⟨o, -, hE⟩ := hE
       split at hE
       · cases hE
       · obtain ⟨bv, hbv, hE⟩ := Option.bind_eq_some_iff.mp hE
         cases hE
         exact lookupScalarAtByte_clamp _ _ _ _ hbv)


/-! ## Environments -/

/-- Every value bound in a variable environment is normalized. -/
def EnvNorm (env : VarEnv) : Prop := ∀ p ∈ env, ValNorm p.2

theorem lookup_norm {env : VarEnv} {x : VarId} {v : Val} (hN : EnvNorm env)
    (hl : env.lookup? x = some v) : ValNorm v := by
  unfold VarEnv.lookup? at hl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hN p (List.mem_of_find?_eq_some hp)

theorem bind_norm {env : VarEnv} {x : VarId} {v : Val} (hN : EnvNorm env) (hv : ValNorm v) :
    EnvNorm (env.bind x v) := by
  intro p hp
  unfold VarEnv.bind at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact hN p ((List.mem_filter.mp hp).1)

theorem mapM_norm {env : VarEnv} (hN : EnvNorm env) :
    ∀ {xs : List VarId} {vs : List Val}, xs.mapM env.lookup? = some vs → ∀ v ∈ vs, ValNorm v
  | [], vs, h => by simp at h; subst h; simp
  | x :: xs, vs, h => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact lookup_norm hN hv
    · exact mapM_norm hN hr w hw

theorem bindParamList_norm :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, (∀ v ∈ vs, ValNorm v) →
      EnvNorm env → bindParamList ps vs env = some env' → EnvNorm env'
  | [], [], _, _, _, hN, h => by simp [bindParamList] at h; subst h; exact hN
  | [], _ :: _, _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindParamList] at h
  | p :: ps, v :: vs, env, env', hv, hN, h => by
    simp only [bindParamList] at h
    exact bindParamList_norm (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (bind_norm hN (hv v (List.mem_cons_self ..))) h

theorem foldl_bind_norm :
    ∀ (l : List (VarId × Val)) (env : VarEnv), EnvNorm env → (∀ p ∈ l, ValNorm p.2) →
      EnvNorm (l.foldl (fun e (x, v) => e.bind x v) env)
  | [], _, hN, _ => hN
  | p :: l, env, hN, hl => by
    simp only [List.foldl_cons]
    exact foldl_bind_norm l _ (bind_norm hN (hl p (List.mem_cons_self ..)))
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-! ## Heaps -/

theorem writeCell_norm {h : Heap} {a : Addr} {o : HeapObj} (hH : HeapNorm h)
    (ho : ∀ v ∈ o.objs, ValNorm v) : HeapNorm (h.writeCell a o) := by
  intro c hc
  simp only [Heap.writeCell] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ho
  · exact hH c ((List.mem_filter.mp hc).1)

theorem eraseCell_norm {h : Heap} {a : Addr} (hH : HeapNorm h) : HeapNorm (h.eraseCell a) :=
  fun c hc => hH c ((List.mem_filter.mp hc).1)

theorem lookup_objs_norm {h : Heap} {a : Addr} {o : HeapObj} (hH : HeapNorm h)
    (hl : h.lookup? a = some o) : ∀ v ∈ o.objs, ValNorm v :=
  hH _ (lookup_mem hl)

theorem heapAlloc_norm {h h' : Heap} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hH : HeapNorm h) (ho : ∀ w ∈ objs, ValNorm w)
    (hA : heapAlloc h tag objs scs = some (v, h')) : ValNorm v ∧ HeapNorm h' := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    exact ⟨trivial, fun c hc => writeCell_norm hH ho c hc⟩

theorem heapRcInc_norm {h h' : Heap} {v : Val} {n : Nat} (hH : HeapNorm h)
    (hI : heapRcInc h v n = some h') : HeapNorm h' := by
  unfold heapRcInc at hI
  repeat' split at hI
  all_goals (try (cases hI; exact hH))
  all_goals (try cases hI)
  rename_i o hl
  exact writeCell_norm hH (fun w hw => lookup_objs_norm hH hl w hw)

theorem heapRcDec_norm_step (fuel : Nat)
    (prev : ∀ f, fuel = f + 1 → ∀ (h : Heap) (vs : List Val) (h' : Heap), HeapNorm h →
      heapRcDecList f h vs = some h' → HeapNorm h') :
    (∀ (h : Heap) (v : Val) (n : Nat) (h' : Heap), HeapNorm h →
      heapRcDecAux fuel h v n = some h' → HeapNorm h') ∧
    (∀ (h : Heap) (vs : List Val) (h' : Heap), HeapNorm h →
      heapRcDecList fuel h vs = some h' → HeapNorm h') := by
  have hAux : ∀ (h : Heap) (v : Val) (n : Nat) (h' : Heap), HeapNorm h →
      heapRcDecAux fuel h v n = some h' → HeapNorm h' := by
    intro h v n h' hH hD
    match v, n with
    | _, 0 =>
      simp only [heapRcDecAux] at hD
      split at hD
      · cases hD; exact hH
      · cases hD
    | .word _ _, _ + 1 => simp only [heapRcDecAux] at hD; cases hD; exact hH
    | .imm _, _ + 1 => simp only [heapRcDecAux] at hD; cases hD; exact hH
    | .unit, _ + 1 => simp only [heapRcDecAux] at hD; cases hD; exact hH
    | .ptr a, n + 1 =>
      simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at hD
      obtain ⟨o, hl, hD⟩ := hD
      split at hD
      · cases hD
      · split at hD
        · cases hD; exact writeCell_norm hH (fun w hw => lookup_objs_norm hH hl w hw)
        · revert hD
          match fuel, prev with
          | 0, _ => intro hD; cases hD
          | f + 1, prev =>
            intro hD
            exact prev f rfl _ _ _ (eraseCell_norm hH) hD
  refine ⟨hAux, ?_⟩
  intro h vs
  induction vs generalizing h with
  | nil => intro h' hH hD; simp [heapRcDecList] at hD; subst hD; exact hH
  | cons v vs ih =>
    intro h' hH hD
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hD
    obtain ⟨h1, h1e, hD⟩ := hD
    exact ih h1 h' (hAux h v 1 h1 hH h1e) hD

theorem heapRcDec_norm_aux (fuel : Nat) :
    (∀ (h : Heap) (v : Val) (n : Nat) (h' : Heap), HeapNorm h →
      heapRcDecAux fuel h v n = some h' → HeapNorm h') ∧
    (∀ (h : Heap) (vs : List Val) (h' : Heap), HeapNorm h →
      heapRcDecList fuel h vs = some h' → HeapNorm h') := by
  induction fuel with
  | zero => exact heapRcDec_norm_step 0 (fun f hf => absurd hf (Nat.succ_ne_zero f).symm)
  | succ f ih =>
    exact heapRcDec_norm_step (f + 1) (fun f' hf => by
      have : f = f' := Nat.succ.inj hf
      subst this; exact ih.2)

theorem heapRcDec_norm {h h' : Heap} {v : Val} {n : Nat} (hH : HeapNorm h)
    (hD : heapRcDec h v n = some h') : HeapNorm h' :=
  (heapRcDec_norm_aux _).1 _ _ _ _ hH hD

theorem heapReuse_norm {h h' : Heap} {sv : Val} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hH : HeapNorm h) (ho : ∀ w ∈ objs, ValNorm w)
    (hR : heapReuse h sv tag objs scs = some (v, h')) : ValNorm v ∧ HeapNorm h' := by
  unfold heapReuse at hR
  split at hR
  · exact heapAlloc_norm hH ho hR
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hR
    obtain ⟨o, hl, hR⟩ := hR
    split at hR
    · obtain ⟨hD, hDe, hR⟩ := Option.bind_eq_some_iff.mp hR
      have hDn := (heapRcDec_norm_aux _).2 _ _ _ (eraseCell_norm hH) hDe
      split at hR
      · cases hR
      · split at hR
        · simp only [Option.some.injEq, Prod.mk.injEq] at hR
          obtain ⟨rfl, rfl⟩ := hR
          exact ⟨trivial, writeCell_norm hDn ho⟩
        · exact heapAlloc_norm hDn ho hR
    · obtain ⟨hD, hDe, hR⟩ := Option.bind_eq_some_iff.mp hR
      exact heapAlloc_norm (heapRcDec_norm hH hDe) ho hR
  · cases hR

end LeanNative.Proofs.Passes.ValNorm
