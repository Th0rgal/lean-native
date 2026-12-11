import LeanNative.Proofs.Passes.OwnSim

/-!
# The ownership pass theorem: entry (`LeanNative.Proofs.Passes.OwnPass1`)

`callAdm` is `ownAdm` plus two entry conditions the simulation needs:

* `HeapShaped h`: every field is a pointer or an immediate. Without it a word projected out of a
  cell is typed `obj`, so Perceus may fuse its `dec` into a `reuse` that is stuck on a word;
* the environment binds exactly the parameters, as `bindParamList ps vs []` does at every call.

`finv_adm` gives the frame invariant at entry; `obsEquiv_of_fixed` is `obsEquiv_of_heapRel` for
roots fixed by the final renaming instead of roots below `n₀`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines

/-- **The admission of `perceus_modRefines_of_own`.** -/
def callAdm : DeclAdmitted := fun fn ps roots env h =>
  ownAdm fn ps roots env h ∧ HeapShaped h ∧ (∀ x, x ∉ ps.map (·.id) → env.lookup? x = none) ∧
    ∀ p ∈ ps, env.lookup? p.id ≠ none

theorem lookup_cv_of_ne {env : VarEnv} {x : VarId} (h : env.lookup? x ≠ none) :
    env.lookup? x = some (cv env x) := by
  unfold cv; cases hx : env.lookup? x
  · exact absurd hx h
  · rfl

theorem mem_zip_map {f : Param → Val} : ∀ {ps : List Param} {p : Param} {v : Val},
    (p, v) ∈ ps.zip (ps.map f) → v = f p
  | [], _, _, h => by simp at h
  | q :: ps, p, v, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact mem_zip_map h

theorem ownedArgs_map {env : VarEnv} : ∀ {ps : List Param}, (∀ p ∈ ps, env.lookup? p.id ≠ none) →
    ownedArgs ps (ps.map (fun p => cv env p.id)) = ownedVals ps env
  | [], _ => rfl
  | p :: ps, hb => by
    have hl := lookup_cv_of_ne (hb p List.mem_cons_self)
    have ih := ownedArgs_map (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, ownedArgs, ownedVals, List.filterMap_cons] at ih ⊢
    rw [ih]
    by_cases hc : (p.ty == .obj && !p.borrow) = true
    · simp [hc, hl]
    · simp [hc]

/-- **The frame invariant at entry.** -/
theorem finv_adm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv} {h : Heap} {Sc : OSt}
    (hA : callAdm fn ps roots env h) (hbp : bindParams ([], [], []) ps = some Sc) :
    ∃ R, FInv Sc R env h ∧ ∀ r ∈ roots, Reach R h r := by
  obtain ⟨⟨-, -, -, R, hI, hrR, hbor, hsc, hobj⟩, hS, hunb, hbnd⟩ := hA
  refine ⟨R, ?_, hrR⟩
  have hW0 : SWF (([] : List (VarId × VarId)), ([] : CList), ([] : List JEnt)) :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
      fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨hb1, hb2, -, hWb, hnd, -⟩ := bindParams_spec hW0 hbp
  simp only [List.append_nil] at hb1 hb2
  refine ⟨hWb, ?_, fun x c hx => ?_, fun x hx => ?_, ?_, hS, ?_⟩
  · rw [hb1]; simp only [keys, List.map_reverse, List.map_map]
    exact (List.reverse_perm _).nodup_iff.mpr hnd
  · rw [hb1] at hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lk hx))
    simp only [Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
    exact ⟨_, lookup_cv_of_ne (hbnd p hp), rfl⟩
  · rw [hb1] at hx
    refine hunb x fun hm => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact lk_ne_none_of_mem (e := (p.id, p.id)) (List.mem_reverse.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hx
  · refine rcInv_sub hI (fun a => ?_)
    rw [hb2, pc_append, pc_append, pc_FT_reverse, ← ownedArgs_map hbnd,
      pc_FT_params a (fun p v hpv => (mem_zip_map hpv).symm) (by simp)]
    exact Nat.le_refl _
  · rw [hb2, ← List.append_nil (List.reverse _)]
    refine kindL_append_left (I := []) (R := R) (h := h) (env := env) trivial (fun e he => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    have hl := lookup_cv_of_ne (hbnd p hp)
    refine ⟨pInfo_kind p, kone_param rfl (fun ht a e => hsc p hp (by simp only [bne, (ty_eq_obj_false _).mpr ht, Bool.not_false]) a (e ▸ hl))
      (fun ht => hobj p hp ((ty_eq_obj _).mpr ht) _ hl) (fun ht hb a e => ?_)⟩
    exact hbor p hp (by rw [Bool.and_eq_true]; exact ⟨(ty_eq_obj _).mpr ht, hb⟩) a (e ▸ hl)

theorem heapRel_zero {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) : HeapRel 0 ρ hR hO :=
  ⟨H.1, fun _ _ _ h => by rcases h with h | h <;> exact absurd h (Nat.not_lt_zero _), Nat.zero_le _, Nat.zero_le _, H.2.2.2.2⟩

theorem obsEquiv_of_fixed {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {v w : Val}
    (hv : ValRel ρ v w) {roots : List Addr} (hroots : ∀ r ∈ roots, ρ r = some r) :
    ObsEquiv roots v hR w hO := by
  unfold ObsEquiv observe
  rw [denote_rel H hv]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hf := hroots r hr
  rw [H.isLive_eq hf, denote_rel H (v := .ptr r) (w := .ptr r) ⟨r, hf, rfl⟩]

end LeanNative.Proofs.Passes.Own
