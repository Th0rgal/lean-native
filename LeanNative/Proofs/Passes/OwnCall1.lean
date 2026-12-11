import LeanNative.Proofs.Passes.OwnJmp4

/-!
# Calls: the callee's precondition (`LeanNative.Proofs.Passes.OwnCall1`)

`CallPre ps vs h R` is what a caller with credit `R` guarantees a callee with parameters `ps` and
arguments `vs`: the heap is RC-faithful for `R` plus the owned arguments, fields are shaped,
scalar arguments are not pointers, object arguments are shaped, and borrowed ones are reachable
from `R`. The same predicate is the precondition of the external-call hypothesis (`OwnPass`).

* `call_pre`: a checked call site establishes it, with `R ++ FT S1 env` (the caller's credit plus
  every token it keeps) as the callee's credit;
* `finv_entry`: it gives the callee's frame invariant on its parameter environment.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-- **The callee's precondition.** -/
def CallPre (ps : List Param) (vs : List Val) (h : Heap) (R : List Val) : Prop :=
  ps.length = vs.length ∧ RcInv h (R ++ ownedArgs ps vs) ∧ HeapShaped h ∧
    ∀ p v, (p, v) ∈ ps.zip vs →
      (p.ty ≠ .obj → ∀ a, v ≠ .ptr a) ∧ (p.ty = .obj → ObjShaped v) ∧
      (p.ty = .obj → p.borrow = true → ∀ a, v = .ptr a → Reach R h a)

theorem mem_zip3_of {α β γ : Type} : ∀ {l1 : List α} {l2 : List β} {l3 : List γ} {a : α} {c : γ},
    (a, c) ∈ l1.zip l3 → l1.length = l2.length → ∃ b, (a, (b, c)) ∈ l1.zip (l2.zip l3)
  | x :: l1, y :: l2, z :: l3, a, c, hm, hl => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm ⊢
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨y, .inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨b, hb⟩ := mem_zip3_of hm (by simpa using hl)
      exact ⟨b, .inr hb⟩
  | [], _, _, _, _, hm, _ => by simp at hm
  | _ :: _, _, [], _, _, hm, _ => by simp at hm
  | _ :: _, [], _ :: _, _, _, _, hl => by simp at hl

theorem argsBorrowOK_mem {S : OSt} : ∀ {ps : List Param} {xs : List VarId},
    argsBorrowOK S ps xs = true → ∀ p x, (p, x) ∈ ps.zip xs → p.ty = .obj → p.borrow = true →
      varU S x = true ∧ varAny S x = false
  | [], _, _, _, _, hm, _, _ => by simp at hm
  | _ :: _, [], _, _, _, hm, _, _ => by simp at hm
  | q :: ps, y :: xs, h, p, x, hm, ht, hb => by
    simp only [argsBorrowOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hc : (p.ty == .obj) = true ∧ p.borrow = true := ⟨(ty_eq_obj _).mpr ht, hb⟩
      rw [ifp hc] at h
      simpa using h.1
    · exact argsBorrowOK_mem h.2 p x hm ht hb

/-- **A checked call site establishes the callee's precondition**, and the caller's frame
    invariant after paying. -/
theorem call_pre {S S1 : OSt} {R : List Val} {env : VarEnv} {h : Heap} {ps : List Param}
    {args : List VarId} {vs : List Val} (hF : FInv S R env h) (hpay : payArgs S ps args = some S1)
    (hm : args.mapM env.lookup? = some vs) (hbo : argsBorrowOK S1 ps args = true) :
    CallPre ps vs h (R ++ FT S1.2.1 env) ∧ FInv S1 R env h ∧ TokLe S1.2.1 S.2.1 ∧ S1.1 = S.1 ∧
      S1.2.2 = S.2.2 := by
  have hF' := hF
  obtain ⟨hW0, hN, hC, hU, hI, hS, hK⟩ := hF
  obtain ⟨e11, e12, hW1, hTL, hpc, hobj, hnp⟩ := payArgs_spec hW0 hK hC hpay hm
  have hKS1 : KindL R h env S1.2.1 := kindL_tokLe hTL hK
  have hl1 := payArgs_length hpay
  have hl2 := mapM_length' hm
  refine ⟨⟨hl1.trans hl2, rcInv_sub hI (fun a => by have := hpc a; simp only [pc_append] at this ⊢; omega),
    hS, fun p v hpv => ?_⟩, ⟨hW1, e11 ▸ hN, fun x c hx => hC x c (e11 ▸ hx), fun x hx => hU x (e11 ▸ hx),
    rcInv_sub hI (fun a => by have := hpc a; simp only [pc_append] at this ⊢; omega), hS, hKS1⟩, hTL, e11, e12⟩
  obtain ⟨x, hpxv⟩ := mem_zip3_of hpv hl1
  obtain ⟨hpx, -⟩ := mem_zip3 hpxv
  have hxv : env.lookup? x = some v := mapM_lookup_mem hm x v (List.of_mem_zip hpxv).2
  refine ⟨fun ht => nonptr_of_varNonPtr hF' (hnp p x hpx ht) hxv, fun ht => ?_, fun ht hb a ha => ?_⟩
  · cases hbw : p.borrow
    · exact hobj p v hpv ht hbw
    · exact objShaped_of_varAny hF' e11 hKS1 (argsBorrowOK_mem hbo p x hpx ht hbw).2 hxv
  · have hu := (argsBorrowOK_mem hbo p x hpx ht hb).1
    unfold varU at hu
    split at hu
    · rename_i c hc
      rw [e11] at hc
      have hcv : cv env c = .ptr a := by rw [← ha]; exact Option.some.inj ((lookup_cv hF' hc).symm.trans hxv)
      exact usable_reach' hKS1 hu a hcv
    · cases hu

/-- **The callee's frame invariant** on its parameter environment. -/
theorem finv_entry {ps : List Param} {vs : List Val} {h : Heap} {R : List Val} {Sc : OSt} {env : VarEnv}
    (hC : CallPre ps vs h R) (hbp : bindParams ([], [], []) ps = some Sc)
    (hbl : bindParamList ps vs [] = some env) : FInv Sc R env h := by
  obtain ⟨hl, hI, hS, hP⟩ := hC
  have hW0 : SWF (([] : List (VarId × VarId)), ([] : CList), ([] : List JEnt)) :=
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
      fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨hb1, hb2, -, hWb, hnd, -⟩ := bindParams_spec hW0 hbp
  have hvp : ∀ p v, (p, v) ∈ ps.zip vs → cv env p.id = v := fun p v hpv => by
    unfold cv; rw [bpl_mem hbl hnd p v hpv]; rfl
  simp only [List.append_nil] at hb1 hb2
  refine ⟨hWb, ?_, fun x c hx => ?_, fun x hx => ?_, ?_, hS, ?_⟩
  · rw [hb1]; simp only [keys, List.map_reverse, List.map_map]
    exact (List.reverse_perm _).nodup_iff.mpr hnd
  · rw [hb1] at hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lk hx))
    simp only [Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨v, hv⟩ := bpl_some hbl p.id (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨v, hv, by unfold cv; rw [hv]; rfl⟩
  · rw [hb1] at hx
    have hxp : x ∉ ps.map (·.id) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact lk_ne_none_of_mem (e := (p.id, p.id)) (List.mem_reverse.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hx
    rw [bpl_notin hbl hxp]; rfl
  · refine rcInv_sub hI (fun a => ?_)
    rw [hb2, pc_append, pc_append, pc_FT_reverse, pc_FT_params a hvp hl]
    exact Nat.le_refl _
  · rw [hb2, ← List.append_nil (List.reverse _)]
    refine kindL_append_left (I := []) (R := R) (h := h) (env := env) trivial (fun e he => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    obtain ⟨v, hpv⟩ := mem_zip_of_mem hp hl
    obtain ⟨h1, h2, h3⟩ := hP p v hpv
    exact ⟨pInfo_kind p, kone_param (hvp p v hpv) h1 h2 h3⟩

end LeanNative.Proofs.Passes.Own
