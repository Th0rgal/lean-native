import LeanNative.Proofs.Passes.OwnJmp1

/-!
# The body's frame invariant at a jump (`LeanNative.Proofs.Passes.OwnJmp2`)

`finv_body`: after paying for the arguments, the join-point body starts with the frame invariant
for its parameters and its restricted defining classes, under the credit `R ++ L`, where `L` holds
every token of the jumping frame the body does not receive.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem mem_zip_of_mem {α β : Type} : ∀ {l1 : List α} {l2 : List β} {a : α}, a ∈ l1 →
    l1.length = l2.length → ∃ b, (a, b) ∈ l1.zip l2
  | x :: l1, y :: l2, a, hm, hl => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_mem hm (by simpa using hl)
      exact ⟨b, List.mem_cons_of_mem _ hb⟩
  | [], _, _, hm, _ => absurd hm List.not_mem_nil
  | _ :: _, [], _, _, hl => by simp at hl

theorem mem_zip3 {α β γ : Type} : ∀ {l1 : List α} {l2 : List β} {l3 : List γ} {a : α} {b : β} {c : γ},
    (a, (b, c)) ∈ l1.zip (l2.zip l3) → (a, b) ∈ l1.zip l2 ∧ (a, c) ∈ l1.zip l3
  | x :: l1, y :: l2, z :: l3, a, b, c, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm ⊢
    rcases hm with ⟨rfl, rfl, rfl⟩ | hm
    · exact ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · have := mem_zip3 hm; exact ⟨.inr this.1, .inr this.2⟩
  | [], _, _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, _, hm => by simp at hm
  | _ :: _, _ :: _, [], _, _, _, hm => by simp at hm

theorem mapM_lookup_mem {env : VarEnv} : ∀ {xs : List VarId} {vs : List Val},
    xs.mapM env.lookup? = some vs → ∀ x v, (x, v) ∈ xs.zip vs → env.lookup? x = some v
  | [], _, _, _, _, hm => by simp at hm
  | x :: xs, vs, h, y, u, hm => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hv
    · exact mapM_lookup_mem hr y u hm

theorem mapM_length' {env : VarEnv} : ∀ {xs : List VarId} {vs : List Val},
    xs.mapM env.lookup? = some vs → xs.length = vs.length
  | [], vs, h => by simp at h; subst h; rfl
  | x :: xs, vs, h => by
    obtain ⟨v, vs', -, hr, rfl⟩ := mapM_cons_some h
    simp [mapM_length' hr]

theorem payArgs_length : ∀ {S S1 : OSt} {ps : List Param} {xs : List VarId},
    payArgs S ps xs = some S1 → ps.length = xs.length
  | _, _, [], [], _ => rfl
  | S, S1, p :: ps, x :: xs, h => by
    unfold payArgs at h
    split at h
    · split at h
      · simp [payArgs_length h]
      · cases h
    · split at h
      · simp [payArgs_length h]
      · split at h
        · simp [payArgs_length h]
        · cases h
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [payArgs] at h

theorem lk_some_of_mem_keys {α : Type} {l : List (VarId × α)} {x : VarId} (h : x ∈ keys l) :
    ∃ v, lk l x = some v := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  cases hl : lk l e.1 with
  | none => exact absurd hl (lk_ne_none_of_mem he)
  | some v => exact ⟨v, rfl⟩

theorem lk_suffix {α : Type} {P L : List (VarId × α)} (hn : (keys (P ++ L)).Nodup) {x : VarId} {c : α}
    (h : lk L x = some c) : lk (P ++ L) x = some c := by
  rw [keys_append, List.nodup_append] at hn
  have hx := mem_keys_of_lk h
  rw [lk_append_right (fun hm => hn.2.2 x hm x hx rfl)]; exact h

theorem bpl_some : ∀ {ps : List Param} {vs : List Val} {cap env' : VarEnv},
    bindParamList ps vs cap = some env' → ∀ y ∈ ps.map (·.id), ∃ v, env'.lookup? y = some v
  | [], _, _, _, _, _, hy => by simp at hy
  | p :: ps, v :: vs, cap, env', hb, y, hy => by
    simp only [bindParamList] at hb
    by_cases hin : y ∈ ps.map (·.id)
    · exact bpl_some hb y hin
    · refine ⟨v, ?_⟩
      rw [bpl_notin hb hin, lookup_bind]
      simp only [List.map_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp
      · exact absurd hy hin
  | _ :: _, [], _, _, hb, _, _ => by simp [bindParamList] at hb

theorem argsBorrowJmp_mem {S : OSt} {rel : List VarId} : ∀ {ps : List Param} {xs : List VarId},
    argsBorrowJmp S rel ps xs = true → ∀ p x, (p, x) ∈ ps.zip xs → p.ty = .obj → p.borrow = true →
      (varStable S x || keptFor S rel x) = true ∧ varAny S x = false
  | [], _, _, _, _, hm, _, _ => by simp at hm
  | _ :: _, [], _, _, _, hm, _, _ => by simp at hm
  | q :: ps, y :: xs, h, p, x, hm, ht, hb => by
    simp only [argsBorrowJmp, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hc : (p.ty == .obj) = true ∧ p.borrow = true := ⟨(ty_eq_obj _).mpr ht, hb⟩
      rw [ifp hc] at h
      simpa using h.1
    · exact argsBorrowJmp_mem h.2 p x hm ht hb

/-- A class that may not hold a word holds an object-shaped value. -/
theorem objShaped_of_varAny {S S' : OSt} {R : List Val} {env : VarEnv} {h : Heap} (hF : FInv S R env h)
    (e1 : S'.1 = S.1) (hK : KindL R h env S'.2.1) {x : VarId} (ha : varAny S' x = false) {v : Val}
    (hv : env.lookup? x = some v) : ObjShaped v := by
  unfold varAny at ha
  split at ha
  · rename_i c hc
    split at ha
    · rename_i t k p hl
      have hk : k ≠ 1 := by simpa using ha
      rw [e1] at hc
      rw [← Option.some.inj ((lookup_cv hF hc).symm.trans hv)]
      exact (kone_of_lk hK hl).2 hk
    · cases ha
  · cases ha

end LeanNative.Proofs.Passes.Own
