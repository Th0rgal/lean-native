import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Transform.UnboxScalarTuple

/-!
# UnboxScalarTuple: dead-tuple elimination (`LeanNative.Proofs.Passes.UnboxElim`)

`elim_sound` (Lemma E): if `k'` runs from a heap `h1` that is `h` plus a *ghost* cell `g`
(the dead tuple, `rc = 1`, bound only to `t`), and `eliminateDeadTupleDrop? t objs k' = some kE`,
then `kE` runs from `h` itself, with the postcondition lifted along the identity below `g`.
The prefix of `k'` never touches `g` (`GhostRel`, `ghostRcDecAux`); at `rcDec t 1` the
reference frees `g` and drops its fields in one `heapRcDecList`, which the explicit
`rcDec oᵢ 1` chain of `kE` reproduces (`foldr_rcDec_eval`); the rest runs under the
address renaming `idBelow g` (`omniEval_rename`), so the oracle must satisfy `ExtRename`.
-/

namespace LeanNative.Proofs.Passes.UnboxElim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename

/-! ## Values related by the identity -/

theorem valRel_id_eq {N : Nat} {v w : Val} (h : ValRel (idBelow N) v w) : w = v := by
  cases v with
  | ptr a => obtain ⟨b, hb, rfl⟩ := h; rw [(idBelow_some hb).1]
  | word _ _ => exact h
  | imm _ => exact h
  | unit => exact h

theorem valsRel_id_eq {N : Nat} : ∀ {vs ws : List Val}, ValsRel (idBelow N) vs ws → ws = vs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [valRel_id_eq h.1, valsRel_id_eq h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem valsRel_id_ptr {N : Nat} :
    ∀ {vs : List Val}, ValsRel (idBelow N) vs vs → ∀ a, Val.ptr a ∈ vs → a < N
  | [], _, _, h => by simp at h
  | v :: vs, h, a, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨b, hb, -⟩ := h.1; exact (idBelow_some hb).2
    · exact valsRel_id_ptr h.2 a hm

/-! ## Primitive operations only read argument cells -/

theorem evalPrimOp_ptr_lookup (op : PrimOp) {h1 h : Heap} {a : Addr}
    (hl : h1.lookup? a = h.lookup? a) : evalPrimOp op [.ptr a] h1 = evalPrimOp op [.ptr a] h := by
  cases op <;> simp only [evalPrimOp, valWellFormed, Heap.isLive, hl]
  all_goals rfl

theorem evalPrimOp_lookup {op : PrimOp} {args : List Val} {h1 h : Heap} {v : Val}
    (hl : ∀ a, Val.ptr a ∈ args → h1.lookup? a = h.lookup? a)
    (he : evalPrimOp op args h1 = some v) : evalPrimOp op args h = some v := by
  by_cases hp : NoPtr args
  · rwa [evalPrimOp_noPtr_indep op args h h1 hp]
  · match args, he, hl with
    | [], _, _ => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | _ :: _ :: _, he, _ => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
    | [x], he, hl =>
      cases x with
      | ptr a => rwa [← evalPrimOp_ptr_lookup op (hl a (List.mem_singleton_self _))]
      | word _ _ => exact absurd (fun _ h => by simp at h) hp
      | imm _ => exact absurd (fun _ h => by simp at h) hp
      | unit => exact absurd (fun _ h => by simp at h) hp

/-! ## Ghost cells -/

/-- `h1` is `h` plus the ghost cell `cell` at `g`. -/
def GhostRel (g : Addr) (cell : HeapObj) (h1 h : Heap) : Prop :=
  (∀ a, a ≠ g → h1.lookup? a = h.lookup? a) ∧ h1.lookup? g = some cell ∧
    h.nextAddr ≤ h1.nextAddr ∧ CellsPos h1 ∧ KeysNodup h1

theorem ghost_write {g : Addr} {cell : HeapObj} {h1 h : Heap} (G : GhostRel g cell h1 h) {a : Addr}
    (ha : a ≠ g) {o : HeapObj} (ho : 1 ≤ o.rc) : GhostRel g cell (h1.writeCell a o) (h.writeCell a o) := by
  refine ⟨fun a' ha' => ?_, ?_, G.2.2.1, cellsPos_writeCell G.2.2.2.1 a ho,
    keysNodup_writeCell G.2.2.2.2 a o⟩
  · by_cases e : a = a'
    · subst e; rw [lookup_writeCell_self _ _ _ ho, lookup_writeCell_self _ _ _ ho]
    · rw [lookup_writeCell_ne _ _ e, lookup_writeCell_ne _ _ e]; exact G.1 a' ha'
  · rw [lookup_writeCell_ne _ _ ha]; exact G.2.1

theorem ghost_erase {g : Addr} {cell : HeapObj} {h1 h : Heap} (G : GhostRel g cell h1 h) {a : Addr}
    (ha : a ≠ g) : GhostRel g cell (h1.eraseCell a) (h.eraseCell a) := by
  refine ⟨fun a' ha' => ?_, ?_, G.2.2.1, cellsPos_eraseCell G.2.2.2.1 a,
    keysNodup_eraseCell G.2.2.2.2 a⟩
  · by_cases e : a = a'
    · subst e; rw [lookup_eraseCell_self, lookup_eraseCell_self]
    · rw [lookup_eraseCell_ne _ e, lookup_eraseCell_ne _ e]; exact G.1 a' ha'
  · rw [lookup_eraseCell_ne _ ha]; exact G.2.1

/-- Erasing the ghost leaves a heap related to `h` by the identity below `g`. -/
theorem ghost_erase_rel {n₀ : Nat} {g : Addr} {cell : HeapObj} {h1 h : Heap} (G : GhostRel g cell h1 h)
    (S : HeapRel n₀ (idBelow g) h h) : HeapRel n₀ (idBelow g) (h1.eraseCell g) h := by
  refine ⟨S.inj, S.fixes, Nat.le_trans S.n0R G.2.2.1, S.n0O, fun a b hab => ?_, fun a hl => ?_,
    S.liveO, fun a b hab => ?_, cellsPos_eraseCell G.2.2.2.1 g, S.posO,
    keysNodup_eraseCell G.2.2.2.2 g, S.nodupO⟩
  · have := S.bound a b hab
    exact ⟨Nat.lt_of_lt_of_le this.1 G.2.2.1, this.2⟩
  · have hag : a ≠ g := fun e => by
      subst e; unfold Heap.isLive at hl; rw [lookup_eraseCell_self] at hl; simp at hl
    apply S.liveR a
    unfold Heap.isLive at hl ⊢
    rwa [lookup_eraseCell_ne _ (Ne.symm hag), G.1 a hag] at hl
  · obtain ⟨rfl, hlt⟩ := idBelow_some hab
    have hag : b ≠ g := Nat.ne_of_lt hlt
    show OptObjRel _ ((h1.eraseCell g).lookup? b) _
    rw [lookup_eraseCell_ne _ (Ne.symm hag), G.1 b hag]
    exact S.corr b b hab

/-! ## Decrements away from the ghost -/

theorem ghostRcDecList_of {n₀ : Nat} {g : Addr} {cell : HeapObj} (f : Nat)
    (hA : ∀ {h1 h h1' : Heap} {v : Val} {n : Nat}, GhostRel g cell h1 h →
      HeapRel n₀ (idBelow g) h h → ValRel (idBelow g) v v → heapRcDecAux f h1 v n = some h1' →
      ∃ h', heapRcDecAux f h v n = some h' ∧ GhostRel g cell h1' h') :
    ∀ {vs : List Val} {h1 h h1' : Heap}, GhostRel g cell h1 h → HeapRel n₀ (idBelow g) h h →
      ValsRel (idBelow g) vs vs → heapRcDecList f h1 vs = some h1' →
      ∃ h', heapRcDecList f h vs = some h' ∧ GhostRel g cell h1' h'
  | [], h1, h, h1', G, _, _, hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    exact ⟨h, by simp [heapRcDecList], hL ▸ G⟩
  | v :: vs, h1, h, h1', G, S, hvs, hL => by
    simp only [heapRcDecList] at hL ⊢
    cases e1 : heapRcDecAux f h1 v 1 with
    | none => simp [e1] at hL
    | some k1 =>
      simp only [e1, Option.bind_eq_bind, Option.bind_some] at hL
      obtain ⟨k, ek, G1⟩ := hA G S hvs.1 e1
      obtain ⟨k', ek', S1⟩ := heapRcDecAux_rel f S hvs.1 ek
      rw [ek] at ek'; cases ek'
      rw [ek]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact ghostRcDecList_of f hA G1 S1 hvs.2 hL

theorem ghostRcDecAux_of {n₀ : Nat} {g : Addr} {cell : HeapObj} (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs : List Val} {h1 h h1' : Heap}, GhostRel g cell h1 h →
      HeapRel n₀ (idBelow g) h h → ValsRel (idBelow g) vs vs → heapRcDecList f' h1 vs = some h1' →
      ∃ h', heapRcDecList f' h vs = some h' ∧ GhostRel g cell h1' h')
    {h1 h h1' : Heap} {v : Val} {n : Nat} (G : GhostRel g cell h1 h) (S : HeapRel n₀ (idBelow g) h h)
    (hv : ValRel (idBelow g) v v) (hD : heapRcDecAux f h1 v n = some h1') :
    ∃ h', heapRcDecAux f h v n = some h' ∧ GhostRel g cell h1' h' := by
  cases v with
  | ptr a =>
    obtain ⟨b, hb, e⟩ := hv
    obtain ⟨rfl, hlt⟩ := idBelow_some hb
    have hag : b ≠ g := Nat.ne_of_lt hlt
    have hl := G.1 b hag
    cases n with
    | zero =>
      simp only [heapRcDecAux, valWellFormed, Heap.isLive, hl] at hD ⊢
      split at hD
      · rename_i hc; cases hD; exact ⟨h, by simp [hc], G⟩
      · cases hD
    | succ k =>
      simp only [heapRcDecAux, hl] at hD ⊢
      cases ho : h.lookup? b with
      | none => simp [ho] at hD
      | some o =>
        simp only [ho, Option.bind_eq_bind, Option.bind_some] at hD ⊢
        by_cases h1c : o.rc < k + 1
        · simp [h1c] at hD
        · by_cases h2c : k + 1 < o.rc
          · simp only [h1c, h2c, ↓reduceIte, Option.some.injEq] at hD ⊢
            subst hD
            exact ⟨_, rfl, ghost_write G hag (by simp only; omega)⟩
          · simp only [h1c, h2c, ↓reduceIte] at hD ⊢
            cases f with
            | zero => simp at hD
            | succ f' =>
              simp only at hD ⊢
              have hc := S.corr b b hb
              rw [ho] at hc
              exact hL f' rfl (ghost_erase G hag) (heapRel_erase S hb) hc.2.2.2 hD
  | word _ _ =>
    cases n <;> simp only [heapRcDecAux, valWellFormed, ↓reduceIte, Option.some.injEq] at hD ⊢ <;>
      subst hD <;> exact ⟨h, rfl, G⟩
  | imm _ =>
    cases n <;> simp only [heapRcDecAux, valWellFormed, ↓reduceIte, Option.some.injEq] at hD ⊢ <;>
      subst hD <;> exact ⟨h, rfl, G⟩
  | unit =>
    cases n <;> simp only [heapRcDecAux, valWellFormed, ↓reduceIte, Option.some.injEq] at hD ⊢ <;>
      subst hD <;> exact ⟨h, rfl, G⟩

theorem ghostRcDecAux {n₀ : Nat} {g : Addr} {cell : HeapObj} : ∀ (f : Nat) {h1 h h1' : Heap}
    {v : Val} {n : Nat}, GhostRel g cell h1 h → HeapRel n₀ (idBelow g) h h →
    ValRel (idBelow g) v v → heapRcDecAux f h1 v n = some h1' →
    ∃ h', heapRcDecAux f h v n = some h' ∧ GhostRel g cell h1' h'
  | 0, _, _, _, _, _, G, S, hv, hD => ghostRcDecAux_of 0 (fun _ e => absurd e (by omega)) G S hv hD
  | f + 1, _, _, _, _, _, G, S, hv, hD => ghostRcDecAux_of (f + 1) (fun f' e => by
      obtain rfl : f = f' := by omega
      exact ghostRcDecList_of f (ghostRcDecAux f)) G S hv hD

end LeanNative.Proofs.Passes.UnboxElim
