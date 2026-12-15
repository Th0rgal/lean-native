import LeanNative.Semantics.RV32SymState

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf RV32Memory RV32Word

private theorem storeWord_stack_sound {lay : SymLayout} (hv : lay.Valid)
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} (val : SymWord) (pc' : UInt32)
    (hal : addr.toNat % 4 = 0) (hs : (addr - lay.stackBase).toNat < 4 * lay.stackWords) :
    wordAllowed lay.writable addr = true ∧
    ({ s with pc := pc', stack := s.stack.set lay.stackDepth ((addr - lay.stackBase).toNat / 4) val }).Matches
      lay env sav ⟨{ m.cpu with pc := pc' }, RV32Word.store m.data addr (val.eval env sav)⟩ := by
  have hmod := sub_mod_4 hal hv.stackAligned
  let k := (addr - lay.stackBase).toNat / 4
  have hk : k < lay.stackWords := by omega
  have haddr : addr = lay.stackBase + UInt32.ofNat (4 * k) := by
    rw [show 4 * k = (addr - lay.stackBase).toNat by omega]
    exact eq_base_add_off lay.stackBase addr
  refine ⟨wordAllowed_of_inRange hv hal (Or.inl hs),
          hm.regsFull, Tree.full_set hm.stackFull _ _, hm.arenaFull, rfl, hm.regsEq, ?_, ?_⟩
  · intro i hi
    rw [Tree.get_set hm.stackFull k i val (by have := hv.stackPow; omega) (by have := hv.stackPow; omega)]
    by_cases heq : i = k
    · subst heq; simp only [ite_true, ← haddr, RV32Word.load_store]
    · simp only [heq, ite_false]
      have hne (c1 c2 : Nat) (h1 : c1 < 4) (h2 : c2 < 4) :
          lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c1 ≠ addr + UInt32.ofNat c2 := by
        rw [haddr, add_assoc_ofNat, add_assoc_ofNat]
        exact add_ne_of_noWrap hv.stackNoWrap (by omega) (by omega) (by omega)
      have hst (c : Nat) (hc : c < 4) :
          RV32Word.store m.data addr (val.eval env sav) (lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c) =
            m.data (lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c) := by
        apply RV32Word.store_other
        · simpa [show UInt32.ofNat 0 = 0 from rfl] using hne c 0 hc (by omega)
        · exact hne c 1 hc (by omega)
        · exact hne c 2 hc (by omega)
        · exact hne c 3 hc (by omega)
      rw [RV32Word.load_congr (by simpa [show UInt32.ofNat 0 = 0 from rfl] using hst 0 (by omega))
            (hst 1 (by omega)) (hst 2 (by omega)) (hst 3 (by omega))]
      exact hm.stackEq i hi
  · intro i hi
    have hne (c : Nat) (hc : c < 4) : lay.arenaBase + UInt32.ofNat i ≠ addr + UInt32.ofNat c := by
      rw [haddr, add_assoc_ofNat]; exact Ne.symm (stack_ne_arena hv (by omega) hi)
    dsimp only
    rw [RV32Word.store_other m.data addr _ _
      (by simpa [show UInt32.ofNat 0 = 0 from rfl] using hne 0 (by omega))
      (hne 1 (by omega)) (hne 2 (by omega)) (hne 3 (by omega))]
    exact hm.arenaEq i hi

private theorem storeWord_arena_sound {lay : SymLayout} (hv : lay.Valid)
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} {val : SymWord}
    {b0 b1 b2 b3 : SymByte} (pc' : UInt32)
    (hal : addr.toNat % 4 = 0) (ha : (addr - lay.arenaBase).toNat + 4 ≤ lay.arenaBytes)
    (htb : val.toBytes? = some (b0, b1, b2, b3)) :
    wordAllowed lay.writable addr = true ∧
    let aoff := (addr - lay.arenaBase).toNat
    let a1 := s.arena.set lay.arenaDepth aoff b0
    let a2 := a1.set lay.arenaDepth (aoff + 1) b1
    let a3 := a2.set lay.arenaDepth (aoff + 2) b2
    ({ s with pc := pc', arena := a3.set lay.arenaDepth (aoff + 3) b3 }).Matches lay env sav
      ⟨{ m.cpu with pc := pc' }, RV32Word.store m.data addr (val.eval env sav)⟩ := by
  let aoff := (addr - lay.arenaBase).toNat
  have haddr : addr = lay.arenaBase + UInt32.ofNat aoff := eq_base_add_off lay.arenaBase addr
  have hpack := SymWord.eval_toBytes? env sav htb
  have hbyte (k : Nat) (hk : k < 4) (res : UInt8)
      (heq : res = match k with | 0 => b0.eval env | 1 => b1.eval env | 2 => b2.eval env | _ => b3.eval env) :
      (⟨(val.eval env sav).toBitVec.extractLsb' (8 * k) 8⟩ : UInt8) = res := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb']; simp only [hj, decide_true, Bool.true_and, ← hpack]
    rw [pack4_getLsbD _ _ _ _ (8 * k + j) (by omega)]
    subst heq
    match k, hk with
    | 0, _ => simp [hj]
    | 1, _ => simp [show ¬(8 + j < 8) by omega, show 8 + j < 16 by omega]
    | 2, _ => simp [show ¬(16 + j < 8) by omega, show ¬(16 + j < 16) by omega, show 16 + j < 24 by omega]
    | 3, _ => simp [show ¬(24 + j < 8) by omega, show ¬(24 + j < 16) by omega, show ¬(24 + j < 24) by omega]
  have hb0 := hbyte 0 (by omega) (b0.eval env) rfl
  have hb1 := hbyte 1 (by omega) (b1.eval env) rfl
  have hb2 := hbyte 2 (by omega) (b2.eval env) rfl
  have hb3 := hbyte 3 (by omega) (b3.eval env) rfl
  have hf1 := Tree.full_set hm.arenaFull aoff b0
  have hf2 := Tree.full_set hf1 (aoff + 1) b1
  have hf3 := Tree.full_set hf2 (aoff + 2) b2
  have hf4 := Tree.full_set hf3 (aoff + 3) b3
  refine ⟨wordAllowed_of_inRange hv hal (Or.inr ha),
          hm.regsFull, hm.stackFull, hf4, rfl, hm.regsEq, ?_, ?_⟩
  · intro i hi
    have hne (c1 c2 : Nat) (h1 : c1 < 4) (h2 : c2 < 4) :
        lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c1 ≠ addr + UInt32.ofNat c2 := by
      rw [haddr, add_assoc_ofNat, add_assoc_ofNat]
      exact stack_ne_arena hv (by omega) (by omega)
    have hst (c : Nat) (hc : c < 4) :
        RV32Word.store m.data addr (val.eval env sav) (lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c) =
          m.data (lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c) := by
      apply RV32Word.store_other
      · simpa [show UInt32.ofNat 0 = 0 from rfl] using hne c 0 hc (by omega)
      · exact hne c 1 hc (by omega)
      · exact hne c 2 hc (by omega)
      · exact hne c 3 hc (by omega)
    rw [RV32Word.load_congr (by simpa [show UInt32.ofNat 0 = 0 from rfl] using hst 0 (by omega))
          (hst 1 (by omega)) (hst 2 (by omega)) (hst 3 (by omega))]
    exact hm.stackEq i hi
  · intro i hi
    have hpow := hv.arenaPow
    rw [Tree.get_set hf3 (aoff + 3) i b3 (by omega) (by omega),
        Tree.get_set hf2 (aoff + 2) i b2 (by omega) (by omega),
        Tree.get_set hf1 (aoff + 1) i b1 (by omega) (by omega),
        Tree.get_set hm.arenaFull aoff i b0 (by omega) (by omega)]
    have hne_c (c : Nat) (hc : c < 4) (hneq : i ≠ aoff + c) :
        lay.arenaBase + UInt32.ofNat i ≠ addr + UInt32.ofNat c := by
      rw [haddr, add_assoc_ofNat]; exact add_ne_of_noWrap hv.arenaNoWrap hi (by omega) hneq
    dsimp only
    by_cases e0 : i = aoff
    · subst e0; simp only [show aoff ≠ aoff + 3 by omega, show aoff ≠ aoff + 2 by omega,
        show aoff ≠ aoff + 1 by omega, ite_false, ite_true, ← haddr, RV32Word.store]
      exact hb0
    · by_cases e1 : i = aoff + 1
      · subst e1; simp only [show aoff + 1 ≠ aoff + 3 by omega, show aoff + 1 ≠ aoff + 2 by omega,
          ite_false, ite_true, RV32Word.store]
        have h0 : lay.arenaBase + UInt32.ofNat (aoff + 1) ≠ addr := by
          simpa [show UInt32.ofNat 0 = 0 from rfl] using hne_c 0 (by omega) (by omega)
        have h1 : lay.arenaBase + UInt32.ofNat (aoff + 1) = addr + 1 := by
          rw [haddr, show (1 : UInt32) = UInt32.ofNat 1 from rfl, add_assoc_ofNat]
        simp only [h0, ite_false]; rw [h1]; simp only [ite_true]; exact hb1
      · by_cases e2 : i = aoff + 2
        · subst e2; simp only [show aoff + 2 ≠ aoff + 3 by omega, ite_false, ite_true, RV32Word.store]
          have h0 : lay.arenaBase + UInt32.ofNat (aoff + 2) ≠ addr := by
            simpa [show UInt32.ofNat 0 = 0 from rfl] using hne_c 0 (by omega) (by omega)
          have h1 : lay.arenaBase + UInt32.ofNat (aoff + 2) ≠ addr + 1 := hne_c 1 (by omega) (by omega)
          have h2 : lay.arenaBase + UInt32.ofNat (aoff + 2) = addr + 2 := by
            rw [haddr, show (2 : UInt32) = UInt32.ofNat 2 from rfl, add_assoc_ofNat]
          simp only [h0, h1, ite_false]; rw [h2]; simp only [ite_true]; exact hb2
        · by_cases e3 : i = aoff + 3
          · subst e3; simp only [ite_true, RV32Word.store]
            have h0 : lay.arenaBase + UInt32.ofNat (aoff + 3) ≠ addr := by
              simpa [show UInt32.ofNat 0 = 0 from rfl] using hne_c 0 (by omega) (by omega)
            have h1 : lay.arenaBase + UInt32.ofNat (aoff + 3) ≠ addr + 1 := hne_c 1 (by omega) (by omega)
            have h2 : lay.arenaBase + UInt32.ofNat (aoff + 3) ≠ addr + 2 := hne_c 2 (by omega) (by omega)
            have h3 : lay.arenaBase + UInt32.ofNat (aoff + 3) = addr + 3 := by
              rw [haddr, show (3 : UInt32) = UInt32.ofNat 3 from rfl, add_assoc_ofNat]
            simp only [h0, h1, h2, ite_false]; rw [h3]; simp only [ite_true]; exact hb3
          · simp only [e0, e1, e2, e3, ite_false]
            rw [RV32Word.store_other m.data addr _ _
              (by simpa [show UInt32.ofNat 0 = 0 from rfl] using hne_c 0 (by omega) (by omega))
              (hne_c 1 (by omega) e1) (hne_c 2 (by omega) e2) (hne_c 3 (by omega) e3)]
            exact hm.arenaEq i hi

theorem SymState.Matches.storeWord_sound {lay : SymLayout} (hv : lay.Valid)
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} {val : SymWord}
    {stack' : Tree SymWord} {arena' : Tree SymByte}
    (h : s.storeWord? lay addr val = some (stack', arena')) (pc' : UInt32) :
    wordAllowed lay.writable addr = true ∧
    ({ s with pc := pc', stack := stack', arena := arena' }).Matches lay env sav
      ⟨{ m.cpu with pc := pc' }, RV32Word.store m.data addr (val.eval env sav)⟩ := by
  unfold SymState.storeWord? at h
  by_cases hal : addr.toNat % 4 = 0
  · have hbne : (addr.toNat % 4 != 0) = false := by rw [hal]; rfl
    simp only [hbne, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i hs; cases h; exact storeWord_stack_sound hv hm val pc' hal hs
    · split at h
      · rename_i _ ha
        cases htb : val.toBytes? with
        | none => simp [htb] at h
        | some bs =>
          rcases bs with ⟨b0, b1, b2, b3⟩
          simp only [htb, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact storeWord_arena_sound hv hm pc' hal ha htb
      · cases h
  · have hbne : (addr.toNat % 4 != 0) = true := by
      cases hq : (addr.toNat % 4 == 0) with
      | false => simp [bne, hq]
      | true => exact False.elim (hal (Nat.eq_of_beq_eq_true hq))
    simp only [hbne, ite_true] at h; cases h

end LeanNative.RV32Anf
