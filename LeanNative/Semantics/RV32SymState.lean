import LeanNative.Semantics.RV32SymTree

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf RV32Memory RV32Word

structure SymLayout where
  stackBase : UInt32
  stackDepth : Nat
  stackWords : Nat
  arenaBase : UInt32
  arenaDepth : Nat
  arenaBytes : Nat
  deriving DecidableEq, Repr

def inRange (base : UInt32) (len : Nat) (addr : UInt32) : Bool :=
  decide ((addr - base).toNat < len)

def SymLayout.writable (lay : SymLayout) : Writable := fun addr =>
  inRange lay.stackBase (4 * lay.stackWords) addr || inRange lay.arenaBase lay.arenaBytes addr

def SymLayout.check (lay : SymLayout) : Bool :=
  decide (lay.stackWords ≤ 2 ^ lay.stackDepth) &&
  decide (lay.arenaBytes ≤ 2 ^ lay.arenaDepth) &&
  decide (lay.stackBase.toNat % 4 = 0) &&
  decide (lay.stackBase.toNat + 4 * lay.stackWords ≤ 2 ^ 32) &&
  decide (lay.arenaBase.toNat + lay.arenaBytes ≤ 2 ^ 32) &&
  (decide (lay.stackBase.toNat + 4 * lay.stackWords ≤ lay.arenaBase.toNat) ||
   decide (lay.arenaBase.toNat + lay.arenaBytes ≤ lay.stackBase.toNat))

structure SymLayout.Valid (lay : SymLayout) : Prop where
  stackPow : lay.stackWords ≤ 2 ^ lay.stackDepth
  arenaPow : lay.arenaBytes ≤ 2 ^ lay.arenaDepth
  stackAligned : lay.stackBase.toNat % 4 = 0
  stackNoWrap : lay.stackBase.toNat + 4 * lay.stackWords ≤ 2 ^ 32
  arenaNoWrap : lay.arenaBase.toNat + lay.arenaBytes ≤ 2 ^ 32
  disjoint : lay.stackBase.toNat + 4 * lay.stackWords ≤ lay.arenaBase.toNat ∨
             lay.arenaBase.toNat + lay.arenaBytes ≤ lay.stackBase.toNat

theorem SymLayout.valid_of_check {lay : SymLayout} (h : lay.check = true) : lay.Valid := by
  simp only [SymLayout.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem ofNat_toNat_lt {k : Nat} (h : k < 2 ^ 32) : (UInt32.ofNat k).toNat = k := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem uint32_add_toNat_noWrap {a : UInt32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + UInt32.ofNat k).toNat = a.toNat + k := by
  rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; exact Nat.mod_eq_of_lt h

theorem uint32_add_sub_cancel_noWrap {a : UInt32} {k : Nat} (h : k < 2 ^ 32) :
    (a + UInt32.ofNat k - a).toNat = k := by
  rw [UInt32.add_comm, UInt32.add_sub_cancel, ofNat_toNat_lt h]

theorem inRange_add {base : UInt32} {len k : Nat} (hk : k < len) (hlen : len ≤ 2 ^ 32) :
    inRange base len (base + UInt32.ofNat k) = true := by
  simp only [inRange, decide_eq_true_eq]
  rw [uint32_add_sub_cancel_noWrap (by omega)]; exact hk

theorem eq_base_add_off (base addr : UInt32) :
    addr = base + UInt32.ofNat (addr - base).toNat := by
  rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]

theorem add_assoc_ofNat (base : UInt32) (i c : Nat) :
    base + UInt32.ofNat i + UInt32.ofNat c = base + UInt32.ofNat (i + c) := by
  rw [UInt32.add_assoc, ← UInt32.ofNat_add]

theorem add_ne_of_noWrap {base : UInt32} {n i j : Nat}
    (hn : base.toNat + n ≤ 2 ^ 32) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    base + UInt32.ofNat i ≠ base + UInt32.ofNat j := by
  intro heq
  have h1 := congrArg UInt32.toNat heq
  rw [uint32_add_toNat_noWrap (by omega), uint32_add_toNat_noWrap (by omega)] at h1
  omega

theorem stack_ne_arena {lay : SymLayout} (hv : lay.Valid) {i j : Nat}
    (hi : i < 4 * lay.stackWords) (hj : j < lay.arenaBytes) :
    lay.stackBase + UInt32.ofNat i ≠ lay.arenaBase + UInt32.ofNat j := by
  intro heq
  have h1 := congrArg UInt32.toNat heq
  rw [uint32_add_toNat_noWrap (by have := hv.stackNoWrap; omega),
      uint32_add_toNat_noWrap (by have := hv.arenaNoWrap; omega)] at h1
  cases hv.disjoint <;> omega

theorem sub_mod_4 {a b : UInt32} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a - b).toNat % 4 = 0 := by
  have haLt : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hbLt : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  by_cases hle : b ≤ a
  · rw [UInt32.toNat_sub_of_le _ _ hle]; omega
  · have hlt : a.toNat < b.toNat := Nat.lt_of_not_ge (fun h => hle (UInt32.le_iff_toNat_le.mpr h))
    have h1 : (a - b).toNat = 2 ^ 32 - b.toNat + a.toNat := by
      rw [UInt32.toNat_sub]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega

structure SymState where
  pc : UInt32
  regs : Tree SymWord
  stack : Tree SymWord
  arena : Tree SymByte
  deriving DecidableEq, Repr

def SymState.readReg (s : SymState) (r : Reg) : SymWord :=
  if r = 0 then .const 0 else s.regs.get 5 r.val

def SymState.writeReg (s : SymState) (dst : Reg) (v : SymWord) : Tree SymWord :=
  if dst = 0 then s.regs else s.regs.set 5 dst.val v

def SymState.constAddr? (s : SymState) (base : Reg) (disp : UInt32) : Option UInt32 :=
  match s.readReg base with
  | .const b => some (b + disp)
  | _ => none

def SymState.loadByte? (s : SymState) (lay : SymLayout) (addr : UInt32) : Option SymByte :=
  if (addr - lay.arenaBase).toNat < lay.arenaBytes then
    some (s.arena.get lay.arenaDepth (addr - lay.arenaBase).toNat)
  else none

def SymState.storeByte? (s : SymState) (lay : SymLayout) (addr : UInt32) (val : SymWord) :
    Option (Tree SymByte) :=
  if (addr - lay.arenaBase).toNat < lay.arenaBytes then
    match val.toByte? with
    | some b => some (s.arena.set lay.arenaDepth (addr - lay.arenaBase).toNat b)
    | none => none
  else none

def SymState.loadWord? (s : SymState) (lay : SymLayout) (addr : UInt32) : Option SymWord :=
  if addr.toNat % 4 != 0 then none
  else if (addr - lay.stackBase).toNat < 4 * lay.stackWords then
    some (s.stack.get lay.stackDepth ((addr - lay.stackBase).toNat / 4))
  else if (addr - lay.arenaBase).toNat + 4 ≤ lay.arenaBytes then
    let aoff := (addr - lay.arenaBase).toNat
    some (SymWord.ofBytes
      (s.arena.get lay.arenaDepth aoff) (s.arena.get lay.arenaDepth (aoff + 1))
      (s.arena.get lay.arenaDepth (aoff + 2)) (s.arena.get lay.arenaDepth (aoff + 3)))
  else none

def SymState.storeWord? (s : SymState) (lay : SymLayout) (addr : UInt32) (val : SymWord) :
    Option (Tree SymWord × Tree SymByte) :=
  if addr.toNat % 4 != 0 then none
  else if (addr - lay.stackBase).toNat < 4 * lay.stackWords then
    some (s.stack.set lay.stackDepth ((addr - lay.stackBase).toNat / 4) val, s.arena)
  else if (addr - lay.arenaBase).toNat + 4 ≤ lay.arenaBytes then
    match val.toBytes? with
    | some (b0, b1, b2, b3) =>
      let aoff := (addr - lay.arenaBase).toNat
      let a1 := s.arena.set lay.arenaDepth aoff b0
      let a2 := a1.set lay.arenaDepth (aoff + 1) b1
      let a3 := a2.set lay.arenaDepth (aoff + 2) b2
      some (s.stack, a3.set lay.arenaDepth (aoff + 3) b3)
    | none => none
  else none

structure SymState.Matches (lay : SymLayout) (env : Nat → Bool) (sav : Nat → UInt32)
    (s : SymState) (m : Machine) : Prop where
  regsFull : s.regs.Full 5
  stackFull : s.stack.Full lay.stackDepth
  arenaFull : s.arena.Full lay.arenaDepth
  pcEq : m.cpu.pc = s.pc
  regsEq : ∀ r : Reg, m.cpu.read r = (s.readReg r).eval env sav
  stackEq : ∀ i : Nat, i < lay.stackWords →
    RV32Word.load m.data (lay.stackBase + UInt32.ofNat (4 * i)) =
      (s.stack.get lay.stackDepth i).eval env sav
  arenaEq : ∀ i : Nat, i < lay.arenaBytes →
    m.data (lay.arenaBase + UInt32.ofNat i) = (s.arena.get lay.arenaDepth i).eval env

theorem SymState.Matches.constAddr {lay : SymLayout} {env : Nat → Bool} {sav : Nat → UInt32}
    {s : SymState} {m : Machine} (hm : s.Matches lay env sav m) {base : Reg} {disp addr : UInt32}
    (h : s.constAddr? base disp = some addr) : m.cpu.read base + disp = addr := by
  rw [hm.regsEq base]; unfold SymState.constAddr? at h
  cases hr : s.readReg base <;> simp [hr] at h
  subst h; rfl

theorem SymState.Matches.writeReg_matches {lay : SymLayout} {env : Nat → Bool} {sav : Nat → UInt32}
    {s : SymState} {m : Machine} (hm : s.Matches lay env sav m) (dst : Reg) (v : SymWord)
    (pc' : UInt32) :
    ({ s with pc := pc', regs := s.writeReg dst v }).Matches lay env sav
      ⟨{ m.cpu.write dst (v.eval env sav) with pc := pc' }, m.data⟩ := by
  refine ⟨?_, hm.stackFull, hm.arenaFull, rfl, ?_, hm.stackEq, hm.arenaEq⟩
  · unfold SymState.writeReg; split
    · exact hm.regsFull
    · exact Tree.full_set hm.regsFull _ _
  · intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [State.read, SymState.readReg, SymWord.eval]
    · by_cases hrd : r = dst
      · subst hrd
        simp only [State.read, State.write, hr0, ite_false, ite_true, ne_eq, not_false_eq_true,
          and_self, SymState.readReg, SymState.writeReg]
        rw [Tree.get_set hm.regsFull r.val r.val v r.isLt r.isLt]; simp
      · simp only [State.read, State.write, hr0, hrd, ite_false, and_false, SymState.readReg,
          SymState.writeReg]
        have hprev := hm.regsEq r
        simp only [State.read, hr0, ite_false, SymState.readReg] at hprev
        split
        · exact hprev
        · rw [Tree.get_set hm.regsFull dst.val r.val v dst.isLt r.isLt]
          have hne : r.val ≠ dst.val := fun heq => hrd (Fin.ext heq)
          simp [hne, hprev]

theorem SymState.Matches.loadByte_sound {lay : SymLayout}
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} {b : SymByte}
    (h : s.loadByte? lay addr = some b) :
    lay.writable addr = true ∧ b.eval env = m.data addr := by
  unfold SymState.loadByte? at h
  split at h
  · rename_i hlt; cases h
    refine ⟨by simp [SymLayout.writable, inRange, hlt], ?_⟩
    have hba := hm.arenaEq (addr - lay.arenaBase).toNat hlt
    rw [← eq_base_add_off lay.arenaBase addr] at hba
    exact hba.symm
  · cases h

theorem SymState.Matches.storeByte_sound {lay : SymLayout} (hv : lay.Valid)
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} {val : SymWord} {arena' : Tree SymByte}
    (h : s.storeByte? lay addr val = some arena') (pc' : UInt32) :
    lay.writable addr = true ∧
    ({ s with pc := pc', arena := arena' }).Matches lay env sav
      ⟨{ m.cpu with pc := pc' }, fun idx => if idx = addr then (val.eval env sav).toUInt8 else m.data idx⟩ := by
  unfold SymState.storeByte? at h
  split at h
  · rename_i hlt
    cases htb : val.toByte? with
    | none => simp [htb] at h
    | some b =>
      simp only [htb, Option.some.injEq] at h; subst h
      have haddr := eq_base_add_off lay.arenaBase addr
      have hb := SymWord.eval_toByte? env sav htb
      refine ⟨by simp [SymLayout.writable, inRange, hlt],
              hm.regsFull, hm.stackFull, Tree.full_set hm.arenaFull _ _, rfl, hm.regsEq, ?_, ?_⟩
      · intro i hi
        have hne (c : Nat) (hc : c < 4) :
            lay.stackBase + UInt32.ofNat (4 * i) + UInt32.ofNat c ≠ addr := by
          rw [add_assoc_ofNat, haddr]; exact stack_ne_arena hv (by omega) hlt
        have h0 : lay.stackBase + UInt32.ofNat (4 * i) ≠ addr := by
          simpa [show UInt32.ofNat 0 = 0 from rfl] using hne 0 (by omega)
        have h1 : lay.stackBase + UInt32.ofNat (4 * i) + 1 ≠ addr := hne 1 (by omega)
        have h2 : lay.stackBase + UInt32.ofNat (4 * i) + 2 ≠ addr := hne 2 (by omega)
        have h3 : lay.stackBase + UInt32.ofNat (4 * i) + 3 ≠ addr := hne 3 (by omega)
        rw [RV32Word.load_congr (b := m.data) (by simp only [h0, ite_false])
              (by simp only [h1, ite_false]) (by simp only [h2, ite_false]) (by simp only [h3, ite_false])]
        exact hm.stackEq i hi
      · intro i hi
        rw [Tree.get_set hm.arenaFull _ i b (by have := hv.arenaPow; omega) (by have := hv.arenaPow; omega)]
        by_cases heq : i = (addr - lay.arenaBase).toNat
        · subst heq; rw [← haddr]; simp [hb]
        · have hne : lay.arenaBase + UInt32.ofNat i ≠ addr := by
            rw [haddr]; exact add_ne_of_noWrap hv.arenaNoWrap hi hlt heq
          simp [heq, hne, hm.arenaEq i hi]
  · cases h

theorem wordAllowed_of_inRange {lay : SymLayout} (hv : lay.Valid) {addr : UInt32}
    (hal : addr.toNat % 4 = 0)
    (hr : (addr - lay.stackBase).toNat < 4 * lay.stackWords ∨
          (addr - lay.arenaBase).toNat + 4 ≤ lay.arenaBytes) :
    wordAllowed lay.writable addr = true := by
  have hbeq : (addr.toNat % 4 == 0) = true := by rw [hal]; rfl
  simp only [wordAllowed, hbeq, Bool.true_and, Bool.and_eq_true]
  cases hr with
  | inl hs =>
    have hmod := sub_mod_4 hal hv.stackAligned
    have haddr := eq_base_add_off lay.stackBase addr
    have hw (c : Nat) (hc : c < 4) : lay.writable (addr + UInt32.ofNat c) = true := by
      rw [haddr, add_assoc_ofNat]; simp only [SymLayout.writable, Bool.or_eq_true]
      exact Or.inl (inRange_add (by omega) (by have := hv.stackNoWrap; omega))
    refine ⟨⟨⟨?_, hw 1 (by omega)⟩, hw 2 (by omega)⟩, hw 3 (by omega)⟩
    simpa [show UInt32.ofNat 0 = 0 from rfl] using hw 0 (by omega)
  | inr ha =>
    have haddr := eq_base_add_off lay.arenaBase addr
    have hw (c : Nat) (hc : c < 4) : lay.writable (addr + UInt32.ofNat c) = true := by
      rw [haddr, add_assoc_ofNat]; simp only [SymLayout.writable, Bool.or_eq_true]
      exact Or.inr (inRange_add (by omega) (by have := hv.arenaNoWrap; omega))
    refine ⟨⟨⟨?_, hw 1 (by omega)⟩, hw 2 (by omega)⟩, hw 3 (by omega)⟩
    simpa [show UInt32.ofNat 0 = 0 from rfl] using hw 0 (by omega)

theorem SymState.Matches.loadWord_sound {lay : SymLayout} (hv : lay.Valid)
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) {addr : UInt32} {w : SymWord}
    (h : s.loadWord? lay addr = some w) :
    wordAllowed lay.writable addr = true ∧ w.eval env sav = RV32Word.load m.data addr := by
  unfold SymState.loadWord? at h
  by_cases hal : addr.toNat % 4 = 0
  · have hbne : (addr.toNat % 4 != 0) = false := by rw [hal]; rfl
    simp only [hbne, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i hs; cases h
      have hmod := sub_mod_4 hal hv.stackAligned
      have haddr : addr = lay.stackBase + UInt32.ofNat (4 * ((addr - lay.stackBase).toNat / 4)) := by
        rw [show 4 * ((addr - lay.stackBase).toNat / 4) = (addr - lay.stackBase).toNat by omega]
        exact eq_base_add_off lay.stackBase addr
      refine ⟨wordAllowed_of_inRange hv hal (Or.inl hs), ?_⟩
      have hst := hm.stackEq ((addr - lay.stackBase).toNat / 4) (by omega)
      rw [← haddr] at hst; exact hst.symm
    · split at h
      · rename_i _ ha; cases h
        have haddr := eq_base_add_off lay.arenaBase addr
        refine ⟨wordAllowed_of_inRange hv hal (Or.inr ha), ?_⟩
        rw [SymWord.eval_ofBytes, pack4_eq_rv32word, RV32Word.load]
        have hb (c : Nat) (hc : c < 4) :
            m.data (addr + UInt32.ofNat c) =
              (s.arena.get lay.arenaDepth ((addr - lay.arenaBase).toNat + c)).eval env := by
          have heq := hm.arenaEq ((addr - lay.arenaBase).toNat + c) (by omega)
          rwa [← add_assoc_ofNat, ← haddr] at heq
        have h0 : m.data addr = (s.arena.get lay.arenaDepth (addr - lay.arenaBase).toNat).eval env := by
          simpa [show UInt32.ofNat 0 = 0 from rfl] using hb 0 (by omega)
        have h1 : m.data (addr + 1) = (s.arena.get lay.arenaDepth ((addr - lay.arenaBase).toNat + 1)).eval env := hb 1 (by omega)
        have h2 : m.data (addr + 2) = (s.arena.get lay.arenaDepth ((addr - lay.arenaBase).toNat + 2)).eval env := hb 2 (by omega)
        have h3 : m.data (addr + 3) = (s.arena.get lay.arenaDepth ((addr - lay.arenaBase).toNat + 3)).eval env := hb 3 (by omega)
        rw [h0, h1, h2, h3]
      · cases h
  · have hbne : (addr.toNat % 4 != 0) = true := by
      cases hq : (addr.toNat % 4 == 0) with
      | false => simp [bne, hq]
      | true => exact False.elim (hal (Nat.eq_of_beq_eq_true hq))
    simp only [hbne, ite_true] at h; cases h

end LeanNative.RV32Anf
