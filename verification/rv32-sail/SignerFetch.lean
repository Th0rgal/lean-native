import SignerDecode

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

def SubFetch (code1 code2 : Fetch) : Prop :=
  ∀ addr byte, code1 addr = some byte → code2 addr = some byte

structure CodeSlice where
  base : UInt32
  size : UInt32
  bytes : List UInt8

def slicesFetch : List CodeSlice → Fetch
  | [], _ => none
  | s :: rest, addr =>
    if decide (s.base ≤ addr ∧ addr < s.base + s.size) then
      match image s.base s.bytes addr with
      | some b => some b
      | none => slicesFetch rest addr
    else slicesFetch rest addr

def AllLoaded (code : Fetch) : List CodeSlice → Prop
  | [] => True
  | s :: rest => Loaded code s.base s.bytes ∧ AllLoaded code rest

private theorem image_sub {code : Fetch} {base : UInt32} {bytes : List UInt8}
    (loaded : Loaded code base bytes) : SubFetch (image base bytes) code := by
  intro addr byte hit
  have h := RV32Scalar.loaded_iff_bytes.mp loaded (addr - base).toNat byte hit
  have eq : base + UInt32.ofNat (addr - base).toNat = addr := by
    rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]
  rwa [eq] at h

theorem slicesFetch_sub {code : Fetch} {slices : List CodeSlice}
    (loaded : AllLoaded code slices) : SubFetch (slicesFetch slices) code := by
  induction slices with
  | nil => intro _ _ h; cases h
  | cons s rest ih =>
    intro addr byte hit
    unfold slicesFetch at hit
    cases hIn : decide (s.base ≤ addr ∧ addr < s.base + s.size) with
    | false => simp only [hIn, Bool.false_eq_true, ↓reduceIte] at hit; exact ih loaded.2 addr byte hit
    | true =>
      simp only [hIn, ↓reduceIte] at hit
      cases hImg : image s.base s.bytes addr with
      | some b => rw [hImg] at hit; cases Option.some.inj hit; exact image_sub loaded.1 addr byte hImg
      | none => rw [hImg] at hit; exact ih loaded.2 addr byte hit

private theorem halfword_mono {code1 code2 : Fetch} (sub : SubFetch code1 code2)
    {pc : UInt32} {b0 b1 : UInt8} (h0 : code1 pc = some b0) (h1 : code1 (pc + 1) = some b1) :
    halfword code2 pc = halfword code1 pc := by
  simp [halfword, h0, h1, sub _ _ h0, sub _ _ h1]

private theorem decode_mono_base {code1 code2 : Fetch} (sub : SubFetch code1 code2)
    {pc : UInt32} {b0 b1 b2 b3 : UInt8} (loaded : Loaded code1 pc [b0, b1, b2, b3]) :
    fetchInst code2 pc = fetchInst code1 pc ∧ storeAt code2 pc = storeAt code1 pc ∧
    stackAt code2 pc = stackAt code1 pc ∧ loadAt code2 pc = loadAt code1 pc ∧
    wordAt code2 pc = wordAt code1 pc := by
  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  obtain ⟨h0, h1, h2, h3, _⟩ := loaded
  have hw0 := halfword_mono sub h0 h1
  have hw2 : halfword code2 (pc + 2) = halfword code1 (pc + 2) := by
    have h3' : code1 (pc + 2 + 1) = some b3 := by rw [UInt32.add_assoc]; exact h3
    exact halfword_mono sub h2 h3'
  exact ⟨by unfold fetchInst; rw [hw0, hw2], by unfold storeAt; rw [hw0, hw2],
    by unfold stackAt; rw [hw0], by unfold loadAt; rw [hw0, hw2], by unfold wordAt; rw [hw0, hw2]⟩

private theorem decode_mono_rvc {code1 code2 : Fetch} (sub : SubFetch code1 code2)
    {pc : UInt32} {b0 b1 : UInt8} (loaded : Loaded code1 pc [b0, b1])
    (tag : Scheduler.base (b1.toBitVec ++ b0.toBitVec) true = false) :
    fetchInst code2 pc = fetchInst code1 pc ∧ storeAt code2 pc = storeAt code1 pc ∧
    stackAt code2 pc = stackAt code1 pc ∧ loadAt code2 pc = loadAt code1 pc ∧
    wordAt code2 pc = wordAt code1 pc ∧ compactAt code2 pc = compactAt code1 pc := by
  simp only [Loaded] at loaded
  obtain ⟨h0, h1, _⟩ := loaded
  have hw0 := halfword_mono sub h0 h1
  have not3 : (b0.toNat + 256 * b1.toNat) % 4 ≠ 3 := by
    intro eq3
    have hlo : (b1.toBitVec ++ b0.toBitVec).toNat % 4 = 3 := by
      rw [BitVec.toNat_append]; change (b1.toNat <<< 8 ||| b0.toNat) % 4 = 3
      rw [Nat.shiftLeft_eq, show 2 ^ 8 = 256 by rfl, Nat.or_mod_two_pow (n := 2)]
      have h0mod : (b1.toNat * 256) % 4 = 0 := by omega
      change (b1.toNat * 256 % 4 ||| b0.toNat % 4) = 3; rw [h0mod, Nat.zero_or]; omega
    rw [Scheduler.baseProfile (b1.toBitVec ++ b0.toBitVec) true hlo] at tag; cases tag
  have hMod128 : (b0.toNat + 256 * b1.toNat) % 128 ≠ 35 := by omega
  have hMod128L : (b0.toNat + 256 * b1.toNat) % 128 ≠ 3 := by omega
  refine ⟨?_, ?_, by unfold stackAt; rw [hw0], ?_, ?_, by unfold compactAt; rw [hw0]⟩
  · unfold fetchInst; rw [hw0]
    simp only [halfword, h0, h1, Option.pure_def]
    cases Nat.decEq (pc.toNat % 2) 0 <;> simp [not3, guard]
  · unfold storeAt; rw [hw0]
    simp only [halfword, h0, h1, Option.pure_def]
    cases Nat.decEq (pc.toNat % 2) 0 with
    | isFalse hne => simp [guard, hne]; rfl
    | isTrue heq => simp [guard, heq, hMod128]; rfl
  · unfold loadAt; rw [hw0]
    simp only [halfword, h0, h1, Option.pure_def]
    cases Nat.decEq (pc.toNat % 2) 0 with
    | isFalse hne => simp [guard, hne]; rfl
    | isTrue heq => simp [guard, heq, hMod128L]; rfl
  · unfold wordAt; rw [hw0]
    simp only [halfword, h0, h1, Option.pure_def]
    cases Nat.decEq (pc.toNat % 2) 0 with
    | isFalse hne => simp [guard, hne]; rfl
    | isTrue heq => simp [guard, heq, hMod128, hMod128L]; rfl

theorem CoveredAt.mono {napot : BitVec 32} {code1 code2 : Fetch} {pc : UInt32}
    (sub : SubFetch code1 code2) (cov : CoveredAt napot code1 pc) : CoveredAt napot code2 pc := by
  rcases cov with base | rvc
  · obtain ⟨ev, lo, hi, b0, b1, b2, b3, loaded, tag, sInst, kind, dec⟩ := base
    have ⟨hF, hS, hK, hL, hW⟩ := decode_mono_base sub loaded
    have loaded2 : Loaded code2 pc [b0, b1, b2, b3] := by
      simp only [Loaded] at loaded ⊢
      exact ⟨sub _ _ loaded.1, sub _ _ loaded.2.1, sub _ _ loaded.2.2.1, sub _ _ loaded.2.2.2.1, trivial⟩
    refine .inl ⟨ev, lo, hi, b0, b1, b2, b3, loaded2, tag, sInst, ?_, dec⟩
    rcases kind with ⟨inst, hf, hm⟩ | mem
    · exact .inl ⟨inst, hF.trans hf, hm⟩
    · refine .inr ?_
      cases mem with
      | lbu a b c d => exact .lbu (hF.trans a) (hS.trans b) (hK.trans c) (hL.trans d)
      | sb a b => exact .sb (hF.trans a) (hS.trans b)
      | lw a b c d e => exact .lw (hF.trans a) (hS.trans b) (hK.trans c) (hL.trans d) (hW.trans e)
      | sw a b c d e => exact .sw (hF.trans a) (hS.trans b) (hK.trans c) (hL.trans d) (hW.trans e)
  · obtain ⟨ev, lo, hi, b0, b1, loaded, pad, tag, cInst, kind, dec⟩ := rvc
    have ⟨hF, hS, hK, hL, hW, hC⟩ := decode_mono_rvc sub loaded tag
    have loaded2 : Loaded code2 pc [b0, b1] := ⟨sub _ _ loaded.1, sub _ _ loaded.2.1, trivial⟩
    have pad2 : pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧
        ∃ b2 b3 : UInt8, code2 (pc + 2) = some b2 ∧ code2 (pc + 3) = some b3 := by
      intro h4; obtain ⟨u4, b2, b3, c2, c3⟩ := pad h4
      exact ⟨u4, b2, b3, sub _ _ c2, sub _ _ c3⟩
    refine .inr ⟨ev, lo, hi, b0, b1, loaded2, pad2, tag, cInst, ?_, dec⟩
    rcases kind with ⟨inst, hf, hm⟩ | stk
    · exact .inl ⟨inst, hF.trans hf, hm⟩
    · refine .inr ?_
      cases stk with
      | lwsp a b c => exact .lwsp (hF.trans a) (hS.trans b) (hK.trans c)
      | swsp a b c => exact .swsp (hF.trans a) (hS.trans b) (hK.trans c)
      | clw a b c d e f => exact .clw (hF.trans a) (hS.trans b) (hK.trans c) (hL.trans d) (hW.trans e) (hC.trans f)

theorem step_mono {napot : BitVec 32} {code1 code2 : Fetch} {readable writable : Writable}
    {st next : RV32Memory.Machine} (sub : SubFetch code1 code2)
    (cov : CoveredAt napot code1 st.cpu.pc)
    (ran : RV32Permissions.step code1 readable writable st = some next) :
    RV32Permissions.step code2 readable writable st = some next := by
  rcases cov with base | rvc
  · obtain ⟨_, _, _, _, _, _, _, loaded, _⟩ := base
    have ⟨hF, hS, hK, hL, hW⟩ := decode_mono_base sub loaded
    unfold RV32Permissions.step RV32Leaf.step at ran ⊢
    rw [hF, hS, hK, hL, hW]; exact ran
  · obtain ⟨_, _, _, _, _, loaded, _, tag, _, kind, _⟩ := rvc
    have ⟨hF, hS, hK, hL, hW, _⟩ := decode_mono_rvc sub loaded tag
    unfold RV32Permissions.step RV32Leaf.step at ran ⊢
    rw [hF, hS, hK, hL, hW]; exact ran

def memU32 (x : UInt32) : List UInt32 → Bool
  | [] => false
  | y :: ys => decide (x = y) || memU32 x ys

theorem memU32_true {x : UInt32} {xs : List UInt32} (h : memU32 x xs = true) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold memU32 at h
    rcases Bool.or_eq_true_iff.mp h with eq | rest
    · rw [of_decide_eq_true eq]; exact .head _
    · exact .tail _ (ih rest)

theorem all_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, h => nomatch h
  | _ :: _, h, _, .head _ => (Bool.and_eq_true_iff.mp h).1
  | _ :: _, h, x, .tail _ m => all_mem (Bool.and_eq_true_iff.mp h).2 x m

def walkSlice : UInt32 → List UInt8 → Option (List UInt32)
  | _, [] => some []
  | pc, b0 :: b1 :: rest =>
    if Scheduler.base (b1.toBitVec ++ b0.toBitVec) true then
      match rest with
      | _ :: _ :: more => (walkSlice (pc + 4) more).map (pc :: ·)
      | _ => none
    else (walkSlice (pc + 2) rest).map (pc :: ·)
  | _, _ => none

def isStuck (code : Fetch) (pc : UInt32) : Bool :=
  (fetchInst code pc).isNone && (storeAt code pc).isNone && (stackAt code pc).isNone &&
  (loadAt code pc).isNone && (wordAt code pc).isNone

theorem isStuck_step {code : Fetch} {pc : UInt32} (stuck : isStuck code pc = true)
    (readable writable : Writable) (st : RV32Memory.Machine) (atPc : st.cpu.pc = pc) :
    RV32Permissions.step code readable writable st = none := by
  simp only [isStuck, Bool.and_eq_true, Option.isNone_iff_eq_none] at stuck
  obtain ⟨⟨⟨⟨hF, hS⟩, hK⟩, hL⟩, hW⟩ := stuck
  simp [RV32Permissions.step, RV32Leaf.step, atPc, hF, hS, hK, hL, hW]

end LeanNative.RV32Sail.SignerSail
