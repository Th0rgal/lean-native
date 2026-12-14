import LeanNative.Semantics.RV32Gather

set_option autoImplicit false

namespace LeanNative.RV32Gather

open RV32Leaf (Reg Fetch Loaded)
open RV32Memory (Machine Writable Load Store loadAt readByte)
open RV32CopyRange RV32Scalar RV32Buffers
open RV32Permissions (run run_append failed_more)

variable {source target : Reg} {offset : Nat → Nat} {count : Nat} {src : ByteArray}
  {start : Machine} {fetch : Fetch} {readable writable : Writable} {bytes : List UInt8}

structure Layout (start : Machine) (source target : Reg) (offset : Nat → Nat)
    (count : Nat) (src : ByteArray) : Prop where
  mapped : Represents start.data (start.cpu.read source) src
  fits : (start.cpu.read target).toNat + count ≤ 2 ^ 32
  apart : (start.cpu.read source).toNat + src.size ≤ (start.cpu.read target).toNat ∨
    (start.cpu.read target).toNat + count ≤ (start.cpu.read source).toNat
  inside : ∀ pos, pos < count → offset pos < src.size

abbrev Denied (start : Machine) (source target : Reg) (offset : Nat → Nat)
    (readable writable : Writable) (index : Nat) : Prop :=
  readable (addr (start.cpu.read source) (offset index)) = false ∨
  writable (addr (start.cpu.read target) index) = false

def FailureFrame (fetch : Fetch) (start : Machine) (source target : Reg) (offset : Nat → Nat)
    (count : Nat) (src : ByteArray) (readable writable : Writable) : Prop :=
  ∃ index < count, Denied start source target offset readable writable index ∧
    (∀ prior < index, ¬Denied start source target offset readable writable prior) ∧
    let steps := index * 2 + (if readable (addr (start.cpu.read source) (offset index)) then 1 else 0)
    ∃ last : Machine, run fetch readable writable steps start = some last ∧
      RV32Permissions.step fetch readable writable last = none ∧
      Represents last.data (start.cpu.read source) src ∧
      MappedPrefix start.data last.data (start.cpu.read target) index
        (fun pos => src.data.getD (offset pos) 0)

private theorem scan_denied (layout : Layout start source target offset count src)
    (problem : run fetch readable writable (count * 2) start = none ∨
      ∃ pos < count, Denied start source target offset readable writable pos)
    {remaining index : Nat} {current : Machine}
    (extent : index + remaining = count)
    (ran : run fetch readable writable (index * 2) start = some current)
    (earlier : ∀ pos < index, ¬Denied start source target offset readable writable pos)
    (inv : Progress start current source target offset src index count)
    (loaded : Loaded fetch current.cpu.pc bytes)
    (valid : scan source target offset remaining index current.cpu.pc bytes = true) :
    FailureFrame fetch start source target offset count src readable writable := by
  induction remaining generalizing index current bytes with
  | zero =>
    rw [Nat.add_zero] at extent
    subst index
    rcases problem with failed | ⟨pos, lt, bad⟩
    · rw [ran] at failed; contradiction
    · exact False.elim (earlier pos lt bad)
  | succ remaining ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨temp, fromSource, toTarget, _, _⟩, pair⟩, tail⟩ := valid
    obtain ⟨here, later⟩ := split_loaded loaded
    obtain ⟨_, decoded⟩ := pair_loaded here pair
    generalize scratchAt (image current.cpu.pc (bytes.take 8)) current.cpu.pc = tmp at temp fromSource toTarget decoded
    have more : index < count := by omega
    let load : Load := ⟨source, tmp, UInt32.ofNat (offset index)⟩
    let store : Store := ⟨target, tmp, UInt32.ofNat index⟩
    have readAddr : load.address current.cpu = addr (start.cpu.read source) (offset index) := by
      unfold Load.address addr load; dsimp only; rw [inv.regs source (.inr (.inl ⟨rfl, more⟩))]
    have writeAddr : RV32ByteCopy.destination current load store = addr (start.cpu.read target) index := by
      rw [RV32ByteCopy.destination_eq _ _ _ (of_decide_eq_true decoded).1, ite_eq_right (Ne.symm toTarget)]
      unfold Store.address addr store; dsimp only; rw [inv.regs target (.inr (.inr rfl))]
    have mapped : Represents current.data (start.cpu.read source) src := by
      refine ⟨layout.mapped.fits, ?_⟩
      intro pos inside
      rw [inv.memory.frame _ (by rw [addr_nat layout.mapped.fits inside]; have := layout.apart; omega)]
      exact layout.mapped.byte pos inside
    by_cases bad : Denied start source target offset readable writable index
    · refine ⟨index, more, bad, earlier, ?_⟩
      have failed := (RV32Permissions.copy_failure decoded readAddr writeAddr).mpr bad
      obtain ⟨_, _, noReg, noStore, noStack, decodedLoad, _⟩ := of_decide_eq_true decoded
      change loadAt fetch current.cpu.pc = some load at decodedLoad
      have first : RV32Permissions.step fetch readable writable current =
          if readable (addr (start.cpu.read source) (offset index)) then some (readByte current load) else none := by
        cases access : readable (addr (start.cpu.read source) (offset index)) <;>
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noStore, noStack, decodedLoad, readAddr, access, guard]
      cases access : readable (addr (start.cpu.read source) (offset index))
      · simp only [access, Bool.false_eq_true, ↓reduceIte] at first ⊢
        exact ⟨current, ran, first, mapped, inv.memory⟩
      · simp only [access, ↓reduceIte] at first ⊢
        refine ⟨readByte current load, ?_, ?_, mapped, inv.memory⟩
        · rw [run_append ran]; simp [run, first]
        · simpa [run, first] using failed
    have allowed : readable (addr (start.cpu.read source) (offset index)) = true ∧
        writable (addr (start.cpu.read target) index) = true := by simpa [Denied] using bad
    have step := RV32Permissions.validate decoded readAddr writeAddr allowed.1 allowed.2
    let next := RV32ByteCopy.result current tmp (addr (start.cpu.read source) (offset index))
      (addr (start.cpu.read target) index)
    refine ih (index := index + 1) (current := next) (by omega) ?_ ?_ ?_ later tail
    · rw [show (index + 1) * 2 = index * 2 + 2 by omega, run_append ran]; exact step
    · intro pos lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | rfl
      · exact earlier pos prior
      · exact bad
    constructor
    · intro reg keep
      have other : reg ≠ tmp := by
        rintro rfl
        rcases keep with saved | same | same
        · simp [saved] at temp
        · have := fromSource.resolve_left (fun different => different same.1)
          have := same.2
          omega
        · exact toTarget same
      refine (RV32ByteCopy.reg_frame _ _ _ _ reg other).trans (inv.regs reg ?_)
      exact keep.imp_right (fun rest => rest.imp_left (fun same => ⟨same.1, more⟩))
    · have inside := layout.inside index more
      have value := mapped.byte _ inside
      have size : offset index < src.data.size := inside
      rw [Array.getElem?_eq_getElem size] at value
      unfold next RV32ByteCopy.result
      dsimp only
      rw [← Option.some.inj value, ← show src.data.getD (offset index) 0 = src.data[offset index] by
        simp only [Array.getD, dite_eq_left size]; rfl]
      exact inv.memory.extend layout.fits more

theorem first_denied {pc : UInt32} (valid : checkImage pc bytes source target offset count = true)
    (loaded : Loaded fetch pc bytes) (entry : start.cpu.pc = pc)
    (layout : Layout start source target offset count src)
    (problem : run fetch readable writable (count * 2) start = none ∨
      ∃ pos < count, Denied start source target offset readable writable pos) :
    run fetch readable writable (count * 2) start = none ∧
    FailureFrame fetch start source target offset count src readable writable := by
  subst pc
  have frame := scan_denied layout problem (index := 0) (current := start) (Nat.zero_add count)
    rfl (by intro pos lt; omega) ⟨fun _ _ => rfl, MappedPrefix.empty⟩ loaded (Bool.and_eq_true_iff.mp valid).2
  refine ⟨?_, frame⟩
  obtain ⟨index, lt, _, _, last, ran, failed, _⟩ := frame
  generalize eq : index * 2 + (if readable (addr (start.cpu.read source) (offset index)) then 1 else 0) = steps at ran
  have stop : run fetch readable writable (steps + 1) start = none := by
    rw [run_append ran, run, failed]; rfl
  have bound : steps + 1 ≤ count * 2 := by split at eq <;> omega
  simpa only [Nat.add_sub_of_le bound] using failed_more stop (count * 2 - (steps + 1))

theorem failure_iff {pc : UInt32} (valid : checkImage pc bytes source target offset count = true)
    (loaded : Loaded fetch pc bytes) (entry : start.cpu.pc = pc)
    (layout : Layout start source target offset count src) :
    run fetch readable writable (count * 2) start = none ↔
      ∃ pos < count, Denied start source target offset readable writable pos := by
  constructor
  · intro failed
    obtain ⟨index, lt, bad, _⟩ := (first_denied valid loaded entry layout (.inl failed)).2
    exact ⟨index, lt, bad⟩
  · exact fun bad => (first_denied valid loaded entry layout (.inr bad)).1

end LeanNative.RV32Gather
