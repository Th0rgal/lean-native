import LeanNative.Semantics.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32Gather

open RV32Leaf RV32Memory RV32CopyRange RV32Scalar RV32Buffers

def scan (source target : Reg) (offset : Nat → Nat) : Nat → Nat → UInt32 → List UInt8 → Bool
  | 0, _, _, bytes => bytes.isEmpty
  | remaining + 1, index, pc, bytes =>
    let fetch := image pc (bytes.take 8)
    let tmp := scratchAt fetch pc
    decide (temporary tmp = true ∧ (tmp ≠ source ∨ remaining = 0) ∧ tmp ≠ target ∧ offset index < 2048 ∧ index < 2048) &&
    RV32ByteCopy.check fetch pc ⟨source, tmp, UInt32.ofNat (offset index)⟩ ⟨target, tmp, UInt32.ofNat index⟩ &&
    scan source target offset remaining (index + 1) (pc + 8) (bytes.drop 8)

def checkImage (pc : UInt32) (bytes : List UInt8) (source target : Reg) (offset : Nat → Nat) (count : Nat) : Bool :=
  decide (0 < count ∧ source ≠ target ∧ source ≠ 0 ∧ target ≠ 0 ∧ pc.toNat % 2 = 0 ∧
    bytes.length = count * 8 ∧ pc.toNat + bytes.length < 2 ^ 32) && scan source target offset count 0 pc bytes

variable {source target : Reg} {offset : Nat → Nat} {count index remaining : Nat}
  {start current : Machine} {fetch : Fetch} {readable writable : Writable} {bytes : List UInt8}
  {src : ByteArray}

structure Inputs (start : Machine) (source target : Reg) (offset : Nat → Nat) (count : Nat)
    (src : ByteArray) (readable writable : Writable) : Prop where
  mapped : Represents start.data (start.cpu.read source) src
  fits : (start.cpu.read target).toNat + count ≤ 2 ^ 32
  apart : (start.cpu.read source).toNat + src.size ≤ (start.cpu.read target).toNat ∨
    (start.cpu.read target).toNat + count ≤ (start.cpu.read source).toNat
  access : ∀ pos, pos < count → offset pos < src.size ∧
    readable (addr (start.cpu.read source) (offset pos)) = true ∧
    writable (addr (start.cpu.read target) pos) = true

structure Progress (start current : Machine) (source target : Reg) (offset : Nat → Nat)
    (src : ByteArray) (index count : Nat) : Prop where
  regs : ∀ reg, temporary reg = false ∨ (reg = source ∧ index < count) ∨ reg = target →
    current.cpu.read reg = start.cpu.read reg
  memory : MappedPrefix start.data current.data (start.cpu.read target) index (fun pos => src.data.getD (offset pos) 0)

theorem split_loaded {pc : UInt32} (loaded : Loaded fetch pc bytes) :
    Loaded fetch pc (bytes.take 8) ∧ Loaded fetch (pc + 8) (bytes.drop 8) := by
  rw [loaded_iff_bytes] at loaded
  constructor
  · apply loaded_iff_bytes.mpr
    intro pos value found
    rw [List.getElem?_take] at found
    split at found
    · exact loaded _ _ found
    · contradiction
  · apply loaded_iff_bytes.mpr
    intro pos value found
    rw [List.getElem?_drop] at found
    simpa only [UInt32.ofNat_add, UInt32.add_assoc, show UInt32.ofNat 8 = 8 by rfl] using loaded _ _ found

theorem scan_correct (input : Inputs start source target offset count src readable writable)
    (inv : Progress start current source target offset src index count) (extent : index + remaining = count)
    (loaded : Loaded fetch current.cpu.pc bytes)
    (valid : scan source target offset remaining index current.cpu.pc bytes = true) :
    ∃ final, RV32Permissions.run fetch readable writable (remaining * 2) current = some final ∧
      final.cpu.pc = current.cpu.pc + UInt32.ofNat (remaining * 8) ∧ Progress start final source target offset src count count := by
  induction remaining generalizing index current bytes with
  | zero =>
    simp only [Nat.add_zero] at extent
    subst index
    exact ⟨current, rfl, by simp, inv⟩
  | succ remaining ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨temp, fromSource, toTarget, _, _⟩, pair⟩, tail⟩ := valid
    obtain ⟨here, later⟩ := split_loaded loaded
    obtain ⟨_, decoded⟩ := pair_loaded here pair
    generalize scratchAt (image current.cpu.pc (bytes.take 8)) current.cpu.pc = tmp at temp fromSource toTarget decoded
    have more : index < count := by omega
    obtain ⟨inside, readOK, writeOK⟩ := input.access index more
    have nz : tmp ≠ 0 := (of_decide_eq_true decoded).1
    have step := RV32Permissions.validate (start := current) decoded
      (by unfold Load.address addr; rw [inv.regs source (.inr (.inl ⟨rfl, more⟩))])
      (by rw [RV32ByteCopy.destination_eq _ _ _ nz, ite_eq_right (Ne.symm toTarget)]
          unfold Store.address addr; rw [inv.regs target (.inr (.inr rfl))]) readOK writeOK
    let next := RV32ByteCopy.result current tmp (addr (start.cpu.read source) (offset index))
      (addr (start.cpu.read target) index)
    have advanced : Progress start next source target offset src (index + 1) count := by
      constructor
      · intro reg keep
        have other : reg ≠ tmp := by
          intro same
          subst reg
          rcases keep with saved | same | same
          · simp [saved] at temp
          · have last := fromSource.resolve_left (fun different => different same.1)
            have := same.2
            omega
          · exact toTarget same
        refine (RV32ByteCopy.reg_frame _ _ _ _ reg other).trans (inv.regs reg ?_)
        exact keep.imp_right (fun rest => rest.imp_left (fun same => ⟨same.1, more⟩))
      · have value : current.data (addr (start.cpu.read source) (offset index)) = src.data.getD (offset index) 0 := by
          rw [inv.memory.frame _ (by rw [addr_nat input.mapped.fits inside]; have := input.apart; omega)]
          have atByte := input.mapped.byte _ inside
          have size : offset index < src.data.size := inside
          rw [Array.getElem?_eq_getElem size] at atByte
          simp only [Array.getD, dite_eq_left size]
          exact (Option.some.inj atByte).symm
        unfold next RV32ByteCopy.result
        dsimp only
        rw [value]
        exact inv.memory.extend input.fits more
    obtain ⟨final, ran, pc, result⟩ := ih advanced (by omega) later tail
    refine ⟨final, ?_, ?_, result⟩
    · rw [show (remaining + 1) * 2 = 2 + remaining * 2 by omega, RV32Permissions.run_append step]
      exact ran
    · rw [pc, show (remaining + 1) * 8 = 8 + remaining * 8 by omega, UInt32.ofNat_add, ← UInt32.add_assoc]
      rfl

theorem execute {pc : UInt32} (valid : checkImage pc bytes source target offset count = true)
    (loaded : Loaded fetch pc bytes) (entry : start.cpu.pc = pc)
    (input : Inputs start source target offset count src readable writable) :
    ∃ final, RV32Permissions.run fetch readable writable (count * 2) start = some final ∧
      final.cpu.pc = pc + UInt32.ofNat bytes.length ∧ Progress start final source target offset src count count ∧
      Represents final.data (start.cpu.read source) src ∧
      (CodeBacked fetch writable start.data → CodeBacked fetch writable final.data) := by
  subst pc
  obtain ⟨header, body⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_, _, _, _, _, size, _⟩ := of_decide_eq_true header
  obtain ⟨final, ran, pos, progress⟩ := scan_correct input (current := start) (index := 0)
    ⟨fun _ _ => rfl, MappedPrefix.empty⟩ (Nat.zero_add _) loaded body
  refine ⟨final, ran, by rw [size]; exact pos, progress, ⟨input.mapped.fits, ?_⟩,
    fun backed => RV32Permissions.code_preserved backed ran⟩
  intro index inside
  rw [progress.memory.frame _ (by rw [addr_nat input.mapped.fits inside]; have := input.apart; omega)]
  exact input.mapped.byte index inside

theorem Progress.output {final : Machine} {result : ByteArray}
    (progress : Progress start final source target offset src count count)
    (fits : (start.cpu.read target).toNat + count ≤ 2 ^ 32)
    (size : result.size = count)
    (values : ∀ pos, pos < count → result.data.getD pos 0 = src.data.getD (offset pos) 0) :
    Represents final.data (final.cpu.read target) result := by
  rw [progress.regs target (.inr (.inr rfl))]
  refine ⟨by rw [size]; exact fits, ?_⟩
  intro pos inside
  have inArray : pos < result.data.size := inside
  rw [size] at inside
  rw [progress.memory.copied pos inside, ← values pos inside, Array.getElem?_eq_getElem inArray]
  simp only [Array.getD, dite_eq_left inArray]
  rfl

end LeanNative.RV32Gather
