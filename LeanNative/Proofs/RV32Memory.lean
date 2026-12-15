import LeanNative.Semantics.RV32MemoryLocality

set_option autoImplicit false

namespace LeanNative.RV32Memory

private def image : RV32Leaf.Fetch := fun addr =>
  ([0xa3, 0x0f, 0xb5, 0xfe] : List UInt8)[addr.toNat]?

private def initial : Machine :=
  ⟨⟨0, fun reg => if reg = 10 then 32 else 0x1234⟩, fun _ => 0xff⟩

theorem store_witness :
    (step image (· == 31) initial).map (fun final =>
      (final.cpu.pc, final.data 30, final.data 31, final.data 32)) = some (4, 255, 52, 255) := by
  decide +kernel

theorem store_denied : step image (· == 32) initial = none := by
  exact Option.isNone_iff_eq_none.mp (by decide +kernel)

theorem store_mutant :
    (step (fun addr => if addr = 1 then some 0x1f else image addr) (fun _ => true) initial).isNone = true := by
  decide +kernel

private def stackImage : RV32Leaf.Fetch := fun addr =>
  ([0x06, 0xc6, 0x32, 0x44] : List UInt8)[addr.toNat]?

private def stackStart (sp : UInt32) : Machine :=
  ⟨⟨0, fun reg => if reg = 2 then sp else if reg = 1 then 0x12345678 else 0⟩, fun _ => 0xff⟩

theorem stack_roundtrip :
    (run stackImage (fun _ => true) 2 (stackStart 16)).map (fun final =>
      (final.cpu.read 8, final.data 28, final.data 31, final.data 32)) = some (0x12345678, 120, 18, 255) := by
  decide +kernel

theorem stack_reject :
    (step stackImage (· != 31) (stackStart 16)).isNone = true ∧
    (step stackImage (fun _ => true) (stackStart 17)).isNone = true ∧
    stackAt (fun addr => ([2, 64] : List UInt8)[addr.toNat]?) 0 = none := by decide +kernel

theorem stack_offset_mutant :
    (run (fun addr => if addr = 2 then some 0x22 else stackImage addr) (fun _ => true) 2
      (stackStart 16)).map (fun final => final.cpu.read 8) = some 0xffffffff := by decide +kernel

-- lbu x1, -1(x10). Changing the first byte to 0x03 selects x0.
private def loadImage : RV32Leaf.Fetch := fun addr =>
  ([0x83, 0x40, 0xf5, 0xff] : List UInt8)[addr.toNat]?

private def loadStart : Machine :=
  { initial with data := fun addr => if addr = 31 then 0x80 else 0x11 }

theorem load_witness :
    (step loadImage (· == 31) loadStart).map (fun final =>
      (final.cpu.pc, final.cpu.read 1, final.cpu.read 10, final.data 31)) =
      some (4, 128, 32, 128) := by decide +kernel

private def loadZeroImage : RV32Leaf.Fetch := fun addr =>
  if addr = 0 then some 0x03 else loadImage addr

theorem load_x0_witness :
    (step loadZeroImage (· == 31) loadStart).map (fun final =>
      (final.cpu.pc, final.cpu.read 0, final.cpu.regs 0, final.cpu.read 1)) =
      some (4, 0, 0x1234, 0x1234) := by decide +kernel

theorem load_denied :
    (step loadImage (· == 32) loadStart).isNone = true ∧
    (step loadZeroImage (· == 32) loadStart).isNone = true := by decide +kernel

theorem load_signed_opcode_mutant :
    (step (fun addr => if addr = 1 then some 0 else loadImage addr)
      (fun _ => true) loadStart).isNone = true := by decide +kernel

private def words : RV32Leaf.Fetch := fun addr =>
  ([0x23, 0x26, 0x11, 0x1a, 0x03, 0x25, 0xc1, 0x1a] : List UInt8)[addr.toNat]?

theorem word_roundtrip (regs : RV32Leaf.Reg → UInt32) (data : Bytes) (top : regs 2 = 16) :
    (run words (fun addr => decide (444 ≤ addr ∧ addr < 448)) 2 ⟨⟨0, regs⟩, data⟩).map
      (fun final => (final.cpu.pc, final.cpu.read 10, final.data)) =
      some ((8 : UInt32), regs 1, RV32Word.store data 444 (regs 1)) := by
  rw [word_next ⟨true, 2, 1, 428⟩ rfl rfl rfl rfl rfl
    (by simp [WordOp.address, RV32Leaf.State.read, top]; decide)]
  simp only [wordExec, ↓reduceIte, UInt32.zero_add]
  rw [word_next ⟨false, 2, 10, 428⟩
    (by change RV32Leaf.fetchInst words 4 = none; decide +kernel)
    (by change storeAt words 4 = none; decide +kernel)
    (by change stackAt words 4 = none; decide +kernel)
    (by change loadAt words 4 = none; decide +kernel)
    (by change wordAt words 4 = _; decide +kernel)
    (by simp [WordOp.address, RV32Leaf.State.read, top]; decide)]
  simp [run, wordExec, WordOp.address, RV32Leaf.State.read, RV32Leaf.State.write, top, RV32Word.load_store]

theorem word_mutants :
    wordAt (fun addr => ([0x23, 0x20, 0xa4, 0x80] : List UInt8)[addr.toNat]?) 0 =
      some ⟨true, 8, 10, 0xfffff800⟩ ∧
    wordAt (fun addr => ([0x83, 0x25, 0x04, 0x80] : List UInt8)[addr.toNat]?) 0 =
      some ⟨false, 8, 11, 0xfffff800⟩ ∧
    (step words (fun addr => decide (addr ≠ 447)) (stackStart 16)).isNone = true ∧
    (step words (fun _ => true) (stackStart 17)).isNone = true ∧
    (step (fun addr => ([0x03, 0x20, 0xc1, 0x1a] : List UInt8)[addr.toNat]?)
      (fun addr => decide (addr ≠ 445)) (stackStart 16)).isNone = true ∧
    wordAt (fun addr => if addr = 3 then none else words addr) 0 = none ∧
    wordAt (fun addr => if addr = 1 then some 0x16 else words addr) 0 = none := by decide +kernel

private def compactImage : RV32Leaf.Fetch := fun addr =>
  ([0x08, 0x41, 0x02, 0x85] : List UInt8)[addr.toNat]?

private def table : RV32Leaf.Fetch := fun addr =>
  ([0x35, 0x12, 0x00, 0x80] : List UInt8)[(addr - 32).toNat]?

theorem compact_jump :
    (mappedRun compactImage table (fun _ => false) 2 initial).map
      (fun final => (final.cpu.pc, final.cpu.read 10, final.data 32)) =
      some (0x80001234, 0x80001235, 0xff) := by decide +kernel

theorem compact_fields :
    compactAt (fun addr => ([0x7c, 0x5c] : List UInt8)[addr.toNat]?) 0 = some ⟨8, 15, 124⟩ ∧
    compactAt (fun addr => ([0xc0, 0x43] : List UInt8)[addr.toNat]?) 0 = some ⟨15, 8, 4⟩ ∧
    compactAt (fun addr => ([0x24, 0x41] : List UInt8)[addr.toNat]?) 0 = some ⟨10, 9, 64⟩ := by
  decide +kernel

theorem compact_mutants :
    (mappedStep compactImage table (fun addr => decide (addr = 35)) initial).isNone = true ∧
    (mappedStep compactImage (fun addr => if addr = 34 then none else table addr)
      (fun _ => false) initial).isNone = true ∧
    (mappedStep image table (fun _ => false) initial).isNone = true ∧
    (readOnlyWord (fun _ => some 0) (fun _ => false) 33).isNone = true ∧
    (compactAt (fun _ => some 0x40) 1).isNone = true ∧
    (compactAt (fun addr => ([0x08, 0xc1] : List UInt8)[addr.toNat]?) 0).isNone = true := by decide +kernel

/-- The extra writable byte changes neither the store nor the adjacent sentinel. -/
theorem widen_store_witness :
    ∃ final, run image (· == 31) 1 initial = some final ∧
      run image (fun p => decide (p = 31 ∨ p = 32)) 1 initial = some final ∧
      final.data 31 = 52 ∧ final.data 32 = initial.data 32 := by
  refine ⟨_, rfl, run_widen (a := (· == 31)) (fun p h => by simp_all) rfl, rfl, rfl⟩

/-- Extending RAM away from the table succeeds; granting its last byte breaks the read. -/
theorem mapped_widen_boundary :
    (mappedRun compactImage table (· == 36) 2 initial).map (·.cpu.pc) = some 0x80001234 ∧
    (mappedRun compactImage table (· == 35) 2 initial).isNone = true := by decide +kernel

end LeanNative.RV32Memory
