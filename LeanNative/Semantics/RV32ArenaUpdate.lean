import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

def checkUpdate (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32)
    (bits : Fin 32) (flag : UInt32) (marker : UInt8) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 64 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat + 2^bits.val ≤ 2^32 ∧ upper + lower = base ∧ flag.toNat < 2^bits.val ∧
    fetchInst code pc = some (.srli 13 11 bits) ∧
    fetchInst code (pc + 4) = some (.equality true true 13 0 30) ∧
    fetchInst code (pc + 6) = some (.immediate 11 0 upper) ∧
    fetchInst code (pc + 10) = some (.immediate 11 11 lower) ∧
    fetchInst code (pc + 14) = some (.equality false false 10 11 48) ∧
    fetchInst code (pc + 18) = some (.li 10 marker.toUInt32) ∧
    fetchInst code (pc + 24) = some (.immediate 10 0 upper) ∧
    fetchInst code (pc + 28) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 32) = some (.jr 1) ∧
    fetchInst code (pc + 34) = some (.immediate 13 0 upper) ∧
    fetchInst code (pc + 38) = some (.immediate 13 13 lower) ∧
    fetchInst code (pc + 42) = some (.equality false false 10 13 20) ∧
    fetchInst code (pc + 46) = some (.compact .add 11 11 13) ∧
    fetchInst code (pc + 52) = some (.immediate 10 0 upper) ∧
    fetchInst code (pc + 56) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 60) = some (.jr 1) ∧ bytes.drop 62 = [0, 0]) &&
    RV32WriteLoaded.check code (pc + 20) ⟨11, 10, flag⟩ &&
    RV32WriteLoaded.check code (pc + 48) ⟨11, 12, 0⟩

def update (arena : ByteArray) (index : UInt32) (value : UInt8) (flag : UInt32) (marker : UInt8)
    (valid : flag.toNat < arena.size) : ByteArray :=
  if inside : index.toNat < arena.size then arena.set index.toNat value inside
  else arena.set flag.toNat marker valid

theorem update_correct {pc base upper lower bytes bits flag marker}
    (checked : checkUpdate pc bytes base upper lower bits flag marker = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) {data : Bytes} {arena : ByteArray}
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (valid : flag.toNat < arena.size) {regs : Reg → UInt32} (ptr : regs 10 = base)
    (readable writable : Writable)
    (access : writable (base + (if (regs 11).toNat < arena.size then regs 11 else flag)) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable 10 ⟨⟨pc, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.read 10 = base ∧
      Represents final.data base (update arena (regs 11) (regs 12).toUInt8 flag marker valid) ∧
      (∀ address, address ≠ base + (if (regs 11).toNat < arena.size then regs 11 else flag) →
        final.data address = data address) ∧
      ∀ reg, reg ≠ 11 → reg ≠ 13 → final.cpu.read reg = (State.mk pc regs).read reg := by
  simp only [checkUpdate, Bool.and_eq_true, RV32WriteLoaded.check, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, _, _, sum, _, shift, branch, flui, faddi, fptr, li, fupper, flower, fret,
    lui, addi, guardPtr, add, hi, lo, ret, _⟩, fscalar, fstore⟩, scalar, store⟩ := checked
  have test := index_test (fun reg => if reg = 12 then 0 else regs reg) bits
  simp [index64, ← extent] at test
  by_cases inside : (regs 11).toNat < arena.size
  · have zero := test.mpr inside
    have frame := put_set initial (regs 11).toNat (regs 12).toUInt8 inside
    simp only [addr, UInt32.ofNat_toNat] at frame
    rw [ite_eq_left inside] at access ⊢
    rw [update, dite_eq_left inside]
    refine ⟨⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then base else if reg = 11 then
      base + regs 11 else if reg = 13 then base else regs reg⟩, put data (base + regs 11) (regs 12).toUInt8⟩,
      (RV32Permissions.run_loaded loaded ?_).1, rfl, rfl, frame.1, frame.2, ?_⟩
    · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, shift, branch, zero,
        lui, addi, guardPtr, add, hi, lo, ret, scalar, store, execute, Op.eval, State.read,
        State.write, UInt32.add_assoc, sum, ptr, write, Store.address, UInt32.add_comm (regs 11) base,
        access, guard]
      funext reg
      by_cases null : reg = 0
      · subst reg; rfl
      by_cases out : reg = 10
      · subst reg; rfl
      by_cases tmp : reg = 13
      · subst reg; rfl
      simp [null, out, tmp]
    · intro reg index tmp
      by_cases out : reg = 10
      · subst reg; exact ptr.symm
      simp [State.read, index, tmp, out]
  · have nonzero := mt test.mp inside
    have frame := put_set initial flag.toNat marker valid
    simp only [addr, UInt32.ofNat_toNat] at frame
    rw [ite_eq_right inside] at access ⊢
    rw [update, dite_eq_right inside]
    refine ⟨⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then base else if reg = 11 then
      base else if reg = 13 then regs 11 >>> UInt32.ofNat bits.val else regs reg⟩, put data (base + flag) marker⟩,
      (RV32Permissions.run_loaded loaded ?_).1, rfl, rfl, frame.1, frame.2, ?_⟩
    · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, shift, branch, nonzero,
        flui, faddi, fptr, li, fupper, flower, fret, fscalar, fstore, execute, State.read,
        State.write, UInt32.add_assoc, sum, ptr, write, Store.address, access, guard]
      funext reg
      by_cases null : reg = 0
      · subst reg; rfl
      by_cases out : reg = 10
      · subst reg; rfl
      by_cases index : reg = 11
      · subst reg; rfl
      simp [null, out, index]
    · intro reg index tmp
      by_cases out : reg = 10
      · subst reg; exact ptr.symm
      simp [State.read, index, tmp, out]

end LeanNative.RV32ArenaGuard
