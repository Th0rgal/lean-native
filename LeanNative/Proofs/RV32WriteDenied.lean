import LeanNative.Proofs.RV32WriteLoopImages

set_option autoImplicit false

namespace LeanNative.RV32WriteDenied

open RV32Memory RV32Scalar RV32WriteLoop
open RV32Permissions (run step)

def start (pc : UInt32) : Machine :=
  ⟨⟨pc, fun reg => if reg = 10 then 0x1000 else if reg = 11 then 2 else
    if reg = 12 then 0x2000 else 0⟩,
    fun addr => if addr = 0x1000 then 0x11 else if addr = 0x1001 then 0x22 else
      if addr = 0x2000 then 0x33 else if addr = 0x2001 then 0x44 else 0⟩

def Trace (pc : UInt32) (bytes : List UInt8) (fuel : Nat) (offset denied : UInt32)
    (high : UInt8) : Prop :=
  let code := image pc bytes
  let allow : Writable := fun _ => true
  let writes : Writable := fun addr => decide (addr ≠ denied)
  ∃ mid, run code allow writes fuel (start pc) = some mid ∧
    mid.cpu.pc = pc + offset ∧ mid.data 0x1000 = 0x11 ∧ mid.data 0x1001 = high ∧
    (storeAt code mid.cpu.pc).map (fun op => op.address mid.cpu) = some denied ∧
    step code allow writes mid = none ∧ (step code allow allow mid).isSome = true ∧
    ∀ extra, run code allow writes (fuel + 1 + extra) (start pc) = none

private theorem trace {pc : UInt32} {bytes : List UInt8} {fuel : Nat} {offset denied : UInt32}
    {high : UInt8}
    (checked : let code := image pc bytes
               let allow : Writable := fun _ => true
               let writes : Writable := fun addr => decide (addr ≠ denied)
               (run code allow writes fuel (start pc)).any (fun mid =>
                 decide (mid.cpu.pc = pc + offset ∧ mid.data 0x1000 = 0x11 ∧ mid.data 0x1001 = high ∧
                   (storeAt code mid.cpu.pc).map (fun op => op.address mid.cpu) = some denied) &&
                 (step code allow writes mid).isNone && (step code allow allow mid).isSome) = true) :
    Trace pc bytes fuel offset denied high := by
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
  obtain ⟨mid, ran, ⟨⟨pos, low, upper, address⟩, failed⟩, allowed⟩ := checked
  refine ⟨mid, ran, pos, low, upper, address, failed, allowed, fun extra => RV32Permissions.failed_more ?_ extra⟩
  rw [RV32Permissions.run_append ran, RV32Permissions.run, failed]
  rfl

theorem copy_first : Trace copyBytesPC copyBytesBytes 7 28 0x1001 0x22 := by
  apply trace; decide +kernel

theorem xor_first : Trace xorBytesPC xorBytesBytes 9 36 0x1001 0x22 := by
  apply trace; decide +kernel

theorem copy_partial : Trace copyBytesPC copyBytesBytes 14 28 0x1000 0x44 := by
  apply trace; decide +kernel

theorem xor_partial : Trace xorBytesPC xorBytesBytes 18 36 0x1000 0x66 := by
  apply trace; decide +kernel

end LeanNative.RV32WriteDenied
