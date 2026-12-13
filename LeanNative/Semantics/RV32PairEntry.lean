import LeanNative.Semantics.RV32PairSetup

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

def checkPairImage (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32) (bits : Fin 32) : Bool :=
  let code := image pc bytes
  decide (236 ≤ bytes.length ∧ pc.toNat + bytes.length ≤ 2^32 ∧ upper + lower = base ∧
    base.toNat + 2^bits.val ≤ 2^32) && checkPairPeel code pc upper lower bits &&
    checkPairSetup code pc lower && checkPair code (pc + 142) bits

def pairFuel (len : UInt32) : Nat :=
  25 + (if len = 1 then 2 else 5 + (11 * (len.toNat - 1) + 2))

variable {pc base upper lower : UInt32} {regs : Reg → UInt32} {bytes : List UInt8}
  {bits : Fin 32} {readable writable : Writable}

theorem pair_entry (checked : checkPairImage pc bytes base upper lower bits = true)
    (ptr : regs 10 = base) (data : Bytes)
    (range : Range base (regs 11) (regs 12) 0 (regs 13) bits readable writable) (more : 0 < regs 13) :
    ∃ out, RV32Permissions.run (image pc bytes) readable writable (pairFuel (regs 13))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨regs 1 &&& 0xfffffffe, out⟩,
        forward data base (regs 11) (regs 12) 0 (regs 13).toNat⟩ ∧ CallerFrame regs out := by
  subst base
  simp only [checkPairImage, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, _, sum, _⟩, peel⟩, setup⟩, body⟩ := checked
  have ran := pair_peel peel sum data range more
  have first := UInt32.lt_iff_toNat_lt.mp more
  rw [UInt32.toNat_zero] at first
  have expand : forward data (regs 10) (regs 11) (regs 12) 0 (regs 13).toNat =
      forward (put data (regs 10 + regs 12) (data (regs 10 + regs 11))) (regs 10) (regs 11) (regs 12) 1
        ((regs 13).toNat - 1) := by
    conv => lhs; arg 6; rw [← Nat.sub_add_cancel first]
    rw [forward, UInt32.add_zero, UInt32.add_zero, UInt32.zero_add]
  rw [pairFuel, RV32Permissions.run_append ran, expand]
  by_cases short : regs 13 = 1
  · rw [ite_eq_left short, ite_eq_left short, short, UInt32.toNat_one, Nat.sub_self, forward]
    exact pair_short setup sum bits readable writable _
  · rw [ite_eq_right short, ite_eq_right short]
    have diff := mt UInt32.toNat_inj.mp short
    rw [UInt32.toNat_one] at diff
    have continues : 1 < regs 13 := by rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_one]; omega
    exact pair_return setup body sum _ (range.next more) continues

theorem Kernel.loaded_pair_entry {Buffer : Type} (kernel : Kernel Buffer) (buf : Buffer)
    {fetch : Fetch} {data : Bytes} (checked : checkPairImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base)
    (initial : Represents data base (kernel.view buf)) (extent : (kernel.view buf).size = 2^bits.val)
    (range : Range base (regs 11) (regs 12) 0 (regs 13) bits readable writable) (more : 0 < regs 13) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (pairFuel (regs 13))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = base ∧ CallerFrame regs final.cpu.regs ∧
      Represents final.data base (kernel.view (kernel.loop buf (regs 11) (regs 12) (regs 13) 0)) ∧
      final.data = forward data base (regs 11) (regs 12) 0 (regs 13).toNat := by
  obtain ⟨out, ran, kept⟩ := pair_entry checked ptr data range more
  have result := kernel.forward_represents buf (regs 11) (regs 12) (regs 13) 0 initial
    (by rw [extent]; exact range.srcEnd) (by rw [extent]; exact range.dstEnd)
  have returned : out 10 = regs 10 := kept 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, (RV32Permissions.run_loaded loaded ran).1, rfl, returned.trans ptr, kept, result.1, rfl⟩

end LeanNative.RV32ForwardBytes
