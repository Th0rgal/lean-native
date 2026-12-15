import LeanNative.Semantics.RV32ForwardSetup

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

def checkImage (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32) (bits : Fin 32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 206 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat + 2^bits.val ≤ 2^32 ∧ upper + lower = base) &&
    checkPeel code pc upper lower bits && checkSetup code pc lower && checkBody code (pc + 160) bits

def fuel (count : Nat) : Nat :=
  if count = 0 then 2 else if count = 1 then 22 else 20 + (8 + (12 * (count - 1) + 1))

variable {pc base upper lower : UInt32} {regs : Reg → UInt32} {bytes : List UInt8}
  {bits : Fin 32} {readable writable : Writable}

theorem entry_run (checked : checkImage pc bytes base upper lower bits = true)
    (ptr : regs 10 = base) (data : Bytes)
    (range : Range base (regs 11) (regs 12) (regs 14) (regs 13) bits readable writable) :
    ∃ out, RV32Permissions.run (image pc bytes) readable writable (fuel ((regs 13).toNat - (regs 14).toNat))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨regs 1 &&& 0xfffffffe, out⟩,
        forward data base (regs 11) (regs 12) (regs 14) ((regs 13).toNat - (regs 14).toNat)⟩ ∧
      CallerFrame regs out := by
  subst base
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, _, _, _, sum⟩, peel⟩, setup⟩, body⟩ := checked
  by_cases more : regs 14 < regs 13
  · have ran := peel_run peel sum data range more
    have below := UInt32.lt_iff_toNat_lt.mp more
    have limit := (regs 13).toNat_lt
    have inc : (regs 14 + 1).toNat = (regs 14).toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    by_cases last : regs 14 + 1 = regs 13
    · have eq := congrArg UInt32.toNat last
      have count : (regs 13).toNat - (regs 14).toNat = 1 := by omega
      rw [ite_eq_left last] at ran
      rw [count, show fuel 1 = 20 + 2 by rfl, RV32Permissions.run_append ran, forward, forward]
      exact short_return setup sum _ _
    · have diff := mt UInt32.toNat_inj.mp last
      have continues : regs 14 + 1 < regs 13 := by rw [UInt32.lt_iff_toNat_lt]; omega
      have count : (regs 13).toNat - (regs 14).toNat = ((regs 13).toNat - (regs 14 + 1).toNat) + 1 := by omega
      have many : (regs 13).toNat - (regs 14).toNat ≠ 1 := by omega
      have positive : (regs 13).toNat - (regs 14).toNat ≠ 0 := by omega
      rw [ite_eq_right last] at ran
      rw [fuel, ite_eq_right positive, ite_eq_right many, count, Nat.add_sub_cancel,
        RV32Permissions.run_append ran, forward]
      rw [RV32Permissions.run_append (setup_run (readable := readable) (writable := writable)
        setup sum (put data (regs 10 + (regs 12 + regs 14)) (data (regs 10 + (regs 11 + regs 14))))
        (data (regs 10 + (regs 11 + regs 14))))]
      obtain ⟨out, result, kept⟩ := body_return body (prepared_cursor regs)
        (put data (regs 10 + (regs 12 + regs 14)) (data (regs 10 + (regs 11 + regs 14))))
        (range.next more) continues
      exact ⟨out, result, prepared_frame kept⟩
  · have count : (regs 13).toNat - (regs 14).toNat = 0 := by
      rw [UInt32.lt_iff_toNat_lt] at more; omega
    rw [count, forward]
    exact ⟨regs, empty_return peel body data more, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem Kernel.loaded_entry {Buffer : Type} (kernel : Kernel Buffer) (buf : Buffer)
    {fetch : Fetch} {data : Bytes} (checked : checkImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base)
    (initial : Represents data base (kernel.view buf)) (extent : (kernel.view buf).size = 2^bits.val)
    (range : Range base (regs 11) (regs 12) (regs 14) (regs 13) bits readable writable) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (fuel ((regs 13).toNat - (regs 14).toNat))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = base ∧ CallerFrame regs final.cpu.regs ∧
      Represents final.data base (kernel.view (kernel.loop buf (regs 11) (regs 12) (regs 13) (regs 14))) ∧
      final.data = forward data base (regs 11) (regs 12) (regs 14) ((regs 13).toNat - (regs 14).toNat) := by
  obtain ⟨out, ran, kept⟩ := entry_run checked ptr data range
  have result := kernel.forward_represents buf (regs 11) (regs 12) (regs 13) (regs 14) initial
    (by rw [extent]; exact range.srcEnd) (by rw [extent]; exact range.dstEnd)
  have returned : out 10 = regs 10 := kept 10 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, (RV32Permissions.run_loaded loaded ran).1, rfl, returned.trans ptr, kept, result.1, rfl⟩

end LeanNative.RV32ForwardBytes
