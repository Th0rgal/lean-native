import LeanNative.Semantics.RV32ForwardBody

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

structure Range (base src dst index len : UInt32) (bits : Fin 32) (readable writable : Writable) : Prop where
  srcEnd : src.toNat + len.toNat ≤ 2^bits.val
  dstEnd : dst.toNat + len.toNat ≤ 2^bits.val
  access : ∀ pos : UInt32, index ≤ pos → pos < len →
    readable (base + (src + pos)) = true ∧ writable (base + (dst + pos)) = true

def Preserved (before after : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 11 → reg ≠ 14 → reg ≠ 15 → after reg = before reg

variable {code : Fetch} {pc base src dst index len bias : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem Range.bounds (range : Range base src dst index len bits readable writable) (more : index < len) :
    (src + index).toNat < 2^bits.val ∧ (dst + index).toNat < 2^bits.val := by
  have limit : 2^bits.val ≤ 2^32 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt bits.isLt)
  have hs := range.srcEnd
  have hd := range.dstEnd
  rw [UInt32.lt_iff_toNat_lt] at more
  constructor <;> rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)] <;> omega

theorem Range.next (range : Range base src dst index len bits readable writable) (more : index < len) :
    Range base src dst (index + 1) len bits readable writable := by
  refine ⟨range.srcEnd, range.dstEnd, fun pos lo hi => range.access pos ?_ hi⟩
  have limit := len.toNat_lt
  rw [UInt32.lt_iff_toNat_lt] at more
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)] at lo
  rw [UInt32.le_iff_toNat_le]; omega

theorem iterate_forward {exit : UInt32} {cost : Nat} (invariant : UInt32 → (Reg → UInt32) → Prop)
    (step : ∀ pos state memory, invariant pos state → pos < len →
      Range base src dst pos len bits readable writable →
      ∃ nextRegs, RV32Permissions.run code readable writable cost ⟨⟨pc, state⟩, memory⟩ =
        some ⟨⟨if pos + 1 = len then exit else pc, nextRegs⟩,
          put memory (base + (dst + pos)) (memory (base + (src + pos)))⟩ ∧ invariant (pos + 1) nextRegs)
    (cursor : invariant index regs) (data : Bytes)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ finalRegs, RV32Permissions.run code readable writable (cost * (len.toNat - index.toNat))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨exit, finalRegs⟩,
        forward data base src dst index (len.toNat - index.toNat)⟩ ∧ invariant len finalRegs := by
  generalize remaining : len.toNat - index.toNat = count
  induction count generalizing regs data index with
  | zero => exfalso; rw [UInt32.lt_iff_toNat_lt] at more; omega
  | succ count ih =>
    obtain ⟨out, ran, kept⟩ := step index regs data cursor more range
    have limit := len.toNat_lt
    have below := UInt32.lt_iff_toNat_lt.mp more
    have next : (index + 1).toNat = index.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_succ, Nat.add_comm, forward]
    by_cases last : index + 1 = len
    · rw [ite_eq_left last] at ran
      have eq := congrArg UInt32.toNat last
      have done : count = 0 := by omega
      subst count
      rw [last] at kept
      exact ⟨_, ran, kept⟩
    · rw [ite_eq_right last] at ran
      have different := mt UInt32.toNat_inj.mp last
      have continues : index + 1 < len := by rw [UInt32.lt_iff_toNat_lt]; omega
      rw [RV32Permissions.run_append ran]
      exact ih kept (put data (base + (dst + index)) (data (base + (src + index))))
        (range.next more) continues (by omega)

theorem body_run (checked : checkBody code pc bits = true)
    (cursor : Cursor regs base src dst index len bias) (data : Bytes)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ finalRegs, RV32Permissions.run code readable writable (12 * (len.toNat - index.toNat))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + 42, finalRegs⟩,
        forward data base src dst index (len.toNat - index.toNat)⟩ ∧ Preserved regs finalRegs := by
  suffices result : ∃ finalRegs, RV32Permissions.run code readable writable (12 * (len.toNat - index.toNat))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + 42, finalRegs⟩,
        forward data base src dst index (len.toNat - index.toNat)⟩ ∧
      Cursor finalRegs base src dst len len bias ∧ Preserved regs finalRegs by
    obtain ⟨out, ran, _, kept⟩ := result
    exact ⟨out, ran, kept⟩
  refine iterate_forward (fun pos state => Cursor state base src dst pos len bias ∧ Preserved regs state)
    ?_ ⟨cursor, fun _ _ _ _ => rfl⟩ data range more
  intro pos state memory current below bounds
  obtain ⟨hs, hd⟩ := bounds.bounds below
  obtain ⟨read, writeOK⟩ := bounds.access pos (UInt32.le_refl _) below
  refine ⟨_, body_step checked current.1 memory hs hd read writeOK, current.1.advance_cursor _ _, ?_⟩
  intro reg tmp counter byte
  simp [advance, tmp, counter, byte, current.2 reg tmp counter byte]

theorem body_return (checked : checkBody code pc bits = true)
    (cursor : Cursor regs base src dst index len bias) (data : Bytes)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ finalRegs, RV32Permissions.run code readable writable (12 * (len.toNat - index.toNat) + 1)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨regs 1 &&& 0xfffffffe, finalRegs⟩,
        forward data base src dst index (len.toNat - index.toNat)⟩ ∧ Preserved regs finalRegs := by
  obtain ⟨out, ran, kept⟩ := body_run checked cursor data range more
  simp only [checkBody, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, ret⟩, _⟩, _⟩ := checked
  refine ⟨out, ?_, kept⟩
  rw [RV32Permissions.run_append ran]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, ret, execute, State.read,
    kept 1 (by decide) (by decide) (by decide)]

theorem Kernel.loaded_suffix {Buffer : Type} (kernel : Kernel Buffer) (buf : Buffer)
    {entry : UInt32} {bytes : List UInt8} {fetch : Fetch} {data : Bytes}
    (checked : checkBody (image entry bytes) pc bits = true) (loaded : Loaded fetch entry bytes)
    (cursor : Cursor regs base src dst index len bias) (ptr : regs 10 = base)
    (initial : Represents data base (kernel.view buf)) (extent : (kernel.view buf).size = 2^bits.val)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (12 * (len.toNat - index.toNat) + 1)
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = base ∧ Preserved regs final.cpu.regs ∧
      Represents final.data base (kernel.view (kernel.loop buf src dst len index)) ∧
      final.data = forward data base src dst index (len.toNat - index.toNat) := by
  obtain ⟨out, ran, kept⟩ := body_return checked cursor data range more
  have result := kernel.forward_represents buf src dst len index initial
    (by rw [extent]; exact range.srcEnd) (by rw [extent]; exact range.dstEnd)
  exact ⟨_, (RV32Permissions.run_loaded loaded ran).1, rfl,
    (kept 10 (by decide) (by decide) (by decide)).trans ptr, kept, result.1, rfl⟩

end LeanNative.RV32ForwardBytes
