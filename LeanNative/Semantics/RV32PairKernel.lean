import LeanNative.Semantics.RV32PairBody

set_option autoImplicit false

namespace LeanNative.RV32PairIteration

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32PairIndex RV32PairWindow RV32ArenaViews
open RV32Buffers
open RV32WriteLoop (Access stores stores_frame storeByte)

def validate (pc base : UInt32) (bytes : List UInt8) (isXor : Bool) : Bool :=
  decide (base.toNat + 65536 ≤ 2^32) && RV32PairPrologue.check pc base bytes isXor &&
  checkImage pc bytes isXor && bodyCheck (image pc bytes) pc base isXor false &&
  bodyCheck (image pc bytes) pc base isXor true

variable {pc base : UInt32} {isXor steady : Bool} {regs out : Reg → UInt32}
  {fetch : Fetch} {bytes : List UInt8}

private theorem saved (preserved : Preserved (after regs isXor steady) out) : Frame regs out := by
  intro reg keep
  have ne (index : Reg) (tmp : temporary index = true) : reg ≠ index := by
    intro same
    rw [same, tmp] at keep
    contradiction
  have five := ne 5 (by decide)
  have six := ne 6 (by decide)
  have seven := ne 7 (by decide)
  have ten := ne 10 (by decide)
  have seventeen := ne 17 (by decide)
  rw [preserved reg five six seven ten seventeen]
  cases steady <;> cases isXor <;>
    simp [after, destination, five, six, seven, ten, seventeen, ne 15 (by decide), ne 16 (by decide)]

theorem iteration (valid : validate pc base bytes isXor = true) (loaded : Loaded fetch pc bytes) :
    Iteration fetch pc base isXor := by
  intro steady dst src remaining regs data read write cursor hd hs load store extra
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨fits, _⟩, windows⟩, first⟩, rest⟩ := valid
  obtain ⟨ptr, target, source, count⟩ := cursor
  have positive : 0 < value (regs 15) (regs 16) := by rw [count]; omega
  have srcOK : value (regs 13) (regs 14) + value (regs 15) (regs 16) ≤ 65536 := by rw [source, count]; omega
  have dstOK : value (regs 11) (regs 12) + value (regs 15) (regs 16) ≤ 65536 := by rw [target, count]; omega
  have window := loaded_run windows loaded positive srcOK dstOK fits steady data read write
  obtain ⟨prev, srcAddr, dstAddr⟩ := indices positive srcOK dstOK fits isXor steady
  rw [count, Nat.add_sub_cancel] at prev
  rw [source, count, Nat.add_sub_cancel, ← addr_offset] at srcAddr
  rw [target, count, Nat.add_sub_cancel, ← addr_offset] at dstAddr
  rw [← srcAddr] at load
  rw [← dstAddr] at store extra
  have checked : bodyCheck (image pc bytes) pc base isXor steady = true := by
    cases steady
    · exact first
    · exact rest
  have pointer : steady = true → after regs isXor steady 10 = base := by
    intro eq
    subst steady
    cases isXor <;> exact ptr
  obtain ⟨out, ran, result, kept⟩ := body_run isXor steady checked prev pointer data load store extra
  have costEq : cost isXor steady remaining = 17 + bodyCost isXor steady remaining := by
    cases isXor <;> simp [cost, bodyCost, ← Nat.add_assoc]
  refine ⟨out, ?_, ⟨result, ?_, ?_, ?_⟩, saved kept⟩
  · rw [costEq, RV32Permissions.run_append window, storeByte, ← srcAddr, ← dstAddr]
    exact (RV32Permissions.run_loaded loaded ran).1
  · rw [kept 11 (by decide) (by decide) (by decide) (by decide) (by decide),
        kept 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    cases isXor <;> cases steady <;> exact target
  · rw [kept 13 (by decide) (by decide) (by decide) (by decide) (by decide),
        kept 14 (by decide) (by decide) (by decide) (by decide) (by decide)]
    cases isXor <;> cases steady <;> exact source
  · rw [kept 15 (by decide) (by decide) (by decide) (by decide) (by decide),
        kept 16 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prev

theorem linked {fn : RV32PairSource.Kernel 65536} (spec : RV32PairSource.Recurrence fn isXor)
    (valid : validate pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    {data : Bytes} {arena : ByteArray} (initial : Represents data base arena)
    (dst src count : USize) (size hd hs) (cursor : Cursor regs base dst.toNat src.toNat count.toNat)
    {read write : Writable} (access : Access isXor read write (addr base dst.toNat) (addr base src.toNat) count.toNat) :
    ∃ final : Machine, RV32Permissions.run fetch read write (total isXor count.toNat) ⟨⟨pc, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.read 10 = base ∧ Frame regs final.cpu.regs ∧
      Represents final.data base (fn arena dst src count size hd hs) ∧
      final.data = stores isXor (addr base dst.toNat) (addr base src.toNat) count.toNat data ∧
      (∀ address, (∀ index < count.toNat, address ≠ addr base (dst.toNat + index)) → final.data address = data address) ∧
      (CodeBacked fetch write data → CodeBacked fetch write final.data) := by
  have body := iteration valid loaded
  simp only [validate, Bool.and_eq_true] at valid
  obtain ⟨out, ran, result, frame⟩ := entry valid.1.1.1.2 loaded body data cursor (by omega) (by omega) access
  refine ⟨_, ran, rfl, result, frame, spec.represents initial dst src count size hd hs, rfl, ?_,
    fun backed => RV32Permissions.code_preserved backed ran⟩
  intro address outside
  exact stores_frame _ _ _ address _ _ (fun index ok => by rw [addr_offset]; exact outside index ok)

end LeanNative.RV32PairIteration
