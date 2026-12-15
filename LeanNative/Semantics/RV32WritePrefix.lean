import LeanNative.Semantics.RV32WriteLoop
import LeanNative.Semantics.RV32FoldBytes

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers
open RV32FoldBytes (PrefixRep prefixRep_iff)

private def takeBytes (buffer : ByteArray) (count : Nat) : ByteArray :=
  ⟨(buffer.data.toList.take count).toArray⟩

private theorem take_size {buffer : ByteArray} {count : Nat} (fits : count ≤ buffer.size) :
    (takeBytes buffer count).size = count := by
  change count ≤ buffer.data.size at fits
  simp only [takeBytes, ByteArray.size, List.size_toArray, List.length_take, Array.length_toList, Nat.min_eq_left fits]

private theorem sliced {buffer : ByteArray} {count index : Nat}
    (_fits : count ≤ buffer.size) (inside : index < count) :
    (takeBytes buffer count).data[index]? = buffer.data[index]? := by
  simp only [takeBytes, List.getElem?_toArray, List.getElem?_take, ite_eq_left inside, Array.getElem?_toList]

private theorem slice_rep {buffer : ByteArray} {count : Nat} {data : Bytes} {base : UInt32}
    (fits : count ≤ buffer.size) (rep : PrefixRep data base buffer count) :
    Represents data base (takeBytes buffer count) := by
  have size := take_size fits
  obtain ⟨bound, bytes⟩ := prefixRep_iff.mp rep
  refine ⟨by rw [size]; exact bound, fun index inside => ?_⟩
  rw [size] at inside
  exact (sliced fits inside).trans (bytes index inside)

theorem Placed.prefix_execution {pc bytes fn isXor budget size}
    (placed : Placed pc bytes fn isXor budget size) {fetch : Fetch} (loaded : Loaded fetch pc bytes)
    (regs : Reg → UInt32) (data : Bytes) (dst src : ByteArray)
    (hd : (regs 11).toNat ≤ dst.size) (hs : (regs 11).toNat ≤ src.size)
    (target : PrefixRep data (regs 10) dst (regs 11).toNat)
    (source : PrefixRep data (regs 12) src (regs 11).toNat)
    (apart : (regs 10).toNat + (regs 11).toNat ≤ (regs 12).toNat ∨
      (regs 12).toNat + (regs 11).toNat ≤ (regs 10).toNat)
    (link : aligned false (regs 1)) (readable writable : Writable)
    (access : Access isXor readable writable (regs 10) (regs 12) (regs 11).toNat) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (budget (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 ∧ final.cpu.read 10 = regs 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = regs reg) ∧
      PrefixRep final.data (regs 10) (fn dst (regs 11) src hd hs) (regs 11).toNat ∧
      PrefixRep final.data (regs 12) src (regs 11).toNat ∧
      (∀ address, (∀ index < (regs 11).toNat, address ≠ addr (regs 10) index) → final.data address = data address) ∧
      (CodeBacked fetch writable data → CodeBacked fetch writable final.data) ∧
      (image pc bytes (regs 1) = none → RV32Permissions.FirstExit fetch pc bytes readable writable
        (budget (regs 11)) ⟨⟨pc, regs⟩, data⟩ final) := by
  have dsize : (takeBytes dst (regs 11).toNat).size = (regs 11).toNat := by
    exact take_size hd
  have ssize : (takeBytes src (regs 11).toNat).size = (regs 11).toNat := by
    exact take_size hs
  obtain ⟨final, ran, returned, pointer, preserved, result, input, frame⟩ :=
    placed.execution fetch loaded regs data _ _ (Nat.le_of_eq dsize.symm) (Nat.le_of_eq ssize.symm) (slice_rep hd target)
      (slice_rep hs source) (by unfold Separate; rw [dsize, ssize]; exact apart) link readable writable access
  refine ⟨final, ran, returned, pointer, preserved, prefixRep_iff.mpr ⟨(prefixRep_iff.mp target).1, ?_⟩,
    prefixRep_iff.mpr ⟨(prefixRep_iff.mp source).1, ?_⟩, frame⟩
  · intro index inside
    have small := placed.source.result _ (regs 11) _ (Nat.le_of_eq dsize.symm) (Nat.le_of_eq ssize.symm)
    have byte := result.byte index (by rw [small.1, dsize]; exact inside)
    rw [small.2, ite_eq_left inside, sliced hs inside, sliced hd inside] at byte
    rw [(placed.source.result dst (regs 11) src hd hs).2, ite_eq_left inside]
    exact byte
  · intro index inside
    exact (sliced hs inside).symm.trans (input.byte index (by rw [ssize]; exact inside))

end LeanNative.RV32WriteLoop
