import LeanNative.Semantics.RV32ArenaSplice
import LeanNative.Semantics.RV32ArenaViews
import LeanNative.Semantics.RV32WriteLoop

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers RV32ArenaViews

def arenaResult (fn : Kernel) (arena : ByteArray) (dst src : Nat) (count : UInt32)
    (hd : dst + count.toNat ≤ arena.size) (hs : src + count.toNat ≤ arena.size) : ByteArray :=
  splice arena dst (fn (arena.extract dst (dst + count.toNat)) count
    (arena.extract src (src + count.toNat)) (Nat.le_of_eq (extract_size hd).symm)
    (Nat.le_of_eq (extract_size hs).symm))

theorem Recurrence.arena_result {fn isXor} (spec : Recurrence fn isXor)
    (arena : ByteArray) (dst src : Nat) (count : UInt32) (hd hs) :
    (arenaResult fn arena dst src count hd hs).size = arena.size ∧
    ∀ index : Nat, (arenaResult fn arena dst src count hd hs).data[index]? =
      if dst ≤ index ∧ index < dst + count.toNat then
        (arena.data[src + (index - dst)]?).bind fun input =>
          (arena.data[index]?).map (combine isXor input)
      else arena.data[index]? := by
  have result := spec.result _ count _ (Nat.le_of_eq (extract_size hd).symm) (Nat.le_of_eq (extract_size hs).symm)
  have length := result.1.trans (extract_size hd)
  unfold arenaResult
  refine ⟨splice_size (by rw [length]; exact hd), fun index => ?_⟩
  rw [splice_byte (by rw [length]; exact hd), length]
  split
  · rename_i inside
    have small : index - dst < count.toNat := by omega
    rw [result.2, ite_eq_left small, extract_byte hs small, extract_byte hd small, Nat.add_sub_of_le inside.1]
  · rfl

theorem Placed.arena_execution {pc bytes fn isXor budget size}
    (placed : Placed pc bytes fn isXor budget size) {fetch : Fetch} (loaded : Loaded fetch pc bytes)
    (regs : Reg → UInt32) {data : Bytes} {base : UInt32} {arena : ByteArray}
    (initial : Represents data base arena) (dst src : Nat)
    (target : regs 10 = addr base dst) (source : regs 12 = addr base src)
    (hd : dst + (regs 11).toNat ≤ arena.size) (hs : src + (regs 11).toNat ≤ arena.size)
    (apart : dst + (regs 11).toNat ≤ src ∨ src + (regs 11).toNat ≤ dst)
    (link : aligned false (regs 1)) (readable writable : Writable)
    (access : Access isXor readable writable (regs 10) (regs 12) (regs 11).toNat) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable (budget (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 ∧ final.cpu.read 10 = regs 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = regs reg) ∧
      Represents final.data base (arenaResult fn arena dst src (regs 11) hd hs) ∧
      (∀ address, (∀ index < (regs 11).toNat, address ≠ addr (regs 10) index) → final.data address = data address) ∧
      (CodeBacked fetch writable data → CodeBacked fetch writable final.data) ∧
      (image pc bytes (regs 1) = none → RV32Permissions.FirstExit fetch pc bytes readable writable
        (budget (regs 11)) ⟨⟨pc, regs⟩, data⟩ final) := by
  have destView := extract_represents initial hd
  have srcView := extract_represents initial hs
  rw [← target] at destView
  rw [← source] at srcView
  have disjoint := separate_intervals initial.fits hd hs apart
  rw [← target, ← source] at disjoint
  have dstFits := Nat.le_of_eq (extract_size hd).symm
  have srcFits := Nat.le_of_eq (extract_size hs).symm
  obtain ⟨final, ran, returned, pointer, preserved, result, _, frame, rest⟩ :=
    placed.execution fetch loaded regs data _ _ dstFits srcFits destView srcView
      (by unfold Separate; rw [extract_size hd, extract_size hs]; exact disjoint) link readable writable access
  refine ⟨final, ran, returned, pointer, preserved, ?_, frame, rest⟩
  have length := (placed.source.result _ (regs 11) _ dstFits srcFits).1.trans (extract_size hd)
  rw [target] at result frame
  exact splice_represents initial (by rw [length]; exact hd) result (by rw [length]; exact frame)

end LeanNative.RV32WriteLoop
