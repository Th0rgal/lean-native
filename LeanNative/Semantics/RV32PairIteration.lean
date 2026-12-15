import LeanNative.Semantics.RV32PairPrologue
import LeanNative.Semantics.RV32PairSource
import LeanNative.Semantics.RV32WriteRun

set_option autoImplicit false

namespace LeanNative.RV32PairIteration

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32PairIndex RV32PairPrologue
open RV32WriteLoop (Access stores storeByte)

def Cursor (regs : Reg → UInt32) (base : UInt32) (dst src count : Nat) : Prop :=
  regs 10 = base ∧ value (regs 11) (regs 12) = dst ∧ value (regs 13) (regs 14) = src ∧
    value (regs 15) (regs 16) = count

def Frame (before out : Reg → UInt32) : Prop :=
  ∀ reg, temporary reg = false → out reg = before reg

def head (pc : UInt32) (isXor steady : Bool) (count : Nat) : UInt32 :=
  if count = 0 then pc + exitOffset isXor else pc + RV32PairWindow.offset isXor steady

def cost (isXor steady : Bool) (remaining : Nat) : Nat :=
  (if isXor then 25 else 23) + (if steady then 0 else if remaining = 0 then 2 else 3)

def fuel (isXor : Bool) : Bool → Nat → Nat
  | _, 0 => 1
  | steady, remaining + 1 => cost isXor steady remaining + fuel isXor true remaining

def Iteration (fetch : Fetch) (pc base : UInt32) (isXor : Bool) : Prop :=
  ∀ (steady : Bool) (dst src remaining : Nat) (regs : Reg → UInt32) (data : Bytes)
    (read write : Writable), Cursor regs base dst src (remaining + 1) →
    dst + remaining < 65536 → src + remaining < 65536 →
    read (addr (addr base src) remaining) = true → write (addr (addr base dst) remaining) = true →
    (isXor = true → read (addr (addr base dst) remaining) = true) →
    ∃ out, RV32Permissions.run fetch read write (cost isXor steady remaining)
      ⟨⟨pc + RV32PairWindow.offset isXor steady, regs⟩, data⟩ =
      some ⟨⟨head pc isXor true remaining, out⟩,
        storeByte isXor data (addr base dst) (addr base src) remaining⟩ ∧
      Cursor out base dst src remaining ∧ Frame regs out

variable {fetch : Fetch} {pc base : UInt32} {isXor : Bool} {bytes : List UInt8}
  {read write : Writable} {dst src count : Nat} {regs : Reg → UInt32}

theorem iterate (checked : check pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (body : Iteration fetch pc base isXor) (steady : Bool) (data : Bytes)
    (cursor : Cursor regs base dst src count) (hd : dst + count ≤ 65536) (hs : src + count ≤ 65536)
    (access : Access isXor read write (addr base dst) (addr base src) count) :
    ∃ out, RV32Permissions.run fetch read write (fuel isXor steady count)
      ⟨⟨head pc isXor steady count, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, out⟩, stores isXor (addr base dst) (addr base src) count data⟩ ∧
      out 10 = base ∧ Frame regs out := by
  induction count generalizing regs data steady with
  | zero =>
    refine ⟨regs, ?_, cursor.1, fun _ _ => rfl⟩
    rw [head, ite_eq_left rfl, stores, fuel]
    exact finish checked loaded data
  | succ remaining ih =>
    obtain ⟨load, store, extra⟩ := access remaining (Nat.lt_succ_self _)
    obtain ⟨next, ran, smaller, saved⟩ := body steady dst src remaining regs data read write cursor
      (by omega) (by omega) load store extra
    obtain ⟨out, rest, result, kept⟩ := ih true (storeByte isXor data (addr base dst) (addr base src) remaining)
      smaller (by omega) (by omega) (fun index ok => access index (by omega))
    refine ⟨out, ?_, result, fun reg ok => (kept reg ok).trans (saved reg ok)⟩
    rw [fuel, head, ite_eq_right (Nat.succ_ne_zero _), RV32Permissions.run_append ran, stores]
    rw [saved 1 (by decide)] at rest
    exact rest

def total (isXor : Bool) (count : Nat) : Nat := if count = 0 then 3 else 5 + fuel isXor false count

theorem entry (checked : check pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (body : Iteration fetch pc base isXor) (data : Bytes) (cursor : Cursor regs base dst src count)
    (hd : dst + count ≤ 65536) (hs : src + count ≤ 65536)
    (access : Access isXor read write (addr base dst) (addr base src) count) :
    ∃ out, RV32Permissions.run fetch read write (total isXor count) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, out⟩, stores isXor (addr base dst) (addr base src) count data⟩ ∧
      out 10 = base ∧ Frame regs out := by
  have preserved (word : UInt32) : Frame regs (prepared regs word) := by
    intro reg ok
    have ne : reg ≠ 17 := by intro eq; subst reg; contradiction
    simp [prepared, ne]
  by_cases zero : count = 0
  · subst count
    refine ⟨prepared regs 0, ?_, cursor.1, preserved 0⟩
    rw [total, ite_eq_left rfl, stores]
    exact RV32PairPrologue.empty checked loaded cursor.2.2.2 data
  have positive : 0 < value (regs 15) (regs 16) := by rw [cursor.2.2.2]; omega
  have start := nonempty (read := read) (write := write) checked loaded positive data
  rw [ite_eq_left cursor.1] at start
  have preparedCursor : Cursor (prepared regs base) base dst src count :=
    ⟨cursor.1, cursor.2.1, cursor.2.2.1, cursor.2.2.2⟩
  obtain ⟨out, ran, result, saved⟩ := iterate checked loaded body false data preparedCursor hd hs access
  refine ⟨out, ?_, result, fun reg ok => (saved reg ok).trans (preserved base reg ok)⟩
  rw [total, ite_eq_right zero, RV32Permissions.run_append start]
  rw [head, ite_eq_right zero] at ran
  exact ran

end LeanNative.RV32PairIteration
