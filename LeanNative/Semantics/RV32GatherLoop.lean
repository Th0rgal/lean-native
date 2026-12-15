import LeanNative.Semantics.RV32GatherLoopInit
import LeanNative.Semantics.RV32GatherLoopCopy
import LeanNative.Semantics.RV32GatherSelect

set_option autoImplicit false

namespace LeanNative.RV32GatherLoop

open RV32Leaf RV32Scalar RV32Memory RV32GatherSelect

def source (src first second threshold : UInt32) (pos : Nat) :=
  offset first second threshold (UInt32.ofNat pos) + src

def destination (dst : UInt32) (pos : Nat) := dst + UInt32.ofNat pos

def Kept (before result : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 9 → reg ≠ 10 → reg ≠ 12 → reg ≠ 15 → result reg = before reg

theorem checked_run {pc exit first second : UInt32} {copyBytes selectBytes : List UInt8}
    (copy : RV32GatherLoopCopy.check pc copyBytes exit = true)
    (select : RV32GatherSelect.check (pc + 20) selectBytes first second pc = true)
    {fetch : Fetch} (loadedCopy : Loaded fetch pc copyBytes)
    (loadedSelect : Loaded fetch (pc + 20) selectBytes)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable)
    (src dst threshold : UInt32) (index count : Nat) (small : count < 2^32) (more : index < count)
    (base : regs 14 = src) (out : regs 8 = dst) (cut : regs 11 = threshold)
    (start : regs 10 = UInt32.ofNat index) (stop : regs 13 = UInt32.ofNat count)
    (bound : ∀ pos, pos < count → (offset first second threshold (UInt32.ofNat pos)).toNat < 65536)
    (reads : ∀ pos, pos < count → readable (source src first second threshold pos) = true)
    (writes : ∀ pos, pos < count → writable (destination dst pos) = true)
    (apart : ∀ pos, pos < count → ∀ other, other < count →
      source src first second threshold pos ≠ destination dst other) :
    ∃ steps result final, RV32Permissions.run fetch readable writable steps ⟨⟨pc + 20, regs⟩, data⟩ =
      some ⟨⟨exit, result⟩, final⟩ ∧ Kept regs result ∧ result 10 = UInt32.ofNat count ∧
      (∀ pos, index ≤ pos → pos < count →
        final (destination dst pos) = data (source src first second threshold pos)) ∧
      (∀ addr, (∀ pos, index ≤ pos → pos < count → addr ≠ destination dst pos) → final addr = data addr) := by
  let mid := after regs first second
  let next := RV32GatherLoopCopy.copied mid data
  let updated := put data (destination dst index) (data (source src first second threshold index))
  have ran := RV32GatherSelect.checked_run select loadedSelect regs data readable writable
    (by rw [cut, start]; exact bound index more)
  have input : mid 9 + mid 14 = source src first second threshold index := by
    change offset first second (regs 11) (regs 10) + regs 14 = _
    rw [cut, start, base]; rfl
  have output : mid 8 + mid 10 = destination dst index := by
    change regs 8 + regs 10 = _
    rw [out, start]; rfl
  have advance : mid 10 + 1 = UInt32.ofNat (index + 1) := by
    change regs 10 + 1 = _
    rw [start, UInt32.ofNat_add]; rfl
  have step := RV32GatherLoopCopy.checked_run copy loadedCopy mid data readable writable
    (by rw [input]; exact reads index more) (by rw [output]; exact writes index more)
  rw [input, output, advance, show mid 13 = UInt32.ofNat count from stop] at step
  have kept : Kept regs next := by
    intro reg notNine notTen notTwelve notFifteen
    simp [next, RV32GatherLoopCopy.copied, mid, after, notNine, notTen, notTwelve, notFifteen]
  let fuel := (if regs 11 < regs 10 then 5 else 6) + 6
  have joined := RV32Permissions.run_append ran 6
  by_cases done : index + 1 = count
  · rw [done, ite_eq_left rfl] at step
    refine ⟨fuel, next, updated, joined.trans step, kept, advance.trans (congrArg UInt32.ofNat done), ?_, ?_⟩
    · intro pos lower upper
      rw [show pos = index by omega]; simp [updated, put]
    · intro addr outside; exact ite_eq_right (outside index (Nat.le_refl _) more)
  have ne : UInt32.ofNat (index + 1) ≠ UInt32.ofNat count := by
    intro eq
    have same := congrArg UInt32.toNat eq
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt small] at same
    contradiction
  rw [ite_eq_right ne] at step
  obtain ⟨steps, result, final, tail, frame, last, contents, exterior⟩ :=
    checked_run copy select loadedCopy loadedSelect next updated readable writable src dst threshold
      (index + 1) count small (by omega) base out cut advance stop bound reads writes apart
  refine ⟨fuel + steps, result, final, ?_, ?_, last, ?_, ?_⟩
  · rw [RV32Permissions.run_append (joined.trans step)]; exact tail
  · intro reg firstNe secondNe thirdNe fourthNe
    exact (frame reg firstNe secondNe thirdNe fourthNe).trans (kept reg firstNe secondNe thirdNe fourthNe)
  · intro pos lower upper
    by_cases here : pos = index
    · subst pos
      rw [exterior]; · simp [updated, put]
      intro other low high same
      have cancelled := congrArg (fun addr => addr - dst) same
      simp only [destination, UInt32.add_comm dst, UInt32.add_sub_cancel] at cancelled
      have eq := congrArg UInt32.toNat cancelled
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at eq
      omega
    rw [contents pos (by omega) upper]
    exact ite_eq_right (apart pos upper index more)
  · intro addr outside
    rw [exterior addr (fun pos low => outside pos (by omega))]
    exact ite_eq_right (outside index (Nat.le_refl _) more)
termination_by count - index

end LeanNative.RV32GatherLoop
