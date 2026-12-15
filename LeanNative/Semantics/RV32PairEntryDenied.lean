import LeanNative.Semantics.RV32PairEntry
import LeanNative.Semantics.RV32PairDenied

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf (Reg Fetch Loaded execute Op State)
open RV32Scalar (fetch_loaded)
open RV32Memory (Bytes Writable put readByte Load Store)
open RV32Permissions (run run_append run_loaded failed_more)

variable {pc base upper lower stop : UInt32} {regs : Reg → UInt32} {bytes : List UInt8}
  {bits : Fin 32} {readable writable : Writable} {fetch : Fetch}

theorem loaded_pair_later (checked : checkPairImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base) (data : Bytes)
    (srcEnd : (regs 11).toNat + (regs 13).toNat ≤ 2^bits.val)
    (dstEnd : (regs 12).toNat + (regs 13).toNat ≤ 2^bits.val)
    (lo : 0 < stop) (hi : stop < regs 13)
    (earlier : ∀ pos : UInt32, pos < stop → readable (base + (regs 11 + pos)) = true ∧
      writable (base + (regs 12 + pos)) = true)
    (bad : PairDenied base (regs 11) (regs 12) stop readable writable) :
    let canRead := readable (base + (regs 11 + stop))
    let committed := forward data base (regs 11) (regs 12) 0 stop.toNat
    (∃ out, run fetch readable writable (30 + (11 * (stop.toNat - 1) + if canRead then 7 else 5))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if canRead then pc + 170 else pc + 162, out⟩, committed⟩ ∧
      RV32Permissions.step fetch readable writable
        ⟨⟨if canRead then pc + 170 else pc + 162, out⟩, committed⟩ = none) ∧
    run fetch readable writable (pairFuel (regs 13)) ⟨⟨pc, regs⟩, data⟩ = none := by
  subst base
  simp only [checkPairImage, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, _, sum, _⟩, peel⟩, setup⟩, body⟩ := checked
  have pos := UInt32.lt_iff_toNat_lt.mp lo
  rw [UInt32.toNat_zero] at pos
  have bound := UInt32.lt_iff_toNat_lt.mp hi
  have long : regs 13 ≠ 1 := mt UInt32.toNat_inj.mpr (by rw [UInt32.toNat_one]; omega)
  obtain ⟨readOK, writeOK⟩ := earlier 0 lo
  simp only [UInt32.add_zero] at readOK writeOK
  have first := pair_peel_first peel sum data srcEnd dstEnd readOK writeOK
    (by rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero]; omega)
  rw [ite_eq_right long] at first
  let next := put data (regs 10 + regs 12) (data (regs 10 + regs 11))
  obtain ⟨state, start, cursor, _⟩ := pair_setup setup sum bits readable writable next
  have entered := (run_loaded loaded ((run_append first 5).trans start)).1
  have fault := pair_denied (checkPair_loaded loaded body) cursor next srcEnd dstEnd
    (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_one]; exact pos) hi (fun idx _ => earlier idx) bad
  simp only [UInt32.toNat_one, UInt32.add_assoc] at fault
  have expand : forward data (regs 10) (regs 11) (regs 12) 0 stop.toNat =
      forward next (regs 10) (regs 11) (regs 12) 1 (stop.toNat - 1) := by
    conv => lhs; arg 6; rw [← Nat.sub_add_cancel pos]
    rw [forward, UInt32.add_zero, UInt32.add_zero, UInt32.zero_add]
  dsimp only
  rw [expand, run_append entered, pairFuel, ite_eq_right long, ← Nat.add_assoc 25, run_append entered]
  exact ⟨fault.1, failed_more fault.2 2⟩

theorem loaded_pair_first (checked : checkPairImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base) (data : Bytes)
    (srcEnd : (regs 11).toNat + (regs 13).toNat ≤ 2^bits.val)
    (dstEnd : (regs 12).toNat + (regs 13).toNat ≤ 2^bits.val)
    (more : 0 < regs 13) (bad : PairDenied base (regs 11) (regs 12) 0 readable writable) :
    let canRead := readable (base + regs 11)
    (∃ out, run fetch readable writable (if canRead then 21 else 17)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if canRead then pc + 216 else pc + 202, out⟩, data⟩ ∧
      RV32Permissions.step fetch readable writable
        ⟨⟨if canRead then pc + 216 else pc + 202, out⟩, data⟩ = none) ∧
    run fetch readable writable (pairFuel (regs 13)) ⟨⟨pc, regs⟩, data⟩ = none := by
  subst base
  simp only [checkPairImage, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, _, sum, _⟩, peel⟩, _⟩, _⟩ := checked
  have staged := (run_loaded loaded (pair_stage_bounds (readable := readable) (writable := writable)
    peel sum data ⟨srcEnd, dstEnd, fun _ _ _ => ⟨rfl, rfl⟩⟩ more)).1
  simp only [checkPairPeel, Bool.and_eq_true, decide_eq_true_eq, RV32ReadLoaded.check,
    RV32WriteLoaded.check] at peel
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, source, high, low, target, _⟩, scalar, store, stack, load⟩,
    noScalar, writeOp⟩ := peel
  obtain ⟨regR, storeR, stackR, loadR⟩ := RV32CopyRange.decoders_loaded loaded (.inl ⟨_, load⟩)
  obtain ⟨regW, storeW, _⟩ := RV32CopyRange.decoders_loaded loaded (.inr ⟨_, writeOp⟩)
  dsimp only
  suffices fault : ∃ out, run fetch readable writable (if readable (regs 10 + regs 11) then 21 else 17)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if readable (regs 10 + regs 11) then pc + 216 else pc + 202, out⟩, data⟩ ∧
      RV32Permissions.step fetch readable writable
        ⟨⟨if readable (regs 10 + regs 11) then pc + 216 else pc + 202, out⟩, data⟩ = none by
    refine ⟨fault, ?_⟩
    obtain ⟨out, ran, failed⟩ := fault
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (show
      (if readable (regs 10 + regs 11) then 21 else 17) + 1 ≤ pairFuel (regs 13) by
        unfold pairFuel; split <;> omega)
    rw [eq, Nat.add_assoc, run_append ran, Nat.add_comm 1, run, failed, Option.bind_none]
  cases readOK : readable (regs 10 + regs 11) <;>
    simp [PairDenied, readOK] at bad <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | rw [run_append staged 1] | rw [run_append staged 5]
  all_goals
    simp [run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read, State.write,
      fetch_loaded loaded source, fetch_loaded loaded high, fetch_loaded loaded low,
      fetch_loaded loaded target, regR.trans scalar, storeR.trans store, stackR.trans stack,
      loadR.trans load, regW.trans noScalar, storeW.trans writeOp, UInt32.add_assoc, sum,
      pairStage, RV32RangeGuard.after, readOK, guard, readByte, Load.address, Store.address] <;> simp_all

theorem loaded_pair_failure (checked : checkPairImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base) (data : Bytes)
    (srcEnd : (regs 11).toNat + (regs 13).toNat ≤ 2^bits.val)
    (dstEnd : (regs 12).toNat + (regs 13).toNat ≤ 2^bits.val) (more : 0 < regs 13) :
    run fetch readable writable (pairFuel (regs 13)) ⟨⟨pc, regs⟩, data⟩ = none ↔
      ∃ pos : UInt32, pos < regs 13 ∧ PairDenied base (regs 11) (regs 12) pos readable writable := by
  have zero : ∀ pos : UInt32, 0 ≤ pos := fun pos => by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_zero]; exact Nat.zero_le _
  rcases pair_scan base (regs 11) (regs 12) 0 (regs 13) readable writable with
    all | ⟨idx, _, hi, bad, earlier⟩
  · have range : Range base (regs 11) (regs 12) 0 (regs 13) bits readable writable :=
      ⟨srcEnd, dstEnd, by simpa [PairDenied] using all⟩
    obtain ⟨out, ran, _⟩ := pair_entry checked ptr data range more
    rw [(run_loaded loaded ran).1]
    exact ⟨fun impossible => False.elim (Option.some_ne_none _ impossible), fun ⟨pos, bound, denied⟩ =>
      False.elim (all pos (zero pos) bound denied)⟩
  refine ⟨fun _ => ⟨idx, hi, bad⟩, fun _ => ?_⟩
  by_cases first : idx = 0
  · subst idx
    exact (loaded_pair_first checked loaded ptr data srcEnd dstEnd more bad).2
  have later : 0 < idx := UInt32.lt_iff_toNat_lt.mpr
    (Nat.lt_of_le_of_ne (UInt32.le_iff_toNat_le.mp (zero idx)) (mt UInt32.toNat_inj.mp (Ne.symm first)))
  exact (loaded_pair_later checked loaded ptr data srcEnd dstEnd later hi
    (fun pos bound => by simpa [PairDenied] using earlier pos (zero pos) bound) bad).2

theorem loaded_pair_failure_frame (checked : checkPairImage pc bytes base upper lower bits = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base) (data : Bytes)
    (srcEnd : (regs 11).toNat + (regs 13).toNat ≤ 2^bits.val)
    (dstEnd : (regs 12).toNat + (regs 13).toNat ≤ 2^bits.val) (more : 0 < regs 13)
    (failed : run fetch readable writable (pairFuel (regs 13)) ⟨⟨pc, regs⟩, data⟩ = none) :
    ∃ steps final, steps < pairFuel (regs 13) ∧
      run fetch readable writable steps ⟨⟨pc, regs⟩, data⟩ = some final ∧
      RV32Permissions.step fetch readable writable final = none ∧
      ∀ off : UInt32, (off.toNat < (regs 12).toNat ∨ (regs 12).toNat + (regs 13).toNat ≤ off.toNat) →
        final.data (base + off) = data (base + off) := by
  have zero : ∀ pos : UInt32, 0 ≤ pos := fun pos => by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_zero]; exact Nat.zero_le _
  rcases pair_scan base (regs 11) (regs 12) 0 (regs 13) readable writable with
    all | ⟨idx, _, hi, bad, earlier⟩
  · obtain ⟨pos, bound, denied⟩ := (loaded_pair_failure checked loaded ptr data srcEnd dstEnd more).mp failed
    exact False.elim (all pos (zero pos) bound denied)
  by_cases first : idx = 0
  · subst idx
    obtain ⟨⟨out, ran, stopped⟩, _⟩ := loaded_pair_first checked loaded ptr data srcEnd dstEnd more bad
    exact ⟨_, _, by unfold pairFuel; split <;> omega, ran, stopped, fun _ _ => rfl⟩
  have later : 0 < idx := UInt32.lt_iff_toNat_lt.mpr
    (Nat.lt_of_le_of_ne (UInt32.le_iff_toNat_le.mp (zero idx)) (mt UInt32.toNat_inj.mp (Ne.symm first)))
  obtain ⟨⟨out, ran, stopped⟩, _⟩ := loaded_pair_later checked loaded ptr data srcEnd dstEnd later hi
    (fun pos bound => by simpa [PairDenied] using earlier pos (zero pos) bound) bad
  have upperBound := UInt32.lt_iff_toNat_lt.mp hi
  have lowerBound := UInt32.lt_iff_toNat_lt.mp later
  rw [UInt32.toNat_zero] at lowerBound
  have long : regs 13 ≠ 1 := mt UInt32.toNat_inj.mpr (by rw [UInt32.toNat_one]; omega)
  refine ⟨_, _, ?_, ran, stopped, ?_⟩
  · rw [pairFuel, ite_eq_right long]; split <;> omega
  intro off outside
  have fits := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt bits.isLt)
  apply forward_interval
  · rw [UInt32.toNat_zero]; omega
  · rw [UInt32.toNat_zero]; omega

end LeanNative.RV32ForwardBytes
