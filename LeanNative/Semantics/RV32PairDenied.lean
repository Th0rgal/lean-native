import LeanNative.Semantics.RV32ForwardPair

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf (Fetch Reg State execute Op Loaded)
open RV32Memory (Bytes Writable put readByte write Load Store)
open RV32Permissions (run run_append)
open RV32Scalar (image fetch_loaded)

variable {code : Fetch} {pc base src dst index len stop : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem checkPair_loaded {entry : UInt32} {bytes : List UInt8}
    (loaded : Loaded code entry bytes) (checked : checkPair (image entry bytes) pc bits = true) :
    checkPair code pc bits = true := by
  simp only [checkPair, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked ⊢
  obtain ⟨⟨⟨aligned, fits, shiftS, shiftD, guardS, guardD, addrS, addrD, incS, incD, back⟩,
    scalar, store, stack, load⟩, noScalar, writeOp⟩ := checked
  obtain ⟨regR, storeR, stackR, loadR⟩ := RV32CopyRange.decoders_loaded loaded (.inl ⟨_, load⟩)
  obtain ⟨regW, storeW, _⟩ := RV32CopyRange.decoders_loaded loaded (.inr ⟨_, writeOp⟩)
  exact ⟨⟨⟨aligned, fits, fetch_loaded loaded shiftS, fetch_loaded loaded shiftD,
    fetch_loaded loaded guardS, fetch_loaded loaded guardD, fetch_loaded loaded addrS,
    fetch_loaded loaded addrD, fetch_loaded loaded incS, fetch_loaded loaded incD,
    fetch_loaded loaded back⟩, regR.trans scalar, storeR.trans store, stackR.trans stack,
    loadR.trans load⟩, regW.trans noScalar, storeW.trans writeOp⟩

private theorem pair_local (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (bounds : Range base src dst index len bits (fun _ => true) (fun _ => true))
    (more : index < len) (readOK : readable (base + (src + index)) = true)
    (writeOK : writable (base + (dst + index)) = true) :
    run code readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      run code (fun _ => true) (fun _ => true) 11 ⟨⟨pc, regs⟩, data⟩ := by
  simp only [checkPair, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, shiftS, shiftD, guardS, guardD, addrS, addrD, incS, incD, back⟩,
    scalar, rest⟩, noScalar, store⟩ := checked
  obtain ⟨hs, hd⟩ := bounds.bounds more
  simp [run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read, State.write,
    shiftS, shiftD, guardS, guardD, addrS, addrD, incS, incD, back, scalar, rest, noScalar,
    store, cursor.arena, UInt32.add_assoc, cursor.source, cursor.target, shift_zero hs,
    shift_zero hd, readOK, writeOK, guard, readByte, write, Load.address, Store.address]

theorem pair_prefix (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (srcEnd : src.toNat + len.toNat ≤ 2^bits.val) (dstEnd : dst.toNat + len.toNat ≤ 2^bits.val)
    (prefixOK : Range base src dst index stop bits readable writable)
    (lo : index ≤ stop) (hi : stop < len) :
    ∃ out, run code readable writable (11 * (stop.toNat - index.toNat)) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc, out⟩, forward data base src dst index (stop.toNat - index.toNat)⟩ ∧
      PairCursor out base src dst stop len ∧ PairFrame regs out := by
  rw [UInt32.le_iff_toNat_le] at lo
  rw [UInt32.lt_iff_toNat_lt] at hi
  have limit := len.toNat_lt
  generalize remaining : stop.toNat - index.toNat = count
  induction count generalizing regs data index with
  | zero =>
    have same : index = stop := UInt32.toNat_inj.mp (by omega)
    subst index
    exact ⟨regs, rfl, cursor, fun _ _ _ _ _ => rfl⟩
  | succ count ih =>
    have more : index < stop := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have below : index < len := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have next : (index + 1).toNat = index.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨readOK, writeOK⟩ := prefixOK.access index (UInt32.le_refl _) more
    have bounds : Range base src dst index len bits (fun _ => true) (fun _ => true) :=
      ⟨srcEnd, dstEnd, fun _ _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨out, ran, advanced, kept⟩ := pair_step checked cursor data bounds below
    have ne : index + 1 ≠ len := mt UInt32.toNat_inj.mpr (by omega)
    rw [← pair_local checked cursor data bounds below readOK writeOK, ite_eq_right ne] at ran
    rw [Nat.mul_succ, Nat.add_comm, forward, run_append ran]
    obtain ⟨final, rest, done, frame⟩ := ih advanced
      (put data (base + (dst + index)) (data (base + (src + index))))
      (prefixOK.next more) (by omega) (by omega)
    exact ⟨final, rest, done, fun reg target value address source =>
      (frame reg target value address source).trans (kept reg target value address source)⟩

abbrev PairDenied (base src dst pos : UInt32) (readable writable : Writable) : Prop :=
  readable (base + (src + pos)) = false ∨ writable (base + (dst + pos)) = false

private theorem pair_fault (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (srcEnd : src.toNat + len.toNat ≤ 2^bits.val) (dstEnd : dst.toNat + len.toNat ≤ 2^bits.val)
    (more : index < len) (bad : PairDenied base src dst index readable writable) :
    let canRead := readable (base + (src + index))
    ∃ out, run code readable writable (if canRead then 7 else 5) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if canRead then pc + 28 else pc + 20, out⟩, data⟩ ∧
      RV32Permissions.step code readable writable
        ⟨⟨if canRead then pc + 28 else pc + 20, out⟩, data⟩ = none := by
  have bounds : Range base src dst index len bits (fun _ => true) (fun _ => true) :=
    ⟨srcEnd, dstEnd, fun _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨hs, hd⟩ := bounds.bounds more
  simp only [checkPair, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, shiftS, shiftD, guardS, guardD, addrS, addrD, _⟩,
    scalar, rest⟩, noScalar, store⟩ := checked
  cases readOK : readable (base + (src + index)) <;>
    simp [PairDenied, readOK] at bad <;>
    simp [run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read, State.write,
      shiftS, shiftD, guardS, guardD, addrS, addrD, scalar, rest, noScalar, store, cursor.arena,
      UInt32.add_assoc, cursor.source, cursor.target, shift_zero hs, shift_zero hd, readOK,
      guard, readByte, Load.address, Store.address] <;> simp_all

theorem pair_denied (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (srcEnd : src.toNat + len.toNat ≤ 2^bits.val) (dstEnd : dst.toNat + len.toNat ≤ 2^bits.val)
    (lo : index ≤ stop) (hi : stop < len)
    (earlier : ∀ pos : UInt32, index ≤ pos → pos < stop →
      readable (base + (src + pos)) = true ∧ writable (base + (dst + pos)) = true)
    (bad : PairDenied base src dst stop readable writable) :
    let count := stop.toNat - index.toNat
    let canRead := readable (base + (src + stop))
    let committed := forward data base src dst index count
    (∃ out, run code readable writable (11 * count + if canRead then 7 else 5) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if canRead then pc + 28 else pc + 20, out⟩, committed⟩ ∧
      RV32Permissions.step code readable writable
        ⟨⟨if canRead then pc + 28 else pc + 20, out⟩, committed⟩ = none) ∧
    run code readable writable (11 * (len.toNat - index.toNat)) ⟨⟨pc, regs⟩, data⟩ = none := by
  have below := UInt32.lt_iff_toNat_lt.mp hi
  have lower := UInt32.le_iff_toNat_le.mp lo
  obtain ⟨mid, ran, next, _⟩ := pair_prefix checked cursor data srcEnd dstEnd
    ⟨by omega, by omega, earlier⟩ lo hi
  obtain ⟨out, prior, failed⟩ := pair_fault checked next
    (forward data base src dst index (stop.toNat - index.toNat)) srcEnd dstEnd hi bad
  have before := (run_append ran _).trans prior
  refine ⟨⟨out, before, failed⟩, ?_⟩
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (show
    11 * (stop.toNat - index.toNat) + (if readable (base + (src + stop)) then 7 else 5) + 1 ≤
      11 * (len.toNat - index.toNat) by split <;> omega)
  rw [eq, Nat.add_assoc, run_append before, Nat.add_comm 1, run, failed, Option.bind_none]

private theorem pair_scan (base src dst index len : UInt32) (readable writable : Writable) :
    (∀ pos : UInt32, index ≤ pos → pos < len → ¬PairDenied base src dst pos readable writable) ∨
    ∃ stop : UInt32, index ≤ stop ∧ stop < len ∧ PairDenied base src dst stop readable writable ∧
      ∀ pos : UInt32, index ≤ pos → pos < stop → ¬PairDenied base src dst pos readable writable := by
  simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt]
  generalize remaining : len.toNat - index.toNat = count
  induction count generalizing index with
  | zero => exact .inl fun _ _ _ => by omega
  | succ count ih =>
    by_cases bad : PairDenied base src dst index readable writable
    · exact .inr ⟨index, Nat.le_refl _, by omega, bad, fun _ _ _ => by omega⟩
    have limit := len.toNat_lt
    have next : (index + 1).toNat = index.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have extend : ∀ bound : UInt32,
        (∀ pos : UInt32, (index + 1).toNat ≤ pos.toNat → pos.toNat < bound.toNat →
          ¬PairDenied base src dst pos readable writable) →
        ∀ pos : UInt32, index.toNat ≤ pos.toNat → pos.toNat < bound.toNat →
          ¬PairDenied base src dst pos readable writable := by
      intro bound tail pos lo hi
      rcases Nat.eq_or_lt_of_le lo with same | later
      · exact UInt32.toNat_inj.mp same ▸ bad
      exact tail pos (by omega) hi
    rcases ih (index + 1) (by omega) with all | ⟨stop, lo, hi, denied, earlier⟩
    · exact .inl (extend len all)
    exact .inr ⟨stop, by omega, hi, denied, extend stop earlier⟩

theorem pair_failure (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (srcEnd : src.toNat + len.toNat ≤ 2^bits.val) (dstEnd : dst.toNat + len.toNat ≤ 2^bits.val)
    (more : index < len) :
    run code readable writable (11 * (len.toNat - index.toNat)) ⟨⟨pc, regs⟩, data⟩ = none ↔
      ∃ pos : UInt32, index ≤ pos ∧ pos < len ∧ PairDenied base src dst pos readable writable := by
  rcases pair_scan base src dst index len readable writable with all | ⟨stop, lo, hi, bad, earlier⟩
  · have range : Range base src dst index len bits readable writable :=
      ⟨srcEnd, dstEnd, by simpa [PairDenied] using all⟩
    obtain ⟨out, ran, _⟩ := pair_run checked cursor data range more
    rw [ran]
    exact ⟨fun impossible => by contradiction, fun ⟨pos, low, high, denied⟩ =>
      False.elim (all pos low high denied)⟩
  exact ⟨fun _ => ⟨stop, lo, hi, bad⟩, fun _ =>
    (pair_denied checked cursor data srcEnd dstEnd lo hi (by simpa [PairDenied] using earlier) bad).2⟩

end LeanNative.RV32ForwardBytes
