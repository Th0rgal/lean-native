import LeanNative.Semantics.RV32Xor

set_option autoImplicit false

namespace LeanNative.RV32Xor

open RV32Leaf RV32Memory RV32Transform
open RV32Scalar (image fetch_loaded)
open RV32CopyRange (addr)
open RV32Checksum (Symbols evalOffsets eval_append matches_correct)

private def permitted (start : Machine) (readable writable : Writable) (count : Nat) : Prop :=
  ∀ index < count, readable (addr (start.cpu.read 11) index) = true ∧
    readable (addr (start.cpu.read 10) index) = true ∧ writable (addr (start.cpu.read 10) index) = true

private def marker (start : Machine) (readable : Writable) (count offset : Nat) : UInt32 :=
  if offset < count then
    if readable (addr (start.cpu.read 10) offset) then 0 else 1
  else if readable (addr (start.cpu.read 11) (offset - count)) then 0 else 2

variable {start current : Machine} {readable writable : Writable} {count done : Nat}
  {symbols : Symbols} {fetch : Fetch} {base : UInt32} {bytes : List UInt8}

private theorem record_store {indices : List Nat} (prior : permitted start readable writable done)
    (inside : done < count) (access : writable (addr (start.cpu.read 10) done) = true)
    (known : evalOffsets (marker start readable count) indices = 0)
    (matched : RV32Checksum.matchesOffsets indices (plan count done) = true) :
    permitted start readable writable (done + 1) := by
  intro index bound
  by_cases last : index = done
  · subst index
    rw [matches_correct _ matched] at known
    simp [plan, evalOffsets, marker, inside, Nat.not_lt_of_le (Nat.le_add_right count done)] at known
    cases src : readable (addr (start.cpu.read 11) done) <;>
      cases dst : readable (addr (start.cpu.read 10) done) <;>
      simp [src, dst, access] at known ⊢ <;> contradiction
  · exact prior index (by omega)

private structure Trace (start current : Machine) (readable : Writable) (count : Nat)
    (symbols : Symbols) : Prop where
  pointer : ∀ reg, symbols reg = none → current.cpu.read reg = start.cpu.read reg
  known : ∀ reg offsets, symbols reg = some offsets → evalOffsets (marker start readable count) offsets = 0

private theorem Trace.assign (trace : Trace start current readable count symbols) {dst : Reg}
    {offsets : List Nat} (value : UInt32) (safe : evalOffsets (marker start readable count) offsets = 0) :
    Trace start ⟨{current.cpu.write dst value with pc := current.cpu.pc + 4}, current.data⟩
      readable count (RV32Checksum.put symbols dst offsets) := by
  constructor
  · intro reg pointer
    by_cases hit : reg = dst
    · simp [RV32Checksum.put, hit] at pointer
    · simpa [State.read, State.write, hit] using trace.pointer reg (by simpa [RV32Checksum.put, hit] using pointer)
  · intro reg indices found
    by_cases hit : reg = dst
    · simp [RV32Checksum.put, hit] at found
      subst indices
      exact safe
    · exact trace.known reg indices (by simpa [RV32Checksum.put, hit] using found)

private theorem scan_failure (loaded : Loaded fetch base bytes)
    (trace : Trace start current readable count symbols) (prior : permitted start readable writable done)
    {fuel : Nat} (valid : scan (image base bytes) count (plan count) fuel current.cpu.pc symbols done = true) :
    RV32Permissions.run fetch readable writable (fuel + 1) current = none ↔
      ¬ permitted start readable writable count := by
  induction fuel generalizing current symbols done with
  | zero =>
    obtain ⟨rfl, _, ret⟩ := of_decide_eq_true valid
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded ret, prior]
  | succ fuel ih =>
    rw [scan] at valid
    split at valid
    · rename_i dst left right decoded
      split at valid
      · rename_i first second lhs rhs
        obtain ⟨_, tail⟩ := Bool.and_eq_true_iff.mp valid
        have next : Trace start ⟨execute current.cpu (.alu .xor dst left right), current.data⟩
            readable count (RV32Checksum.put symbols dst (first ++ second)) := by
          apply trace.assign
          rw [eval_append, trace.known left first lhs, trace.known right second rhs, UInt32.xor_zero]
        have stepped : RV32Permissions.step fetch readable writable current =
            some ⟨execute current.cpu (.alu .xor dst left right), current.data⟩ := by
          simp [RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded decoded]
        rw [RV32Permissions.run, stepped, Option.bind_some]
        exact ih next prior tail
      · contradiction
    · split at valid
      · rename_i op _
        split at valid
        · rename_i indices found
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          obtain ⟨⟨⟨decoded, pointer, inside⟩, matched⟩, tail⟩ := valid
          let store : Store := ⟨10, op.src, UInt32.ofNat done⟩
          change RV32WriteLoaded.check _ _ store = true at decoded
          have address : store.address current.cpu = addr (start.cpu.read 10) done := by
            simp [store, Store.address, addr, trace.pointer _ pointer]
          cases access : writable (addr (start.cpu.read 10) done) with
          | false =>
            obtain ⟨reg, sb⟩ := of_decide_eq_true decoded
            obtain ⟨sameReg, sameStore, _⟩ := RV32CopyRange.decoders_loaded loaded (.inr ⟨store, sb⟩)
            have failed : RV32Permissions.step fetch readable writable current = none := by
              simp [RV32Permissions.step, RV32Leaf.step, sameReg, sameStore, reg, sb, address, access, guard]
            rw [RV32Permissions.run, failed]
            exact ⟨fun _ ok => Bool.false_ne_true (access.symm.trans (ok done inside).2.2), fun _ => rfl⟩
          | true =>
            have next : Trace start (write current store) readable count symbols := ⟨trace.pointer, trace.known⟩
            rw [RV32Permissions.run, RV32WriteLoaded.step_loaded loaded decoded (by rw [address, access]),
              Option.bind_some]
            exact ih next (record_store prior inside access (trace.known _ indices found) matched) tail
        · contradiction
      · split at valid
        · contradiction
        · rename_i op _
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          obtain ⟨⟨⟨decoded, _⟩, pointer, inside, safe⟩, tail⟩ := valid
          have address : op.address current.cpu = addr (start.cpu.read op.base) op.displacement.toNat := by
            simp [Load.address, addr, trace.pointer _ pointer]
          cases access : readable (op.address current.cpu) with
          | false =>
            obtain ⟨reg, store, stack, lbu⟩ := of_decide_eq_true decoded
            obtain ⟨sameReg, sameStore, sameStack, sameLoad⟩ := RV32CopyRange.decoders_loaded loaded (.inl ⟨op, lbu⟩)
            have failed : RV32Permissions.step fetch readable writable current = none := by
              simp [RV32Permissions.step, RV32Leaf.step, sameReg, sameStore, sameStack, sameLoad,
                reg, store, stack, lbu, access, guard]
            rw [RV32Permissions.run, failed]
            refine ⟨fun _ ok => ?_, fun _ => rfl⟩
            obtain ⟨source, target, _⟩ := ok _ inside
            rw [address] at access
            rcases safe with src | ⟨dst, _⟩
            · rw [src, source] at access; contradiction
            · rw [dst, target] at access; contradiction
          | true =>
            have next : Trace start (readByte current op) readable count
                (RV32Checksum.put symbols op.dst [slot count op]) := by
              apply trace.assign
              rw [address] at access
              rcases safe with src | ⟨dst, _⟩
              · rw [src] at access
                simp [evalOffsets, slot, src, marker, access, Nat.not_lt_of_le (Nat.le_add_right count op.displacement.toNat)]
              · rw [dst] at access
                simp [evalOffsets, slot, dst, marker, inside, access]
            rw [RV32Permissions.run, RV32ReadLoaded.step_loaded loaded decoded access, Option.bind_some]
            exact ih next prior tail

theorem xor_failure {last : Nat} (loaded : Loaded fetch base bytes) (entry : start.cpu.pc = base)
    (valid : checkImage base bytes last = true) :
    RV32Permissions.run fetch readable writable ((last + 1) * 4 + 1) start = none ↔
      ¬ Access start readable writable last := by
  subst base
  have trace : Trace start start readable (last + 1) (fun _ => none) :=
    ⟨fun _ _ => rfl, fun _ _ impossible => by contradiction⟩
  have prior : permitted start readable writable 0 := fun _ impossible => by omega
  simpa only [permitted, Nat.lt_succ_iff, Access] using
    scan_failure loaded trace prior (Bool.and_eq_true_iff.mp valid).2

end LeanNative.RV32Xor
