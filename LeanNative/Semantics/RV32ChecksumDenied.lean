import LeanNative.Semantics.RV32Checksum

set_option autoImplicit false

namespace LeanNative.RV32Checksum

open RV32Leaf RV32Memory RV32Scalar
open RV32CopyRange (addr)

private def mark (index offset : Nat) : UInt32 := if offset = index then 1 else 0

private theorem mark_range (index count : Nat) :
    evalOffsets (mark index) (List.range count) = if index < count then 1 else 0 := by
  induction count with
  | zero => simp [evalOffsets]
  | succ count ih =>
    rw [List.range_succ, eval_append, ih]
    have single : evalOffsets (mark index) [count] = mark index count := by simp [evalOffsets]
    rw [single, mark]
    split <;> split <;> split <;> first | rfl | omega

private structure Trace (src : UInt32) (readable : Writable) (current : State) (symbols : Symbols) : Prop where
  pointer : symbols 10 = none → current.read 10 = src
  absent : ∀ reg offsets, symbols reg = some offsets → ∀ index,
    readable (addr src index) = false → evalOffsets (mark index) offsets = 0

variable {src base : UInt32} {readable writable : Writable} {current : State} {symbols : Symbols}
  {fetch : Fetch} {bytes : List UInt8} {data : Bytes}

private theorem Trace.write (trace : Trace src readable current symbols) {dst : Reg}
    {offsets : List Nat} (value : UInt32)
    (safe : ∀ index, readable (addr src index) = false → evalOffsets (mark index) offsets = 0) :
    Trace src readable {current.write dst value with pc := current.pc + 4} (put symbols dst offsets) := by
  constructor
  · intro pointer
    by_cases hit : (10 : Reg) = dst
    · simp [put, hit] at pointer
    · simpa [State.read, State.write, hit] using trace.pointer (by simpa [put, hit] using pointer)
  · intro reg indices found
    by_cases hit : reg = dst
    · simp [put, hit] at found
      subst indices
      exact safe
    · exact trace.absent reg indices (by simpa [put, hit] using found)

private theorem scan_failure (loaded : Loaded fetch base bytes) (trace : Trace src readable current symbols)
    {count fuel : Nat} (valid : scan (image base bytes) count fuel current.pc symbols = true) :
    RV32Permissions.run fetch readable writable (fuel + 1) ⟨current, data⟩ = none ↔
      ∃ index < count, readable (addr src index) = false := by
  induction fuel generalizing current symbols with
  | zero =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨decoded, complete⟩ := valid
    split at complete
    · rename_i offsets found
      constructor
      · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded decoded]
      · rintro ⟨index, inside, denied⟩
        have missing := trace.absent 10 offsets found index denied
        rw [covers_correct _ complete, mark_range, ite_eq_left inside] at missing
        contradiction
    · contradiction
  | succ fuel ih =>
    rw [scan] at valid
    split at valid
    · rename_i dst left right decoded
      split at valid
      · rename_i first second lhs rhs
        obtain ⟨_, tail⟩ := Bool.and_eq_true_iff.mp valid
        have next : Trace src readable (execute current (.alu .xor dst left right))
            (put symbols dst (first ++ second)) := by
          apply trace.write
          intro index denied
          rw [eval_append, trace.absent left first lhs index denied,
            trace.absent right second rhs index denied, UInt32.xor_zero]
        have stepped : RV32Permissions.step fetch readable writable ⟨current, data⟩ =
            some ⟨execute current (.alu .xor dst left right), data⟩ := by
          simp [RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded decoded]
        rw [RV32Permissions.run, stepped, Option.bind_some]
        exact ih next tail
      · contradiction
    · split at valid
      · contradiction
      · rename_i op _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        obtain ⟨⟨⟨decoded, _⟩, pointer, inside⟩, tail⟩ := valid
        let load : Load := ⟨10, op.dst, op.displacement⟩
        change RV32ReadLoaded.check _ _ load = true at decoded
        have address : load.address current = addr src op.displacement.toNat := by
          simp [load, Load.address, addr, trace.pointer pointer]
        cases access : readable (addr src op.displacement.toNat) with
        | false =>
          obtain ⟨reg, store, stack, found⟩ := of_decide_eq_true decoded
          obtain ⟨sameReg, sameStore, sameStack, sameLoad⟩ :=
            RV32CopyRange.decoders_loaded loaded (.inl ⟨load, found⟩)
          have failed : RV32Permissions.step fetch readable writable ⟨current, data⟩ = none := by
            simp [RV32Permissions.step, RV32Leaf.step, sameReg, sameStore, sameStack, sameLoad,
              reg, store, stack, found, guard, address, access]
          exact ⟨fun _ => ⟨_, inside, access⟩, fun _ => by rw [RV32Permissions.run, failed]; rfl⟩
        | true =>
          have next : Trace src readable (readByte ⟨current, data⟩ load).cpu
              (put symbols op.dst [op.displacement.toNat]) := by
            apply trace.write
            intro index denied
            have miss : op.displacement.toNat ≠ index := by
              intro eq
              rw [eq, denied] at access
              contradiction
            simp [evalOffsets, mark, miss]
          rw [RV32Permissions.run, RV32ReadLoaded.step_loaded loaded decoded
            (by change readable (load.address current) = true; rw [address, access]), Option.bind_some]
          exact ih next tail

theorem checksum_failure {last : Nat} {start : Machine} (loaded : Loaded fetch base bytes)
    (entry : start.cpu.pc = base) (valid : checkImage base bytes last = true) :
    RV32Permissions.run fetch readable writable ((last + 1) * 2) start = none ↔
      ∃ index ≤ last, readable (addr (start.cpu.read 10) index) = false := by
  subst base
  have trace : Trace (start.cpu.read 10) readable start.cpu (fun _ => none) :=
    ⟨fun _ => rfl, fun _ _ impossible => by contradiction⟩
  rw [show (last + 1) * 2 = last * 2 + 1 + 1 by omega]
  simpa only [Nat.lt_succ_iff] using scan_failure (data := start.data) (writable := writable)
    loaded trace (Bool.and_eq_true_iff.mp valid).2

end LeanNative.RV32Checksum
