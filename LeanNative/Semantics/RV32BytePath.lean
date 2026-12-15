import LeanNative.Semantics.RV32ByteStream

set_option autoImplicit false

namespace LeanNative.RV32BytePath

open RV32Leaf RV32Scalar RV32Memory RV32ByteStream

abbrev Point := UInt32 × Trace

def advance (code : Fetch) (readable writable : Writable) (pc : UInt32) (trace : Trace) : Option Point :=
  match fetchInst code pc with
  | some (.li dst imm) => some (pc + 2, trace.assign dst (.literal imm))
  | some (.jal dst offset) => some (pc + offset, trace.assign dst (.literal (pc + 4)))
  | some (.jump offset) => some (pc + offset, trace)
  | some (.alu op dst left right) => do
    let first ← trace.read left
    let second ← trace.read right
    return (pc + 4, trace.assign dst (combine op first second))
  | some (.compact op dst left right) => do
    let first ← trace.read left
    let second ← trace.read right
    return (pc + 2, trace.assign dst (combine op first second))
  | some (.aluImm op dst src imm) => do
    let value ← trace.read src
    return (pc + 4, trace.assign dst (combine op value (.literal imm)))
  | some (.slli dst src amount) => do
    let value ← trace.read src
    return (pc + 4, trace.assign dst (.shift true value amount))
  | some (.srli dst src amount) => do
    let value ← trace.read src
    return (pc + 4, trace.assign dst (.shift false value amount))
  | some (.cshift left dst amount) => do
    let value ← trace.read dst
    return (pc + 2, trace.assign dst (.shift left value amount))
  | some (.addi dst imm) => do
    let value ← trace.read dst
    return (pc + 2, trace.assign dst (combine .add value (.literal imm)))
  | some (.candi dst imm) => do
    let value ← trace.read dst
    return (pc + 2, trace.assign dst (combine .and value (.literal imm)))
  | some (.immediate dst src imm) => do
    let value ← trace.read src
    return (pc + 4, trace.assign dst (combine .add value (.literal imm)))
  | some (.branch onLess left right offset) => do
    let first ← trace.constant left
    let second ← trace.constant right
    return (pc + (if decide (first < second) == onLess then offset else 4), trace)
  | some (.equality compressed onEqual left right offset) => do
    let first ← trace.constant left
    let second ← trace.constant right
    return (pc + (if decide (first = second) == onEqual then offset else if compressed then 2 else 4), trace)
  | _ => (RV32ByteStream.advance code readable writable pc trace).map fun out => (pc + 4, out)

variable {code : Fetch} {readable writable : Writable} {pc finish : UInt32} {trace next : Trace}
  (initial : Reg → UInt32) (data : Bytes)

private theorem assign_state (dst : Reg) (value : Value) :
    (trace.assign dst value).state finish initial data =
      ⟨{ (trace.state pc initial data).cpu.write dst (eval data value) with pc := finish },
        (trace.state pc initial data).data⟩ := by
  simp only [Trace.state, Trace.assign, State.write, Machine.mk.injEq, State.mk.injEq, true_and, and_true]
  funext index; split <;> rfl

theorem advance_sound (ok : advance code readable writable pc trace = some (finish, next)) :
    RV32Permissions.step code readable writable (trace.state pc initial data) =
      some (next.state finish initial data) := by
  have here : (trace.state pc initial data).cpu.pc = pc := rfl
  unfold advance at ok
  split at ok
  iterate 2
    rename_i decoded
    cases ok
    rw [assign_state (pc := pc)]
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute, eval]
  · rename_i offset decoded
    cases ok
    simp [RV32Permissions.step, RV32Leaf.step, decoded, execute, Trace.state]
  iterate 2
    rename_i op dst left right decoded
    obtain ⟨first, lhs, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨second, rhs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [assign_state (pc := pc), eval_combine]
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute,
      read_sound initial data lhs, read_sound initial data rhs]
  iterate 4
    rename_i decoded
    obtain ⟨value, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [assign_state (pc := pc)]
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute,
      read_sound initial data hit, eval_combine, eval]
  iterate 3
    rename_i decoded
    obtain ⟨value, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [assign_state (pc := pc)]
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute,
      read_sound initial data hit, eval_combine, eval, Op.eval]
  iterate 2
    rename_i decoded
    obtain ⟨first, lhs, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨second, rhs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute,
      constant_sound initial data lhs, constant_sound initial data rhs]
    rfl
  · obtain ⟨out, step, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact RV32ByteStream.advance_sound initial data step

def scan (code : Fetch) (readable writable : Writable) : Nat → Point → Option Point
  | 0, point => some point
  | fuel + 1, point => do
    let out ← advance code readable writable point.1 point.2
    scan code readable writable fuel out

theorem scan_sound {fuel : Nat} (ok : scan code readable writable fuel (pc, trace) = some (finish, next)) :
    RV32Permissions.run code readable writable fuel (trace.state pc initial data) =
      some (next.state finish initial data) := by
  induction fuel generalizing pc trace with
  | zero => cases ok; rfl
  | succ fuel ih =>
    rw [scan] at ok
    obtain ⟨⟨mid, state⟩, step, tail⟩ := Option.bind_eq_some_iff.mp ok
    rw [RV32Permissions.run, advance_sound initial data step, Option.bind_some]; exact ih tail

theorem loaded_run {fuel : Nat} {base : UInt32} {bytes : List UInt8} (loaded : Loaded code base bytes)
    (ok : scan (image base bytes) readable writable fuel (pc, trace) = some (finish, next)) :
    RV32Permissions.run code readable writable fuel (trace.state pc initial data) =
      some (next.state finish initial data) :=
  (RV32Permissions.run_loaded loaded (scan_sound initial data ok)).1

end LeanNative.RV32BytePath
