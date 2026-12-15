import Registers
import SailWordOps

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf

inductive Binary : rop → Op → Prop where
  | add : Binary .ADD .add
  | sub : Binary .SUB .sub
  | xor : Binary .XOR .xor
  | and : Binary .AND .and
  | or : Binary .OR .or

theorem binary {kind : rop} {op : Op} (supported : Binary kind op)
    (state : State) (dst left right : Reg) :
    Runs (execute_RTYPE (index right) (index left) (index dst) kind) state RETIRE_SUCCESS
      (state.write dst (op.eval (state.read left) (state.read right))) := by
  have action : execute_RTYPE (index right) (index left) (index dst) kind = (do
      wX_bits (index dst) (← do
        let lhs ← rX_bits (index left)
        let rhs ← rX_bits (index right)
        pure (op.eval (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)).toBitVec)
      pure RETIRE_SUCCESS) := by cases supported <;> rfl
  rw [action]
  apply Runs.bind (read state left)
  apply Runs.bind (read state right)
  apply Runs.bind (Runs.done (value := (op.eval (state.read left) (state.read right)).toBitVec))
  apply Runs.bind (write state dst (op.eval (state.read left) (state.read right)))
  exact .done

theorem alu_registers {kind : rop} {op : Op} (supported : Binary kind op)
    (state : State) (dst left right : Reg) :
    ∃ final, Runs (execute_RTYPE (index right) (index left) (index dst) kind) state RETIRE_SUCCESS final ∧
      { final with pc := state.pc + 4 } = execute state (.alu op dst left right) :=
  ⟨_, binary supported state dst left right, rfl⟩

inductive Immediate : iop → Op → Prop where
  | add : Immediate .ADDI .add
  | xor : Immediate .XORI .xor
  | and : Immediate .ANDI .and
  | or : Immediate .ORI .or

theorem immediate {kind : iop} {op : Op} (supported : Immediate kind op)
    (state : State) (dst src : Reg) (bits : BitVec 12) :
    Runs (execute_ITYPE bits (index src) (index dst) kind) state RETIRE_SUCCESS
      (state.write dst (op.eval (state.read src) (UInt32.ofBitVec (sign_extend (m := 32) bits)))) := by
  let word := UInt32.ofBitVec (sign_extend (m := 32) bits)
  have action : execute_ITYPE bits (index src) (index dst) kind = (do
      wX_bits (index dst) (← do
        let value ← rX_bits (index src)
        pure (op.eval (UInt32.ofBitVec value) word).toBitVec)
      pure RETIRE_SUCCESS) := by cases supported <;> rfl
  rw [action]
  apply Runs.bind (read state src)
  apply Runs.bind (Runs.done (value := (op.eval (state.read src) word).toBitVec))
  apply Runs.bind (write state dst (op.eval (state.read src) word))
  exact .done

theorem complement (state : State) (dst src : Reg) :
    Runs (execute_ITYPE 0xfff (index src) (index dst) .XORI) state RETIRE_SUCCESS
      (state.write dst (state.read src ^^^ 0xffffffff)) :=
  immediate .xor state dst src 0xfff

private theorem shift_amount : ∀ amount : Fin 32,
    (Sail.BitVec.extractLsb (BitVec.ofNat 6 amount.val) (↑Functions.log2_xlen - (1 : Int)).toNat 0).toNat =
      ((UInt32.ofNat amount.val).toBitVec % 32).toNat := by decide +kernel

private theorem shift_values (value : BitVec 32) (amount : Fin 32) :
    let bits := Sail.BitVec.extractLsb (BitVec.ofNat 6 amount.val) (↑Functions.log2_xlen - (1 : Int)).toNat 0
    Sail.shift_bits_left value bits = (UInt32.ofBitVec value <<< UInt32.ofNat amount.val).toBitVec ∧
    Sail.shift_bits_right value bits = (UInt32.ofBitVec value >>> UInt32.ofNat amount.val).toBitVec := by
  dsimp only
  simp only [Sail.shift_bits_left, Sail.shift_bits_right, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', shift_amount, and_self]

theorem shifts (state : State) (dst src amount : Reg) :
    Runs (execute_SHIFTIOP (BitVec.ofNat 6 amount.val) (index src) (index dst) .SLLI)
      state RETIRE_SUCCESS (state.write dst (state.read src <<< UInt32.ofNat amount.val)) ∧
    Runs (execute_SHIFTIOP (BitVec.ofNat 6 amount.val) (index src) (index dst) .SRLI)
      state RETIRE_SUCCESS (state.write dst (state.read src >>> UInt32.ofNat amount.val)) := by
  constructor
  · unfold execute_SHIFTIOP
    apply Runs.bind (read state src)
    rw [(shift_values (state.read src).toBitVec amount).1]
    apply Runs.bind (Runs.done (value := (state.read src <<< UInt32.ofNat amount.val).toBitVec))
    apply Runs.bind (write state dst (state.read src <<< UInt32.ofNat amount.val))
    exact .done
  · unfold execute_SHIFTIOP
    apply Runs.bind (read state src)
    rw [(shift_values (state.read src).toBitVec amount).2]
    apply Runs.bind (Runs.done (value := (state.read src >>> UInt32.ofNat amount.val).toBitVec))
    apply Runs.bind (write state dst (state.read src >>> UInt32.ofNat amount.val))
    exact .done

theorem xor_chain (state : State) (dst left right extra : Reg) :
    let middle := state.write dst (state.read left ^^^ state.read right)
    Runs (do
      let _ ← execute_RTYPE (index right) (index left) (index dst) .XOR
      execute_RTYPE (index extra) (index dst) (index dst) .XOR) state RETIRE_SUCCESS
      (middle.write dst (middle.read dst ^^^ middle.read extra)) := by
  apply Runs.bind (binary .xor state dst left right)
  exact binary .xor _ dst dst extra

theorem or_not_xor :
    let start : State := ⟨0, fun _ => 1⟩
    ¬ Runs (execute_RTYPE (index 11) (index 10) (index 10) .OR) start RETIRE_SUCCESS
      (start.write 10 (start.read 10 ^^^ start.read 11)) := by
  dsimp only
  intro wrong
  have same := (Runs.deterministic (binary .or _ 10 10 11) wrong).2
  have observed := congrArg (fun state => state.read 10) same
  exact absurd observed (by decide +kernel)

end LeanNative.RV32Sail
