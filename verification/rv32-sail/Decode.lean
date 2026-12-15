import Return
import SailRvc

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

noncomputable def decodeProfile : extension → SailM Bool
  | .Ext_Zicbop | .Ext_Zihintntl | .Ext_Zihintpause => pure true
  | .Ext_Zicfilp => pure false
  | _ => throw Sail.Error.Exit

noncomputable def rvcDecodeProfile (compressed : Bool) : extension → SailM Bool
  | .Ext_Zca => pure compressed
  | ext => decodeProfile ext

noncomputable def decodeWords (tail : BitVec 32 → SailM instruction) : List UInt8 → SailM (List instruction)
  | [] => pure []
  | low :: second :: third :: high :: rest => do
    let word := high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec
    let inst ← decodePrefix decodeProfile (tail word) word
    let others ← decodeWords tail rest
    pure (inst :: others)
  | _ => throw Sail.Error.Exit

def expected (assign : Assignment) : instruction :=
  let dst := index assign.dst
  match assign.action with
  | .binary false op left right =>
    let make := fun kind => instruction.RTYPE (index right, index left, dst, kind)
    match op with
    | .add => make .ADD | .sub => make .SUB | .xor => make .XOR | .or => make .OR | .and => make .AND
    | _ => .ILLEGAL 0
  | .shiftWord left src amount =>
    .SHIFTIOP (BitVec.ofNat 6 amount.val, index src, dst, if left then .SLLI else .SRLI)
  | .immediate .xor src imm =>
    if imm = 0xffffffff then .ITYPE (0xfff, index src, dst, .XORI) else .ILLEGAL 0
  | _ => .ILLEGAL 0

noncomputable def executeDecoded (compressed : Bool) : instruction → SailM ExecutionResult
  | .RTYPE (right, left, dst, op) => execute_RTYPE right left dst op
  | .SHIFTIOP (amount, src, dst, op) => execute_SHIFTIOP amount src dst op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .JAL (imm, dst) => jalProfile (jumpProfile (profile compressed)) imm dst
  | .BTYPE (imm, rs2, rs1, op) => btypeProfile (jumpProfile (profile compressed)) imm rs2 rs1 op
  | .JALR (imm, src, dst) =>
    jalrProfile (jumpProfile (profile compressed)) (updateProfile (profile compressed)) imm src dst
  | _ => throw Sail.Error.Exit

theorem execute_expected (compressed : Bool) (assign : Assignment) (ok : supported assign.action = true) :
    executeDecoded compressed (expected assign) = dispatch assign := by
  obtain ⟨dst, action⟩ := assign
  change supported action = true at ok
  cases action with
  | binary short op left right => cases short <;> cases op <;> first | contradiction | rfl
  | shiftWord left src amount => rfl
  | immediate op src imm =>
    cases op <;> simp [supported] at ok
    subst imm; rfl
  | _ => contradiction

noncomputable def runDecoded (compressed : Bool) : List instruction → SailM (List ExecutionResult)
  | [] => pure []
  | inst :: rest => do
    prepareWord
    let result ← executeDecoded compressed inst
    tick_pc ()
    let results ← runDecoded compressed rest
    pure (result :: results)

theorem run_expected (compressed : Bool) (block : List Assignment)
    (ok : block.all (fun assign => supported assign.action) = true) :
    runDecoded compressed (block.map expected) = clocked block := by
  induction block with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons, runDecoded, clocked, execute_expected compressed head first, ih others]

def Decoded (pc : UInt32) (bytes : List UInt8) : Prop :=
  match scan (image pc bytes) pc bytes.length with
  | none => False
  | some block => ∀ tail, decodeWords tail bytes =
      pure (block.map expected ++ [.JALR (0, index 1, index 0)])

noncomputable def executeList (compressed : Bool) (instructions : List instruction) :
    SailM (List ExecutionResult × ExecutionResult) := do
  let some last := instructions.getLast? | throw Sail.Error.Exit
  let results ← runDecoded compressed instructions.dropLast
  prepareWord
  let status ← executeDecoded compressed last
  tick_pc ()
  pure (results, status)

noncomputable def decodedSchedule (compressed : Bool) (tail : BitVec 32 → SailM instruction) (bytes : List UInt8) :
    SailM (List ExecutionResult × ExecutionResult) :=
  decodeWords tail bytes >>= executeList compressed

theorem schedule_eq {pc : UInt32} {bytes : List UInt8} {block : List Assignment}
    (found : scan (image pc bytes) pc bytes.length = some block)
    (ok : covers pc bytes = true) (decoded : Decoded pc bytes) (compressed : Bool)
    (tail : BitVec 32 → SailM instruction) :
    decodedSchedule compressed tail bytes = schedule compressed block := by
  simp only [Decoded, covers, found] at decoded ok
  unfold decodedSchedule
  rw [decoded tail]
  change executeList compressed (block.map expected ++ [.JALR (0, index 1, index 0)]) = _
  simp only [executeList, List.getLast?_concat, List.dropLast_concat, run_expected compressed block ok]
  rfl

def DecodedResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  Decoded pc bytes ∧ ∃ block, scan (image pc bytes) pc bytes.length = some block ∧
    ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) →
      ∃ out, let target := regs 1 &&& 0xfffffffe
             (∀ tail, ClockRuns (decodedSchedule compressed tail bytes) ⟨⟨pc, regs⟩, pending⟩
               (List.replicate block.length RETIRE_SUCCESS, RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
             out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
             ∀ fetch, Loaded fetch pc bytes → ∀ allowed data,
               RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
                 some ⟨⟨target, out⟩, data⟩

theorem linked_decoded {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (decoded : Decoded pc bytes) :
    DecodedResult compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, _, runs⟩ := linked_return proof ok ending
  refine ⟨decoded, block, found, ?_⟩
  intro regs pending valid
  obtain ⟨out, ran, result⟩ := runs regs pending valid
  refine ⟨out, ?_, result⟩
  intro tail
  rw [schedule_eq found ok decoded]
  exact ran

theorem DecodedResult.agree {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {left right : (Reg → UInt32) → UInt32} (first : DecodedResult compressed pc bytes left)
    (second : DecodedResult compressed pc bytes right) (regs : Reg → UInt32)
    (valid : aligned compressed (regs 1 &&& 0xfffffffe)) : left regs = right regs := by
  obtain ⟨_, _, _, runs⟩ := first
  obtain ⟨_, _, _, other⟩ := second
  obtain ⟨_, ran, lhs, _⟩ := runs regs 0 valid
  obtain ⟨_, again, rhs, _⟩ := other regs 0 valid
  let reject : BitVec 32 → SailM instruction := fun _ => throw Sail.Error.Exit
  have same := (Effects.deterministic (ran reject) (again reject)).2
  exact lhs.symm.trans ((congrArg (fun state => state.cpu.regs 10) same).trans rhs)

theorem high_shift_falls_through (tail : SailM instruction) :
    decodePrefix decodeProfile tail 0x02051513 = tail := by rfl

theorem truncated_rejected (tail : BitVec 32 → SailM instruction) :
    decodeWords tail [0x67, 0x80, 0] = throw Sail.Error.Exit := by rfl

end LeanNative.RV32Sail
