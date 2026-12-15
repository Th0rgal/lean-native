import Refinement
import DataMemory

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

noncomputable def executeBase (h : DataMem.BusHooks) : instruction → SailM ExecutionResult
  | .RTYPE (rs2, rs1, rd, op) => execute_RTYPE rs2 rs1 rd op
  | .SHIFTIOP (shamt, rs1, rd, op) => execute_SHIFTIOP shamt rs1 rd op
  | .ITYPE (imm, rs1, rd, op) => CtrlMem.execute_ITYPE imm rs1 rd op
  | .UTYPE (imm, rd, op) => CtrlMem.execute_UTYPE imm rd op
  | .BTYPE (imm, rs2, rs1, op) => CtrlMem.btypeProfile (jumpProfile (profile true)) imm rs2 rs1 op
  | .JAL (imm, rd) => CtrlMem.jalProfile (jumpProfile (profile true)) imm rd
  | .JALR (imm, rs1, rd) =>
      CtrlMem.jalrProfile (jumpProfile (profile true)) (updateProfile (profile true)) imm rs1 rd
  | .LOAD (imm, rs1, rd, isUnsigned, width) => DataMem.sailLoad h imm rs1 rd isUnsigned width
  | .STORE (imm, rs2, rs1, width) => DataMem.sailStore h imm rs2 rs1 width
  | _ => throw Sail.Error.Exit

inductive Step {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (dataCfg : DataMem.SysConfig)
    (fetchAct : SailM FetchResult) (codeMem : Physical) (hooks : DataMem.BusHooks)
    (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction) :
    RV32Sail.Machine × Bytes → RV32Sail.Machine × Bytes → Prop where
  | base {st fin word inst}
      (read : Scheduler.Runs (Bare.fetchReplies codeCfg codeMem st.1.cpu.pc) fetchAct (.F_Base word))
      (decode : CtrlMem.decodePrefix22 decodeProfile (tail word) word = pure inst)
      (exec : DataMem.DataExec dataCfg
        (CtrlMem.prepareStep 4 >>= fun _ => stepClock (executeBase hooks inst)) st RETIRE_SUCCESS fin) :
      Step codeCfg dataCfg fetchAct codeMem hooks tail cTail st fin
  | rvc {st fin half cInst baseInst}
      (read : Scheduler.Runs (Bare.rvcFetchReplies codeCfg codeMem st.1.cpu.pc) fetchAct (.F_RVC half))
      (decode : decodeCompressedPrefix (rvcDecodeProfile (Bare.profile codeCfg)) (cTail half) half = pure cInst)
      (expand : executeCompressed cInst = .ExecuteAs baseInst)
      (exec : DataMem.DataExec dataCfg
        (CtrlMem.prepareStep 2 >>= fun _ => stepClock (executeBase hooks baseInst)) st RETIRE_SUCCESS fin) :
      Step codeCfg dataCfg fetchAct codeMem hooks tail cTail st fin

inductive Retires {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (dataCfg : DataMem.SysConfig)
    (fetchAct : SailM FetchResult) (codeMem : Physical) (hooks : DataMem.BusHooks)
    (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction) :
    Nat → RV32Sail.Machine × Bytes → RV32Sail.Machine × Bytes → Prop where
  | done {st} : Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail 0 st st
  | cons {count st mid fin}
      (first : Step codeCfg dataCfg fetchAct codeMem hooks tail cTail st mid)
      (rest : Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail count mid fin) :
      Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail (count + 1) st fin

theorem Retires.append {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    {codeCfg : Bare.RegionConfig napot pmaBase pmaSize} {dataCfg : DataMem.SysConfig}
    {fetchAct : SailM FetchResult} {codeMem : Physical} {hooks : DataMem.BusHooks}
    {tail : BitVec 32 → SailM instruction} {cTail : BitVec 16 → SailM instruction}
    {n m : Nat} {s1 s2 s3 : RV32Sail.Machine × Bytes}
    (h1 : Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail n s1 s2)
    (h2 : Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail m s2 s3) :
    Retires codeCfg dataCfg fetchAct codeMem hooks tail cTail (n + m) s1 s3 := by
  induction h1 with
  | done => simpa only [Nat.zero_add] using h2
  | cons step _ ih => rw [Nat.succ_add]; exact .cons step (ih h2)

inductive RTypeOp : rop → Op → Prop where
  | add : RTypeOp .ADD .add
  | sub : RTypeOp .SUB .sub
  | sltu : RTypeOp .SLTU .sltu
  | xor : RTypeOp .XOR .xor
  | or : RTypeOp .OR .or
  | and : RTypeOp .AND .and
  | sll : RTypeOp .SLL .sll
  | srl : RTypeOp .SRL .srl

private theorem extract5_eq (y : UInt32) :
    (Sail.BitVec.extractLsb y.toBitVec (↑Functions.log2_xlen - (1 : Int)).toNat 0).toNat =
      ((y &&& 31).toBitVec % 32).toNat := by
  change (y.toNat >>> 0) % 32 = (y.toNat &&& 31) % 2 ^ 5
  rw [Nat.shiftRight_zero, Nat.and_mod_two_pow]
  have h31 : ∀ k : Fin 32, k.val &&& 31 = k.val := by decide +kernel
  exact (h31 ⟨y.toNat % 32, Nat.mod_lt _ (by decide)⟩).symm

private theorem sltu_bits (lhs rhs : BitVec 32) :
    zero_extend (m := 32) (bool_to_bit (zopz0zI_u lhs rhs)) =
      (Op.sltu.eval (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)).toBitVec := by
  have h : zopz0zI_u lhs rhs = decide (UInt32.ofBitVec lhs < UInt32.ofBitVec rhs) := by
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = decide (UInt32.ofBitVec lhs < UInt32.ofBitVec rhs)
    congr 1; exact propext (Int.ofNat_lt.trans UInt32.lt_iff_toNat_lt.symm)
  rw [h]
  change zero_extend (m := 32) (bool_to_bit (decide (UInt32.ofBitVec lhs < UInt32.ofBitVec rhs))) =
    (if UInt32.ofBitVec lhs < UInt32.ofBitVec rhs then (1 : UInt32) else 0).toBitVec
  cases h2 : decide (UInt32.ofBitVec lhs < UInt32.ofBitVec rhs)
  · simp [of_decide_eq_false h2]; rfl
  · simp [of_decide_eq_true h2]; rfl

theorem rtype_runs {kind : rop} {op : Op} (ok : RTypeOp kind op)
    (state : State) (dst left right : Reg) :
    Runs (execute_RTYPE (index right) (index left) (index dst) kind) state RETIRE_SUCCESS
      (state.write dst (op.eval (state.read left) (state.read right))) := by
  cases ok with
  | add => exact binary .add state dst left right
  | sub => exact binary .sub state dst left right
  | xor => exact binary .xor state dst left right
  | or => exact binary .or state dst left right
  | and => exact binary .and state dst left right
  | sltu =>
    unfold execute_RTYPE
    apply Runs.bind (read state left)
    apply Runs.bind (read state right)
    rw [sltu_bits]
    exact Runs.bind (Runs.done (value := (Op.sltu.eval (state.read left) (state.read right)).toBitVec))
      (Runs.bind (write state dst _) .done)
  | sll =>
    unfold execute_RTYPE
    apply Runs.bind (read state left)
    apply Runs.bind (read state right)
    have hshift : Sail.shift_bits_left (state.read left).toBitVec
        (Sail.BitVec.extractLsb (state.read right).toBitVec (↑Functions.log2_xlen - (1 : Int)).toNat 0) =
        (Op.sll.eval (state.read left) (state.read right)).toBitVec := by
      simp only [Op.eval, Sail.shift_bits_left, UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', extract5_eq]
    rw [hshift]
    exact Runs.bind (Runs.done (value := (Op.sll.eval (state.read left) (state.read right)).toBitVec))
      (Runs.bind (write state dst _) .done)
  | srl =>
    unfold execute_RTYPE
    apply Runs.bind (read state left)
    apply Runs.bind (read state right)
    have hshift : Sail.shift_bits_right (state.read left).toBitVec
        (Sail.BitVec.extractLsb (state.read right).toBitVec (↑Functions.log2_xlen - (1 : Int)).toNat 0) =
        (Op.srl.eval (state.read left) (state.read right)).toBitVec := by
      simp only [Op.eval, Sail.shift_bits_right, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', extract5_eq]
    rw [hshift]
    exact Runs.bind (Runs.done (value := (Op.srl.eval (state.read left) (state.read right)).toBitVec))
      (Runs.bind (write state dst _) .done)

inductive MapsBase : Inst → instruction → Prop where
  | alu {kind op dst s1 s2} (ok : RTypeOp kind op) :
      MapsBase (.alu op dst s1 s2) (.RTYPE (index s2, index s1, index dst, kind))
  | imm {kind ctor dst src imm} (ok : ImmOp kind ctor) :
      MapsBase (ctor dst src (immWord imm)) (.ITYPE (imm, index src, index dst, kind))
  | slli {dst src shamt} :
      MapsBase (.slli dst src shamt) (.SHIFTIOP (BitVec.ofNat 6 shamt.val, index src, index dst, .SLLI))
  | srli {dst src shamt} :
      MapsBase (.srli dst src shamt) (.SHIFTIOP (BitVec.ofNat 6 shamt.val, index src, index dst, .SRLI))
  | upper {kind ctor dst imm} (ok : UpperOp kind ctor) :
      MapsBase (ctor dst (upperWord imm)) (.UTYPE (imm, index dst, kind))
  | btype {kind s1 s2 imm} (even : imm.toNat % 2 = 0) :
      MapsBase (btypeInst false kind s1 s2 (btypeOffset imm)) (.BTYPE (imm, index s2, index s1, kind))
  | jal {dst imm} (even : imm.toNat % 2 = 0) :
      MapsBase (.jal dst (jalOffset imm)) (.JAL (imm, index dst))
  | jalr {dst src imm} :
      MapsBase (.jalr dst src (immWord imm)) (.JALR (imm, index src, index dst))

private theorem signExtendEvenMod {n : Nat} (pos : 0 < n) (x : BitVec n) (even : x.toNat % 2 = 0) :
    (BitVec.signExtend 32 x).toNat % 2 = 0 := by
  unfold BitVec.signExtend; rw [BitVec.toNat_ofInt]
  have hdvd : (2 : Int) ∣ x.toInt := by
    unfold BitVec.toInt; split
    · exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero even)
    · exact Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero even))
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 pos))
  have h2 : (2 : Int) ∣ (2 ^ 32 : Nat) := Int.ofNat_dvd.mpr (by decide)
  have hrem : (2 : Int) ∣ x.toInt % (2 ^ 32 : Nat) := by
    have hmul : (2 : Int) ∣ (2 ^ 32 : Nat) * (x.toInt / (2 ^ 32 : Nat)) := Int.dvd_trans h2 (Int.dvd_mul_right _ _)
    have hsub := Int.dvd_sub hdvd hmul
    have sub_eq : x.toInt - (2 ^ 32 : Nat) * (x.toInt / (2 ^ 32 : Nat)) = x.toInt % (2 ^ 32 : Nat) := by
      have := congrArg (fun t : Int => t - ((2 ^ 32 : Nat) : Int) * (x.toInt / ((2 ^ 32 : Nat) : Int)))
        (Int.emod_add_mul_ediv x.toInt (2 ^ 32 : Nat)).symm
      simpa only [Int.add_sub_cancel] using this
    rwa [sub_eq] at hsub
  have hnn : 0 ≤ x.toInt % (2 ^ 32 : Nat) := Int.emod_nonneg _ (by decide)
  have hnat : (2 : Int) ∣ ((x.toInt % (2 ^ 32 : Nat)).toNat : Int) := by rw [Int.toNat_of_nonneg hnn]; exact hrem
  exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hnat)

private theorem aligned_add_even {n : Nat} (pos : 0 < n) (pc : UInt32) (pcEven : aligned true pc)
    (imm : BitVec n) (immEven : imm.toNat % 2 = 0) :
    aligned true (pc + UInt32.ofBitVec (sign_extend (m := 32) imm)) := by
  have offEven : (UInt32.ofBitVec (sign_extend (m := 32) imm)).toNat % 2 = 0 := signExtendEvenMod pos imm immEven
  change pc.toNat % 2 = 0 at pcEven
  change (pc + UInt32.ofBitVec (sign_extend (m := 32) imm)).toNat % 2 = 0
  rw [UInt32.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32), Nat.add_mod, pcEven, offEven]

private theorem masked_aligned_true (w : UInt32) : aligned true (w &&& 0xfffffffe) := by
  rw [aligned, UInt32.toNat_and]
  change (w.toNat &&& 4294967294) % 2^1 = 0
  rw [Nat.and_mod_two_pow, show 4294967294 % 2^1 = 0 by rfl, Nat.and_zero]

private theorem ite_pc_true (b : Bool) (pc offset : UInt32) :
    (if b = true then pc + offset else pc + 4) = pc + (if (b == true) = true then offset else 4) := by cases b <;> rfl
private theorem ite_pc_false (b : Bool) (pc offset : UInt32) :
    (if (b == false) = true then pc + offset else pc + 4) = pc + (if (b == false) = true then offset else 4) := by cases b <;> rfl

theorem executeBase_maps {inst : Inst} {sailInst : instruction} (h : DataMem.BusHooks)
    (mapped : MapsBase inst sailInst) (cpu : State) (pcEven : aligned true cpu.pc) :
    ClockRuns (stepClock (executeBase h sailInst)) ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS
      ⟨execute cpu inst, (execute cpu inst).pc⟩ := by
  cases mapped with
  | alu ok => exact Effects.bind ((rtype_runs ok cpu _ _ _).liftClock (cpu.pc + 4)) (Effects.bind (commitPC _ _) .done)
  | imm ok =>
    cases ok with
    | addi => exact itype_execute_4 .addi cpu _ _ _
    | sltiu => exact itype_execute_4 .sltiu cpu _ _ _
    | andi => exact itype_execute_4 .andi cpu _ _ _
    | ori => exact itype_execute_4 .ori cpu _ _ _
    | xori => exact itype_execute_4 .xori cpu _ _ _
  | slli => exact Effects.bind ((shifts cpu _ _ _).1.liftClock (cpu.pc + 4)) (Effects.bind (commitPC _ _) .done)
  | srli => exact Effects.bind ((shifts cpu _ _ _).2.liftClock (cpu.pc + 4)) (Effects.bind (commitPC _ _) .done)
  | upper ok =>
    cases ok with
    | lui => exact utype_execute_4 .lui cpu _ _
    | auipc => exact utype_execute_4 .auipc cpu _ _
  | @btype kind s1 s2 imm even =>
    have hrun := btype_correct (compressed := true) kind cpu 4 s1 s2 imm
      (fun _ => aligned_add_even (by decide) cpu.pc pcEven imm even)
    have pcEq : (if btypeTaken kind (cpu.read s1) (cpu.read s2) then cpu.pc + btypeOffset imm else cpu.pc + 4) =
        (execute cpu (btypeInst false kind s1 s2 (btypeOffset imm))).pc := by
      cases kind <;> simp only [btypeTaken, btypeInst, execute, Bool.false_eq_true, ↓reduceIte] <;>
        first | exact ite_pc_true _ _ _ | exact ite_pc_false _ _ _
    have eq : { cpu with pc := if btypeTaken kind (cpu.read s1) (cpu.read s2)
        then cpu.pc + btypeOffset imm else cpu.pc + 4 } =
        execute cpu (btypeInst false kind s1 s2 (btypeOffset imm)) := by rw [pcEq]; cases kind <;> rfl
    simpa only [← eq, executeBase] using hrun
  | @jal dst imm even => exact jal_execute_4 (compressed := true) cpu dst imm (aligned_add_even (by decide) cpu.pc pcEven imm even)
  | jalr => exact jalr_execute_4 (compressed := true) cpu _ _ _ (masked_aligned_true _)

inductive MapsMemBase (code : Fetch) (pc : UInt32) : instruction → Prop where
  | lbu {src dst imm}
      (noReg : fetchInst code pc = none) (noSt : storeAt code pc = none) (noStk : stackAt code pc = none)
      (dec : loadAt code pc = some ⟨src, dst, immWord imm⟩) :
      MapsMemBase code pc (.LOAD (imm, index src, index dst, true, 1))
  | sb {rs1 rs2 imm}
      (noReg : fetchInst code pc = none) (dec : storeAt code pc = some ⟨rs1, rs2, immWord imm⟩) :
      MapsMemBase code pc (.STORE (imm, index rs2, index rs1, 1))
  | lw {rs1 rd imm}
      (noReg : fetchInst code pc = none) (noSt : storeAt code pc = none) (noStk : stackAt code pc = none)
      (noLd : loadAt code pc = none) (dec : wordAt code pc = some ⟨false, rs1, rd, immWord imm⟩) :
      MapsMemBase code pc (.LOAD (imm, index rs1, index rd, false, 4))
  | sw {rs1 rs2 imm}
      (noReg : fetchInst code pc = none) (noSt : storeAt code pc = none) (noStk : stackAt code pc = none)
      (noLd : loadAt code pc = none) (dec : wordAt code pc = some ⟨true, rs1, rs2, immWord imm⟩) :
      MapsMemBase code pc (.STORE (imm, index rs2, index rs1, 4))

inductive MapsStackRvc (code : Fetch) (pc : UInt32) : instruction → Prop where
  | lwsp {rd} {uimm : BitVec 6}
      (noReg : fetchInst code pc = none) (noSt : storeAt code pc = none)
      (dec : stackAt code pc = some ⟨false, rd, immWord (zero_extend (m := 12) (uimm +++ 0b00#2))⟩) :
      MapsStackRvc code pc (.C_LWSP (uimm, index rd))
  | swsp {rs2} {uimm : BitVec 6}
      (noReg : fetchInst code pc = none) (noSt : storeAt code pc = none)
      (dec : stackAt code pc = some ⟨true, rs2, immWord (zero_extend (m := 12) (uimm +++ 0b00#2))⟩) :
      MapsStackRvc code pc (.C_SWSP (uimm, index rs2))

def CoveredBase32 (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  aligned true pc ∧ StrictPmp.lower napot ≤ pc.toNat ∧ pc.toNat + 4 ≤ StrictPmp.upper napot ∧
  ∃ low second third high : UInt8, Loaded code pc [low, second, third, high] ∧
    Scheduler.base (second.toBitVec ++ low.toBitVec) true = true ∧
    ∃ sailInst,
      ((∃ inst, fetchInst code pc = some inst ∧ MapsBase inst sailInst) ∨ MapsMemBase code pc sailInst) ∧
      ∀ tail, CtrlMem.decodePrefix22 decodeProfile tail
        (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) = pure sailInst

def CoveredRvc16 (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  aligned true pc ∧ StrictPmp.lower napot ≤ pc.toNat ∧ pc.toNat + 2 ≤ StrictPmp.upper napot ∧
  ∃ low second : UInt8, Loaded code pc [low, second] ∧
    (pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧
      ∃ third high : UInt8, code (pc + 2) = some third ∧ code (pc + 3) = some high) ∧
    Scheduler.base (second.toBitVec ++ low.toBitVec) true = false ∧
    ∃ cInst,
      ((∃ inst, fetchInst code pc = some inst ∧ Bare.MapsRvc inst cInst) ∨ MapsStackRvc code pc cInst) ∧
      ∀ tail, decodeCompressedPrefix (rvcDecodeProfile true) tail (second.toBitVec ++ low.toBitVec) = pure cInst

def CoveredAt (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  CoveredBase32 napot code pc ∨ CoveredRvc16 napot code pc

structure DataBounds (readable writable : Writable) (base size : BitVec 64) : Prop where
  readIn : ∀ a : UInt32, readable a = true → base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ base.toNat + size.toNat
  writeIn : ∀ a : UInt32, writable a = true → base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ base.toNat + size.toNat

end LeanNative.RV32Sail.SignerSail
