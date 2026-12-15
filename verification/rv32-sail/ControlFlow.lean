import Return
import SailCtrlMem

set_option autoImplicit false

namespace LeanNative.RV32Sail

open Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem RV32Leaf RV32Scalar RV32Block RV32Words

noncomputable def stepClock (action : SailM ExecutionResult) : SailM ExecutionResult := do
  let res ← action; tick_pc (); pure res

theorem prepare_stride (cpu : State) (pending stride : UInt32) :
    ClockRuns (CtrlMem.prepareStep (stride.toNat : Int)) ⟨cpu, pending⟩ () ⟨cpu, cpu.pc + stride⟩ := by
  refine .read Cell.pc ⟨.PC, rfl⟩ rfl (fun w => do
    writeReg Register.nextPC (Sail.BitVec.addInt w (stride.toNat : Int)); pure ()) ?_
  have eq : Sail.BitVec.addInt cpu.pc.toBitVec (stride.toNat : Int) = (cpu.pc + stride).toBitVec := by
    change cpu.pc.toBitVec + BitVec.ofNat 32 stride.toBitVec.toNat = cpu.pc.toBitVec + stride.toBitVec
    rw [BitVec.ofNat_toNat]; rfl
  change ClockRuns (do writeReg Register.nextPC (Sail.BitVec.addInt cpu.pc.toBitVec (stride.toNat : Int)); pure ())
    ⟨cpu, pending⟩ () ⟨cpu, cpu.pc + stride⟩
  rw [eq]; exact .write Cell.pending ⟨.nextPC, rfl⟩ rfl (cpu.pc + stride).toBitVec (fun _ => pure ()) .done

def immWord (imm : BitVec 12) : UInt32 := UInt32.ofBitVec (sign_extend (m := 32) imm)
def upperWord (imm : BitVec 20) : UInt32 := UInt32.ofBitVec (sign_extend (m := 32) (imm +++ 0x000#12))
def btypeOffset (imm : BitVec 13) : UInt32 := UInt32.ofBitVec (sign_extend (m := 32) imm)
def jalOffset (imm : BitVec 21) : UInt32 := UInt32.ofBitVec (sign_extend (m := 32) imm)

inductive ImmOp : iop → (Reg → Reg → UInt32 → Inst) → Prop where
  | addi : ImmOp .ADDI Inst.immediate
  | sltiu : ImmOp .SLTIU (.aluImm .sltu)
  | andi : ImmOp .ANDI (.aluImm .and)
  | ori : ImmOp .ORI (.aluImm .or)
  | xori : ImmOp .XORI (.aluImm .xor)

private theorem sltiu_bits (lhs rhs : BitVec 32) :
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

theorem itype_preserves_nextPC {kind : iop} {ctor : Reg → Reg → UInt32 → Inst}
    (supported : ImmOp kind ctor) (cpu : State) (pending : UInt32) (dst src : Reg) (imm : BitVec 12) :
    ClockRuns (CtrlMem.execute_ITYPE imm (index src) (index dst) kind) ⟨cpu, pending⟩ RETIRE_SUCCESS
      ⟨{ execute cpu (ctor dst src (immWord imm)) with pc := cpu.pc }, pending⟩ := by
  let word := immWord imm
  have runBody : ∀ body, body = { execute cpu (ctor dst src word) with pc := cpu.pc } →
      Runs (CtrlMem.execute_ITYPE imm (index src) (index dst) kind) cpu RETIRE_SUCCESS body := by
    intro body eq; subst body; cases supported
    · exact Runs.bind (read cpu src) (Runs.bind (Runs.done (value := (cpu.read src + word).toBitVec)) (Runs.bind (write cpu dst _) .done))
    · apply Runs.bind (read cpu src); rw [sltiu_bits]
      exact Runs.bind (Runs.done (value := (Op.sltu.eval (cpu.read src) word).toBitVec)) (Runs.bind (write cpu dst _) .done)
    · exact Runs.bind (read cpu src) (Runs.bind (Runs.done (value := (cpu.read src &&& word).toBitVec)) (Runs.bind (write cpu dst _) .done))
    · exact Runs.bind (read cpu src) (Runs.bind (Runs.done (value := (cpu.read src ||| word).toBitVec)) (Runs.bind (write cpu dst _) .done))
    · exact Runs.bind (read cpu src) (Runs.bind (Runs.done (value := (cpu.read src ^^^ word).toBitVec)) (Runs.bind (write cpu dst _) .done))
  exact (runBody _ rfl).liftClock pending

theorem itype_correct {kind : iop} {ctor : Reg → Reg → UInt32 → Inst}
    (supported : ImmOp kind ctor) (cpu : State) (stride : UInt32) (dst src : Reg) (imm : BitVec 12) :
    ClockRuns (stepClock (CtrlMem.execute_ITYPE imm (index src) (index dst) kind))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS
      ⟨{ execute cpu (ctor dst src (immWord imm)) with pc := cpu.pc + stride }, cpu.pc + stride⟩ :=
  Effects.bind (itype_preserves_nextPC supported cpu (cpu.pc + stride) dst src imm) (Effects.bind (commitPC _ _) .done)

theorem itype_execute_4 {kind : iop} {ctor : Reg → Reg → UInt32 → Inst}
    (supported : ImmOp kind ctor) (cpu : State) (dst src : Reg) (imm : BitVec 12) :
    ClockRuns (stepClock (CtrlMem.execute_ITYPE imm (index src) (index dst) kind))
      ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS ⟨execute cpu (ctor dst src (immWord imm)), cpu.pc + 4⟩ := by
  have h := itype_correct supported cpu 4 dst src imm
  rwa [show { execute cpu (ctor dst src (immWord imm)) with pc := cpu.pc + 4 } =
    execute cpu (ctor dst src (immWord imm)) by cases supported <;> rfl] at h

inductive UpperOp : uop → (Reg → UInt32 → Inst) → Prop where
  | lui : UpperOp .LUI (fun dst => Inst.immediate dst 0)
  | auipc : UpperOp .AUIPC Inst.auipc

theorem utype_preserves_nextPC {kind : uop} {ctor : Reg → UInt32 → Inst}
    (supported : UpperOp kind ctor) (cpu : State) (pending : UInt32) (dst : Reg) (imm : BitVec 20) :
    ClockRuns (CtrlMem.execute_UTYPE imm (index dst) kind) ⟨cpu, pending⟩ RETIRE_SUCCESS
      ⟨{ execute cpu (ctor dst (upperWord imm)) with pc := cpu.pc }, pending⟩ := by
  cases supported with
  | lui =>
    dsimp only; simp only [execute, State.read, ↓reduceIte, UInt32.zero_add]
    unfold CtrlMem.execute_UTYPE
    exact Effects.bind (Effects.done (value := (upperWord imm).toBitVec))
      (Effects.bind ((write cpu dst (upperWord imm)).liftClock pending) .done)
  | auipc =>
    unfold CtrlMem.execute_UTYPE; dsimp only
    apply Effects.read Cell.pc ⟨.PC, rfl⟩ rfl; dsimp only [bind, FreeM.bind, clockBank, Machine.read]
    exact Effects.bind (Effects.done (value := (cpu.pc + upperWord imm).toBitVec))
      (Effects.bind ((write cpu dst (cpu.pc + upperWord imm)).liftClock pending) .done)

theorem utype_correct {kind : uop} {ctor : Reg → UInt32 → Inst}
    (supported : UpperOp kind ctor) (cpu : State) (stride : UInt32) (dst : Reg) (imm : BitVec 20) :
    ClockRuns (stepClock (CtrlMem.execute_UTYPE imm (index dst) kind))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS
      ⟨{ execute cpu (ctor dst (upperWord imm)) with pc := cpu.pc + stride }, cpu.pc + stride⟩ :=
  Effects.bind (utype_preserves_nextPC supported cpu (cpu.pc + stride) dst imm) (Effects.bind (commitPC _ _) .done)

theorem utype_execute_4 {kind : uop} {ctor : Reg → UInt32 → Inst}
    (supported : UpperOp kind ctor) (cpu : State) (dst : Reg) (imm : BitVec 20) :
    ClockRuns (stepClock (CtrlMem.execute_UTYPE imm (index dst) kind))
      ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS ⟨execute cpu (ctor dst (upperWord imm)), cpu.pc + 4⟩ := by
  have h := utype_correct supported cpu 4 dst imm
  rwa [show { execute cpu (ctor dst (upperWord imm)) with pc := cpu.pc + 4 } =
    execute cpu (ctor dst (upperWord imm)) by cases supported <;> rfl] at h

def btypeTaken : bop → UInt32 → UInt32 → Bool
  | .BEQ, l, r => decide (l = r)
  | .BNE, l, r => decide (l = r) == false
  | .BLT, l, r => decide (l.toInt32 < r.toInt32)
  | .BGE, l, r => decide (l.toInt32 < r.toInt32) == false
  | .BLTU, l, r => decide (l < r)
  | .BGEU, l, r => decide (l < r) == false

def btypeInst (compressed : Bool) : bop → Reg → Reg → UInt32 → Inst
  | .BEQ, s1, s2, o => .equality compressed true s1 s2 o
  | .BNE, s1, s2, o => .equality compressed false s1 s2 o
  | .BLT, s1, s2, o => .signedBranch true s1 s2 o
  | .BGE, s1, s2, o => .signedBranch false s1 s2 o
  | .BLTU, s1, s2, o => .branch true s1 s2 o
  | .BGEU, s1, s2, o => .branch false s1 s2 o

private theorem beq_bits (lhs rhs : UInt32) : (lhs.toBitVec.toNat == rhs.toBitVec.toNat) = decide (lhs = rhs) := by
  change Nat.beq lhs.toBitVec.toNat rhs.toBitVec.toNat = decide (lhs = rhs)
  cases h : Nat.beq lhs.toBitVec.toNat rhs.toBitVec.toNat
  · rw [decide_eq_false (fun eq => by subst eq; rw [Nat.beq_refl] at h; cases h)]
  · rw [decide_eq_true (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)))]

private theorem slt_bits (lhs rhs : UInt32) :
    zopz0zI_s lhs.toBitVec rhs.toBitVec = decide (lhs.toInt32 < rhs.toInt32) := by
  change decide (lhs.toBitVec.toInt < rhs.toBitVec.toInt) = decide (lhs.toInt32 < rhs.toInt32)
  congr 1; exact propext BitVec.slt_iff_toInt_lt.symm

private theorem sge_bits (lhs rhs : UInt32) :
    zopz0zKzJ_s lhs.toBitVec rhs.toBitVec = (decide (lhs.toInt32 < rhs.toInt32) == false) := by
  rw [← slt_bits]
  change decide (rhs.toBitVec.toInt ≤ lhs.toBitVec.toInt) = !decide (lhs.toBitVec.toInt < rhs.toBitVec.toInt)
  cases h : decide (lhs.toBitVec.toInt < rhs.toBitVec.toInt)
  · simp [decide_eq_true (Int.not_lt.mp (of_decide_eq_false h))]
  · simp [decide_eq_false (Int.not_le_of_gt (of_decide_eq_true h))]

private theorem ult_bits (lhs rhs : UInt32) :
    zopz0zI_u lhs.toBitVec rhs.toBitVec = decide (lhs < rhs) := by
  change decide ((lhs.toBitVec.toNat : Int) < (rhs.toBitVec.toNat : Int)) = decide (lhs < rhs)
  congr 1; exact propext (Int.ofNat_lt.trans UInt32.lt_iff_toNat_lt.symm)

private theorem uge_bits (lhs rhs : UInt32) :
    zopz0zKzJ_u lhs.toBitVec rhs.toBitVec = (decide (lhs < rhs) == false) := by
  rw [← ult_bits]
  change decide ((rhs.toBitVec.toNat : Int) ≤ (lhs.toBitVec.toNat : Int)) =
    !decide ((lhs.toBitVec.toNat : Int) < (rhs.toBitVec.toNat : Int))
  cases h : decide ((lhs.toBitVec.toNat : Int) < (rhs.toBitVec.toNat : Int))
  · rw [Bool.not_false, decide_eq_true_iff]; have := of_decide_eq_false h; omega
  · rw [Bool.not_true, decide_eq_false_iff_not]; have := of_decide_eq_true h; omega

private theorem btype_cond (kind : bop) (cpu : State) (pending : UInt32) (src1 src2 : Reg) :
    ClockRuns (match kind with
      | .BEQ => do pure ((← rX_bits (index src1)).toNat == (← rX_bits (index src2)).toNat)
      | .BNE => do pure (!((← rX_bits (index src1)).toNat == (← rX_bits (index src2)).toNat))
      | .BLT => do pure (zopz0zI_s (← rX_bits (index src1)) (← rX_bits (index src2)))
      | .BGE => do pure (zopz0zKzJ_s (← rX_bits (index src1)) (← rX_bits (index src2)))
      | .BLTU => do pure (zopz0zI_u (← rX_bits (index src1)) (← rX_bits (index src2)))
      | .BGEU => do pure (zopz0zKzJ_u (← rX_bits (index src1)) (← rX_bits (index src2))))
      ⟨cpu, pending⟩ (btypeTaken kind (cpu.read src1) (cpu.read src2)) ⟨cpu, pending⟩ := by
  have r1 := (read cpu src1).liftClock pending; have r2 := (read cpu src2).liftClock pending
  cases kind <;> dsimp only [btypeTaken]
  · exact Effects.bind r1 (Effects.bind r2 (by rw [beq_bits]; exact .done))
  · exact Effects.bind r1 (Effects.bind r2 (by
      rw [beq_bits]; cases decide (cpu.read src1 = cpu.read src2) <;> exact .done))
  · exact Effects.bind r1 (Effects.bind r2 (by rw [slt_bits]; exact .done))
  · exact Effects.bind r1 (Effects.bind r2 (by rw [sge_bits]; exact .done))
  · exact Effects.bind r1 (Effects.bind r2 (by rw [ult_bits]; exact .done))
  · exact Effects.bind r1 (Effects.bind r2 (by rw [uge_bits]; exact .done))

theorem btype_exec {compressed : Bool} (kind : bop) (cpu : State) (pending : UInt32)
    (src1 src2 : Reg) (imm : BitVec 13)
    (valid : btypeTaken kind (cpu.read src1) (cpu.read src2) = true → aligned compressed (cpu.pc + btypeOffset imm)) :
    let target := if btypeTaken kind (cpu.read src1) (cpu.read src2) then cpu.pc + btypeOffset imm else pending
    ClockRuns (CtrlMem.btypeProfile (jumpProfile (profile compressed)) imm (index src2) (index src1) kind)
      ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, target⟩ := by
  unfold CtrlMem.btypeProfile; apply Effects.bind (btype_cond kind cpu pending src1 src2)
  cases taken : btypeTaken kind (cpu.read src1) (cpu.read src2)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact .done
  · simp only [↓reduceIte]; apply Effects.read Cell.pc ⟨.PC, rfl⟩ rfl; dsimp only
    change ClockRuns (jumpProfile (profile compressed) (cpu.pc + btypeOffset imm).toBitVec) _ _ _
    rw [jump_aligned _ (valid taken)]
    exact .bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done

theorem btype_correct {compressed : Bool} (kind : bop) (cpu : State) (stride : UInt32)
    (src1 src2 : Reg) (imm : BitVec 13)
    (valid : btypeTaken kind (cpu.read src1) (cpu.read src2) = true → aligned compressed (cpu.pc + btypeOffset imm)) :
    let target := if btypeTaken kind (cpu.read src1) (cpu.read src2) then cpu.pc + btypeOffset imm else cpu.pc + stride
    ClockRuns (stepClock (CtrlMem.btypeProfile (jumpProfile (profile compressed)) imm (index src2) (index src1) kind))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS ⟨{ cpu with pc := target }, target⟩ :=
  Effects.bind (btype_exec kind cpu (cpu.pc + stride) src1 src2 imm valid) (Effects.bind (commitPC cpu _) .done)

private theorem ite_pc_true (b : Bool) (pc offset : UInt32) :
    (if b = true then pc + offset else pc + 4) = pc + (if (b == true) = true then offset else 4) := by cases b <;> rfl
private theorem ite_pc_false (b : Bool) (pc offset : UInt32) :
    (if (b == false) = true then pc + offset else pc + 4) = pc + (if (b == false) = true then offset else 4) := by cases b <;> rfl

theorem btype_execute_4 (kind : bop) (cpu : State) (src1 src2 : Reg) (imm : BitVec 13)
    (valid : btypeTaken kind (cpu.read src1) (cpu.read src2) = true → aligned false (cpu.pc + btypeOffset imm)) :
    let final := execute cpu (btypeInst false kind src1 src2 (btypeOffset imm))
    ClockRuns (stepClock (CtrlMem.btypeProfile (jumpProfile (profile false)) imm (index src2) (index src1) kind))
      ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS ⟨final, final.pc⟩ := by
  have h := btype_correct (compressed := false) kind cpu 4 src1 src2 imm valid
  have pcEq : (if btypeTaken kind (cpu.read src1) (cpu.read src2) then cpu.pc + btypeOffset imm else cpu.pc + 4) =
      (execute cpu (btypeInst false kind src1 src2 (btypeOffset imm))).pc := by
    cases kind <;> simp only [btypeTaken, btypeInst, execute, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact ite_pc_true _ _ _ | exact ite_pc_false _ _ _
  have eq : { cpu with pc := if btypeTaken kind (cpu.read src1) (cpu.read src2)
      then cpu.pc + btypeOffset imm else cpu.pc + 4 } =
      execute cpu (btypeInst false kind src1 src2 (btypeOffset imm)) := by rw [pcEq]; cases kind <;> rfl
  simpa only [← eq] using h

private theorem cast_same {α β : Type} {lhs rhs : α} {t : α = β} (h : cast t lhs = cast t rhs) : lhs = rhs := by
  cases t; exact h

private theorem clock_bind_inv {α β : Type} {action : SailM α} {next : α → SailM β}
    {start final mid : Machine} {value : α} {result : β}
    (first : ClockRuns action start value mid) (whole : ClockRuns (action >>= next) start result final) :
    ClockRuns (next value) mid result final := by
  generalize eq : (action >>= next) = act at whole
  induction first generalizing act with
  | done => subst act; exact whole
  | read reg slot mapped _ _ ih =>
    cases whole with
    | read other target otherMap _ rest =>
      cases slot; cases target; cases eq
      have := clockBank.unique reg other (by rw [mapped, otherMap]); subst other; exact ih _ rfl rest
    | _ => cases eq
  | write reg slot mapped val _ _ ih =>
    cases whole with
    | write other target otherMap word cont' rest =>
      injection eq with eff contEq; injection eff with eff; injection eff with eff
      injection eff with names _ values; cases slot; cases target; simp only at names; cases names
      have : val = word := cast_same (eq_of_heq values); subst word; subst cont'
      have := clockBank.unique reg other (by rw [mapped, otherMap]); subst other; exact ih _ rfl rest
    | _ => cases eq

theorem btype_misaligned_rejected (kind : bop) (cpu : State) (pending : UInt32)
    (src1 src2 : Reg) (imm : BitVec 13)
    (taken : btypeTaken kind (cpu.read src1) (cpu.read src2) = true)
    (misaligned : (cpu.pc + btypeOffset imm).toNat % 4 = 2) (final : Machine) :
    ¬ ClockRuns (CtrlMem.btypeProfile (jumpProfile (profile false)) imm (index src2) (index src1) kind)
      ⟨cpu, pending⟩ RETIRE_SUCCESS final := by
  intro claimed
  have h1 := clock_bind_inv (btype_cond kind cpu pending src1 src2) claimed
  rw [taken] at h1; simp only [↓reduceIte] at h1
  let target := cpu.pc + btypeOffset imm
  have b0 : Sail.BitVec.access target.toBitVec 0 = 0#1 := by
    change BitVec.ofBool (target.toNat.testBit 0) = _
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, show target.toNat % 2 = 0 by dsimp [target]; omega]; rfl
  have b1 : Sail.BitVec.access target.toBitVec 1 = 1#1 := by
    change BitVec.ofBool (target.toNat.testBit 1) = _
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one, show target.toNat / 2 % 2 = 1 by dsimp [target]; omega]; rfl
  have sep : ∀ c : Cell, c.port.map Port.name ≠ some .cur_privilege := by
    intro c; cases c with
    | gpr r => exact (by decide +kernel : ∀ r : Reg, (port r).map Port.name ≠ some .cur_privilege) r
    | _ => decide +kernel
  have h2 := clock_bind_inv (.read Cell.pc ⟨.PC, rfl⟩ rfl (fun w => pure w) .done) h1
  change ClockRuns (jumpProfile (profile false) target.toBitVec) ⟨cpu, pending⟩ RETIRE_SUCCESS final at h2
  rw [show jumpProfile (profile false) target.toBitVec =
      (do trap (← exception_context (.E_Fetch_Addr_Align ()) target.toBitVec)) by
    unfold jumpProfile; rw [b0, b1]; rfl] at h2
  generalize trapEq : (do trap (← exception_context (.E_Fetch_Addr_Align ()) target.toBitVec) :
      SailM ExecutionResult) = act at h2
  cases h2 with
  | read c2 s2 m2 _ _ =>
    have a := sep c2; change c2.port = some s2 at m2; rw [m2] at a; cases s2; cases trapEq; exact a rfl
  | _ => cases trapEq

theorem jal_exec {compressed : Bool} (cpu : State) (stride : UInt32) (dst : Reg) (imm : BitVec 21)
    (valid : aligned compressed (cpu.pc + jalOffset imm)) :
    let target := cpu.pc + jalOffset imm
    ClockRuns (CtrlMem.jalProfile (jumpProfile (profile compressed)) imm (index dst))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS ⟨cpu.write dst (cpu.pc + stride), target⟩ := by
  unfold CtrlMem.jalProfile
  apply Effects.bind (.read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun w => pure w) .done)
  dsimp only [bind, pure, FreeM.bind]; apply Effects.read Cell.pc ⟨.PC, rfl⟩ rfl
  dsimp only [bind, pure, FreeM.bind, clockBank, Machine.read]
  apply Effects.bind (by
    change ClockRuns (jumpProfile (profile compressed) (cpu.pc + jalOffset imm).toBitVec) _ _ _
    rw [jump_aligned _ valid]
    exact .bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done)
  exact Effects.bind ((write cpu dst (cpu.pc + stride)).liftClock _) .done

theorem jal_correct {compressed : Bool} (cpu : State) (stride : UInt32) (dst : Reg) (imm : BitVec 21)
    (valid : aligned compressed (cpu.pc + jalOffset imm)) :
    let target := cpu.pc + jalOffset imm
    ClockRuns (stepClock (CtrlMem.jalProfile (jumpProfile (profile compressed)) imm (index dst)))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS ⟨{ cpu.write dst (cpu.pc + stride) with pc := target }, target⟩ :=
  Effects.bind (jal_exec cpu stride dst imm valid) (Effects.bind (commitPC _ _) .done)

theorem jal_execute_4 {compressed : Bool} (cpu : State) (dst : Reg) (imm : BitVec 21)
    (valid : aligned compressed (cpu.pc + jalOffset imm)) :
    ClockRuns (stepClock (CtrlMem.jalProfile (jumpProfile (profile compressed)) imm (index dst)))
      ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS ⟨execute cpu (.jal dst (jalOffset imm)), cpu.pc + jalOffset imm⟩ :=
  jal_correct cpu 4 dst imm valid

private theorem mask_lsb0 (target : BitVec 32) :
    Sail.BitVec.update target 0 0#1 = (UInt32.ofBitVec target &&& 0xfffffffe).toBitVec := by
  change ((0xfffffffe#32 &&& target) ||| 0#32) = target &&& 0xfffffffe#32
  rw [BitVec.or_zero, BitVec.and_comm]

theorem jalr_exec {compressed : Bool} (cpu : State) (stride : UInt32) (src dst : Reg) (imm : BitVec 12)
    (valid : aligned compressed ((cpu.read src + immWord imm) &&& 0xfffffffe)) :
    let target := (cpu.read src + immWord imm) &&& 0xfffffffe
    ClockRuns (CtrlMem.jalrProfile (jumpProfile (profile compressed))
        (updateProfile (profile compressed)) imm (index src) (index dst))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS ⟨cpu.write dst (cpu.pc + stride), target⟩ := by
  unfold CtrlMem.jalrProfile
  apply Effects.bind (.read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun w => pure w) .done); dsimp only
  apply Effects.bind ((read cpu src).liftClock (cpu.pc + stride))
  apply Effects.bind (Effects.done (value := (cpu.read src + immWord imm).toBitVec)); rw [mask_lsb0]
  have jump := jump_aligned ((cpu.read src + immWord imm) &&& 0xfffffffe) valid
  change jumpProfile (profile compressed) ((cpu.read src + immWord imm) &&& 0xfffffffe).toBitVec = _ at jump
  apply Effects.bind (by rw [jump]; exact .bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done)
  apply Effects.bind (by unfold updateProfile profile; exact .done)
  exact Effects.bind ((write cpu dst (cpu.pc + stride)).liftClock _) .done

theorem jalr_general_correct {compressed : Bool} (cpu : State) (stride : UInt32)
    (src dst : Reg) (imm : BitVec 12)
    (valid : aligned compressed ((cpu.read src + immWord imm) &&& 0xfffffffe)) :
    let target := (cpu.read src + immWord imm) &&& 0xfffffffe
    ClockRuns (stepClock (CtrlMem.jalrProfile (jumpProfile (profile compressed))
        (updateProfile (profile compressed)) imm (index src) (index dst)))
      ⟨cpu, cpu.pc + stride⟩ RETIRE_SUCCESS ⟨{ cpu.write dst (cpu.pc + stride) with pc := target }, target⟩ :=
  Effects.bind (jalr_exec cpu stride src dst imm valid) (Effects.bind (commitPC _ _) .done)

theorem jalr_execute_4 {compressed : Bool} (cpu : State) (src dst : Reg) (imm : BitVec 12)
    (valid : aligned compressed ((cpu.read src + immWord imm) &&& 0xfffffffe)) :
    let target := (cpu.read src + immWord imm) &&& 0xfffffffe
    ClockRuns (stepClock (CtrlMem.jalrProfile (jumpProfile (profile compressed))
        (updateProfile (profile compressed)) imm (index src) (index dst)))
      ⟨cpu, cpu.pc + 4⟩ RETIRE_SUCCESS ⟨execute cpu (.jalr dst src (immWord imm)), target⟩ :=
  jalr_general_correct cpu 4 src dst imm valid

end LeanNative.RV32Sail
