import SignerFetch
import SignerMapped

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

def checkMainTarget (mainPCs calleePCs exits : List UInt32) (code : Fetch) (pc : UInt32) : Bool :=
  let ok := fun t => memU32 t mainPCs || memU32 t exits
  match fetchInst code pc with
  | some (.alu ..) | some (.auipc ..) | some (.immediate ..) | some (.srli ..)
  | some (.slli ..) | some (.aluImm ..) => ok (pc + 4)
  | some (.compact ..) | some (.li ..) | some (.addi ..) | some (.cshift ..)
  | some (.candi ..) => ok (pc + 2)
  | some (.jump off) => ok (pc + off)
  | some (.equality cmp _ _ _ off) => ok (pc + (if cmp then 2 else 4)) && ok (pc + off)
  | some (.signedBranch _ _ _ off) | some (.branch _ _ _ off) => ok (pc + 4) && ok (pc + off)
  | some (.jal dst off) =>
    if decide (dst = 0) then ok (pc + off)
    else if decide (dst = 1) then memU32 (pc + 4) mainPCs && (memU32 (pc + off) calleePCs || ok (pc + off))
    else false
  | some (.jr _) | some (.jalr ..) => false
  | none =>
    if (storeAt code pc).isSome then ok (pc + 4)
    else if (stackAt code pc).isSome then ok (pc + 2)
    else if (loadAt code pc).isSome || (wordAt code pc).isSome then ok (pc + 4)
    else false

def checkCalleeTarget (calleePCs exits : List UInt32) (code : Fetch) (pc : UInt32) : Bool :=
  let ok := fun t => memU32 t calleePCs || memU32 t exits
  match fetchInst code pc with
  | some (.alu _ dst _ _) | some (.auipc dst _) | some (.immediate dst _ _)
  | some (.srli dst _ _) | some (.slli dst _ _) | some (.aluImm _ dst _ _) => decide (dst ≠ 1) && ok (pc + 4)
  | some (.compact _ dst _ _) | some (.li dst _) | some (.addi dst _)
  | some (.cshift _ dst _) | some (.candi dst _) => decide (dst ≠ 1) && ok (pc + 2)
  | some (.jump off) => ok (pc + off)
  | some (.equality cmp _ _ _ off) => ok (pc + (if cmp then 2 else 4)) && ok (pc + off)
  | some (.signedBranch _ _ _ off) | some (.branch _ _ _ off) => ok (pc + 4) && ok (pc + off)
  | some (.jal dst off) => decide (dst = 0) && ok (pc + off)
  | some (.jr src) => decide (src = 1)
  | some (.jalr dst src imm) => decide (dst = 0 ∧ src = 1 ∧ imm = 0)
  | none =>
    if (storeAt code pc).isSome then ok (pc + 4)
    else match stackAt code pc with
      | some op => (op.saving || decide (op.reg ≠ 1)) && ok (pc + 2)
      | none => match loadAt code pc with
        | some ld => decide (ld.dst ≠ 1) && ok (pc + 4)
        | none => match wordAt code pc with
          | some op => (op.saving || decide (op.reg ≠ 1)) && ok (pc + 4)
          | none => false

noncomputable def checkSlice (napot : BitVec 32) (code : Fetch) (base : UInt32) (bytes : List UInt8) : Bool :=
  match walkSlice base bytes with
  | none => false
  | some pcs => pcs.all (checkAt napot code)

noncomputable def checkClosedSlices (napot : BitVec 32) (code : Fetch)
    (mainPCs calleePCs exits : List UInt32) : Bool :=
  mainPCs.all (fun pc => checkAt napot code pc && checkMainTarget mainPCs calleePCs exits code pc) &&
  calleePCs.all (fun pc => checkAt napot code pc && checkCalleeTarget calleePCs exits code pc) &&
  exits.all (isStuck code)

def InRegion (mainPCs calleePCs : List UInt32) (st : RV32Memory.Machine) : Prop :=
  st.cpu.pc ∈ mainPCs ∨ (st.cpu.pc ∈ calleePCs ∧ (st.cpu.regs 1 &&& 0xfffffffe) ∈ mainPCs)

private theorem mask_even_id (pc : UInt32) (h : pc.toNat % 2 = 0) : pc &&& 0xfffffffe = pc := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  cases i with
  | zero =>
    have h0 : pc.toBitVec.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      change decide (pc.toNat % 2 = 1) = false; rw [h]; rfl
    rw [h0]; rfl
  | succ k =>
    have hm : ((0xfffffffe : UInt32).toBitVec).getLsbD (k + 1) = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      exact (by decide +kernel : ∀ j : Fin 31, (4294967294 : Nat).testBit (j.val + 1) = true) ⟨k, by omega⟩
    rw [hm, Bool.and_true]

private theorem or_main {mainPCs calleePCs exits : List UInt32} {next : RV32Memory.Machine}
    (h : (memU32 next.cpu.pc mainPCs || memU32 next.cpu.pc exits) = true) :
    InRegion mainPCs calleePCs next ∨ next.cpu.pc ∈ exits := by
  rcases Bool.or_eq_true_iff.mp h with a | b
  · exact .inl (.inl (memU32_true a))
  · exact .inr (memU32_true b)

private theorem or_callee {mainPCs calleePCs exits : List UInt32} {next : RV32Memory.Machine}
    (hRa : (next.cpu.regs 1 &&& 0xfffffffe) ∈ mainPCs)
    (h : (memU32 next.cpu.pc calleePCs || memU32 next.cpu.pc exits) = true) :
    InRegion mainPCs calleePCs next ∨ next.cpu.pc ∈ exits := by
  rcases Bool.or_eq_true_iff.mp h with a | b
  · exact .inl (.inr ⟨memU32_true a, hRa⟩)
  · exact .inr (memU32_true b)

private theorem next_main {napot : BitVec 32} {code : Fetch} {mainPCs calleePCs exits : List UInt32}
    {readable writable : Writable} {st next : RV32Memory.Machine}
    (hCov : CoveredAt napot code st.cpu.pc)
    (hT : checkMainTarget mainPCs calleePCs exits code st.cpu.pc = true)
    (stepped : RV32Permissions.step code readable writable st = some next) :
    InRegion mainPCs calleePCs next ∨ next.cpu.pc ∈ exits := by
  unfold checkMainTarget at hT
  cases hF : fetchInst code st.cpu.pc with
  | some inst =>
    rw [hF] at hT; simp only [RV32Permissions.step, RV32Leaf.step, hF, Option.map_some] at stepped
    cases Option.some.inj stepped
    cases inst with
    | alu _ _ _ _ | auipc _ _ | immediate _ _ _ | srli _ _ _ | slli _ _ _ | aluImm _ _ _ _
    | compact _ _ _ _ | li _ _ | addi _ _ | cshift _ _ _ | candi _ _ | jump _ => exact or_main hT
    | equality cmp onEq s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide (st.cpu.read s1 = st.cpu.read s2) == onEq
      · exact or_main t1
      · exact or_main t2
    | signedBranch onL s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide ((st.cpu.read s1).toInt32 < (st.cpu.read s2).toInt32) == onL
      · exact or_main t1
      · exact or_main t2
    | branch onL s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide (st.cpu.read s1 < st.cpu.read s2) == onL
      · exact or_main t1
      · exact or_main t2
    | jal dst off =>
      dsimp only at hT
      cases h0 : decide (dst = 0) with
      | true => simp only [h0, ↓reduceIte] at hT; exact or_main hT
      | false =>
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at hT
        cases h1 : decide (dst = 1) with
        | false => simp only [h1, Bool.false_eq_true, ↓reduceIte] at hT
        | true =>
          simp only [h1, ↓reduceIte] at hT; obtain rfl := of_decide_eq_true h1
          obtain ⟨hRet, hDest⟩ := Bool.and_eq_true_iff.mp hT
          have hEven : (st.cpu.pc + 4).toNat % 2 = 0 := by
            have ev : st.cpu.pc.toNat % 2 = 0 := by rcases hCov with c | c <;> exact c.1
            rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by rfl, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32)]; omega
          rcases Bool.or_eq_true_iff.mp hDest with toCal | toMain
          · exact .inl (.inr ⟨memU32_true toCal, by simpa [execute, State.write, mask_even_id _ hEven] using memU32_true hRet⟩)
          · exact or_main toMain
    | jr _ | jalr _ _ _ => cases hT
  | none =>
    rw [hF] at hT; unfold RV32Permissions.step RV32Leaf.step at stepped; rw [hF] at stepped
    dsimp only [Option.map_none] at stepped
    cases hS : storeAt code st.cpu.pc with
    | some s =>
      rw [hS] at hT stepped; simp only [Option.isSome_some, ↓reduceIte] at hT
      cases hP : writable (s.address st.cpu) with
      | false => simp [hP, guard] at stepped; cases stepped
      | true => simp [hP, guard] at stepped; subst stepped; exact or_main hT
    | none =>
      rw [hS] at hT stepped; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT
      cases hK : stackAt code st.cpu.pc with
      | some op =>
        rw [hK] at hT stepped; simp only [Option.isSome_some, ↓reduceIte] at hT
        cases hP : wordAllowed (if op.saving then writable else readable) (op.address st.cpu) with
        | false => simp [hP, guard] at stepped; cases stepped
        | true =>
          simp [hP, guard] at stepped; subst stepped
          have hPc : (stackExec st op).cpu.pc = st.cpu.pc + 2 := by unfold stackExec; cases op.saving <;> rfl
          exact or_main (by rw [hPc]; exact hT)
      | none =>
        rw [hK] at hT stepped; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT
        cases hL : loadAt code st.cpu.pc with
        | some ld =>
          rw [hL] at hT stepped; simp only [Option.isSome_some, Bool.true_or, ↓reduceIte] at hT
          cases hP : readable (ld.address st.cpu) with
          | false => simp [hP, guard] at stepped; cases stepped
          | true => simp [hP, guard] at stepped; subst stepped; exact or_main hT
        | none =>
          rw [hL] at hT stepped
          cases hW : wordAt code st.cpu.pc with
          | none => simp [hW] at stepped
          | some op =>
            rw [hW] at hT stepped; simp only [Option.isSome_none, Option.isSome_some, Bool.false_or, ↓reduceIte] at hT
            cases hP : wordAllowed (if op.saving then writable else readable) (op.address st.cpu) with
            | false => simp [hP, guard] at stepped; cases stepped
            | true =>
              simp [hP, guard] at stepped; subst stepped
              have hPc : (wordExec st op).cpu.pc = st.cpu.pc + 4 := by unfold wordExec; cases op.saving <;> rfl
              exact or_main (by rw [hPc]; exact hT)

private theorem next_callee {code : Fetch} {mainPCs calleePCs exits : List UInt32}
    {readable writable : Writable} {st next : RV32Memory.Machine}
    (hRa : (st.cpu.regs 1 &&& 0xfffffffe) ∈ mainPCs)
    (hT : checkCalleeTarget calleePCs exits code st.cpu.pc = true)
    (stepped : RV32Permissions.step code readable writable st = some next) :
    InRegion mainPCs calleePCs next ∨ next.cpu.pc ∈ exits := by
  unfold checkCalleeTarget at hT
  cases hF : fetchInst code st.cpu.pc with
  | some inst =>
    rw [hF] at hT; simp only [RV32Permissions.step, RV32Leaf.step, hF, Option.map_some] at stepped
    cases Option.some.inj stepped
    cases inst with
    | alu _ dst _ _ | auipc dst _ | immediate dst _ _ | srli dst _ _ | slli dst _ _ | aluImm _ dst _ _
    | compact _ dst _ _ | li dst _ | addi dst _ | cshift _ dst _ | candi dst _ =>
      obtain ⟨hNe, hDest⟩ := Bool.and_eq_true_iff.mp hT
      have ne1 : (1 : Reg) ≠ dst := Ne.symm (of_decide_eq_true hNe)
      exact or_callee (by simp [execute, State.write, ne1]; exact hRa) hDest
    | jump off => exact or_callee hRa hT
    | equality cmp onEq s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide (st.cpu.read s1 = st.cpu.read s2) == onEq
      · exact or_callee hRa t1
      · exact or_callee hRa t2
    | signedBranch onL s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide ((st.cpu.read s1).toInt32 < (st.cpu.read s2).toInt32) == onL
      · exact or_callee hRa t1
      · exact or_callee hRa t2
    | branch onL s1 s2 off =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp hT
      dsimp only [execute]; cases decide (st.cpu.read s1 < st.cpu.read s2) == onL
      · exact or_callee hRa t1
      · exact or_callee hRa t2
    | jal dst off =>
      obtain ⟨h0, hDest⟩ := Bool.and_eq_true_iff.mp hT; obtain rfl := of_decide_eq_true h0
      have hKeep : (execute st.cpu (.jal 0 off)).regs 1 = st.cpu.regs 1 := by simp [execute, State.write]
      exact or_callee (by rw [hKeep]; exact hRa) hDest
    | jr src => obtain rfl := of_decide_eq_true hT; exact .inl (.inl (by simpa [execute, State.read] using hRa))
    | jalr dst src imm =>
      obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hT
      exact .inl (.inl (by simpa [execute, State.read] using hRa))
  | none =>
    rw [hF] at hT; unfold RV32Permissions.step RV32Leaf.step at stepped; rw [hF] at stepped
    dsimp only [Option.map_none] at stepped
    cases hS : storeAt code st.cpu.pc with
    | some s =>
      rw [hS] at hT stepped; simp only [Option.isSome_some, ↓reduceIte] at hT
      cases hP : writable (s.address st.cpu) with
      | false => simp [hP, guard] at stepped; cases stepped
      | true => simp [hP, guard] at stepped; subst stepped; exact or_callee hRa hT
    | none =>
      rw [hS] at hT stepped; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hT
      cases hK : stackAt code st.cpu.pc with
      | some op =>
        rw [hK] at hT stepped; obtain ⟨hKeepB, hDest⟩ := Bool.and_eq_true_iff.mp hT
        cases hP : wordAllowed (if op.saving then writable else readable) (op.address st.cpu) with
        | false => simp [hP, guard] at stepped; cases stepped
        | true =>
          simp [hP, guard] at stepped; subst stepped
          have hPc : (stackExec st op).cpu.pc = st.cpu.pc + 2 := by unfold stackExec; cases op.saving <;> rfl
          have hKeep : (stackExec st op).cpu.regs 1 = st.cpu.regs 1 := by
            unfold stackExec; cases hsav : op.saving
            · rw [hsav] at hKeepB; simp only [Bool.false_or, decide_eq_true_eq] at hKeepB; simp [State.write, Ne.symm hKeepB]
            · rfl
          exact or_callee (by rw [hKeep]; exact hRa) (by rw [hPc]; exact hDest)
      | none =>
        rw [hK] at hT stepped
        cases hL : loadAt code st.cpu.pc with
        | some ld =>
          rw [hL] at hT stepped; obtain ⟨hNe, hDest⟩ := Bool.and_eq_true_iff.mp hT
          cases hP : readable (ld.address st.cpu) with
          | false => simp [hP, guard] at stepped; cases stepped
          | true =>
            simp [hP, guard] at stepped; subst stepped
            have ne1 : (1 : Reg) ≠ ld.dst := Ne.symm (of_decide_eq_true hNe)
            exact or_callee (by simp [RV32Memory.readByte, State.write, ne1]; exact hRa) hDest
        | none =>
          rw [hL] at hT stepped
          cases hW : wordAt code st.cpu.pc with
          | none => simp [hW] at stepped
          | some op =>
            rw [hW] at hT stepped; obtain ⟨hKeepB, hDest⟩ := Bool.and_eq_true_iff.mp hT
            cases hP : wordAllowed (if op.saving then writable else readable) (op.address st.cpu) with
            | false => simp [hP, guard] at stepped; cases stepped
            | true =>
              simp [hP, guard] at stepped; subst stepped
              have hPc : (wordExec st op).cpu.pc = st.cpu.pc + 4 := by unfold wordExec; cases op.saving <;> rfl
              have hKeep : (wordExec st op).cpu.regs 1 = st.cpu.regs 1 := by
                unfold wordExec; cases hsav : op.saving
                · rw [hsav] at hKeepB; simp only [Bool.false_or, decide_eq_true_eq] at hKeepB; simp [State.write, Ne.symm hKeepB]
                · rfl
              exact or_callee (by rw [hKeep]; exact hRa) (by rw [hPc]; exact hDest)

theorem closed_refine_run {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (cOn : Bare.profile codeCfg = true)
    (handlers : Bare.Handlers) {wBase wSize : BitVec 64}
    {readable writable : Writable}
    (rCov : ReadCover (Bare.toSysConfig codeCfg) readable)
    (wReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) wBase wSize true)
    (wPin : ∀ a : UInt32, writable a = true → wBase.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ wBase.toNat + wSize.toNat)
    (hooks : DataMem.BusHooks) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code1 code2 : Fetch} {mainPCs calleePCs exits : List UInt32}
    (closed : checkClosedSlices napot code1 mainPCs calleePCs exits = true) (sub : SubFetch code1 code2)
    {start final : RV32Memory.Machine} {count : Nat}
    (entry : InRegion mainPCs calleePCs start)
    (ran : RV32Permissions.run code1 readable writable count start = some final) (pending : UInt32) :
    Retires codeCfg handlers.fetch (Bare.physical code2) hooks tail cTail count
      (⟨start.cpu, pending⟩, start.data) (⟨final.cpu, if count = 0 then pending else final.cpu.pc⟩, final.data) := by
  simp only [checkClosedSlices, Bool.and_eq_true] at closed
  obtain ⟨⟨hMain, hCal⟩, hExits⟩ := closed
  induction count generalizing start pending with
  | zero => cases Option.some.inj ran; exact .done
  | succ count ih =>
    rw [RV32Permissions.run] at ran
    cases hstep : RV32Permissions.step code1 readable writable start with
    | none => rw [hstep] at ran; cases ran
    | some next =>
      rw [hstep] at ran
      have cov1 : CoveredAt napot code1 start.cpu.pc := by
        rcases entry with hM | ⟨hC, _⟩
        · exact checkAt_sound (Bool.and_eq_true_iff.mp (all_mem hMain _ hM)).1
        · exact checkAt_sound (Bool.and_eq_true_iff.mp (all_mem hCal _ hC)).1
      have step2 := step_mono sub cov1 hstep
      have first := refine_step codeCfg cOn handlers rCov wReg wPin hooks tail cTail
        (cov1.mono sub) step2 pending
      cases count with
      | zero => cases Option.some.inj ran; exact .cons first .done
      | succ k =>
        have hNext : InRegion mainPCs calleePCs next ∨ next.cpu.pc ∈ exits := by
          rcases entry with hM | ⟨hC, hRa⟩
          · exact next_main cov1 (Bool.and_eq_true_iff.mp (all_mem hMain _ hM)).2 hstep
          · exact next_callee hRa (Bool.and_eq_true_iff.mp (all_mem hCal _ hC)).2 hstep
        rcases hNext with ok | ex
        · exact .cons first (ih ok ran next.cpu.pc)
        · simp only [Option.bind_some] at ran
          rw [RV32Permissions.run, isStuck_step (all_mem hExits _ ex) readable writable next rfl] at ran
          cases ran

end LeanNative.RV32Sail.SignerSail
