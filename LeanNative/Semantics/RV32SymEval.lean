import LeanNative.Semantics.RV32SymInst

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf RV32Scalar RV32Memory RV32Permissions

def stepSym (lay : SymLayout) (codeFetch romFetch : Fetch) (s : SymState) : Option SymState :=
  match fetchInst codeFetch s.pc with
  | some inst => stepInst s inst
  | none =>
    match storeAt codeFetch s.pc with
    | some st =>
      match s.constAddr? st.base st.displacement with
      | some addr =>
        match s.storeByte? lay addr (s.readReg st.src) with
        | some arena' => some { s with pc := s.pc + 4, arena := arena' }
        | none => none
      | none => none
    | none =>
      match stackAt codeFetch s.pc with
      | some op =>
        match s.constAddr? 2 op.offset with
        | some addr =>
          if op.saving then
            match s.storeWord? lay addr (s.readReg op.reg) with
            | some (st', ar') => some { s with pc := s.pc + 2, stack := st', arena := ar' }
            | none => none
          else
            match s.loadWord? lay addr with
            | some w => some { s with pc := s.pc + 2, regs := s.writeReg op.reg w }
            | none => none
        | none => none
      | none =>
        match loadAt codeFetch s.pc with
        | some ld =>
          match s.constAddr? ld.base ld.displacement with
          | some addr =>
            match s.loadByte? lay addr with
            | some b => some { s with pc := s.pc + 4, regs := s.writeReg ld.dst (SymWord.ofByte b) }
            | none => none
          | none => none
        | none =>
          match wordAt codeFetch s.pc with
          | some op =>
            match s.constAddr? op.base op.displacement with
            | some addr =>
              if op.saving then
                match s.storeWord? lay addr (s.readReg op.reg) with
                | some (st', ar') => some { s with pc := s.pc + 4, stack := st', arena := ar' }
                | none => none
              else
                match s.loadWord? lay addr with
                | some w => some { s with pc := s.pc + 4, regs := s.writeReg op.reg w }
                | none => none
            | none => none
          | none =>
            match compactAt codeFetch s.pc with
            | some ld =>
              match s.constAddr? ld.base ld.displacement with
              | some addr =>
                match readOnlyWord romFetch lay.writable addr with
                | some word => some { s with pc := s.pc + 2, regs := s.writeReg ld.dst (.const word) }
                | none => none
              | none => none
            | none => none

theorem stepSym_sound {lay : SymLayout} (hv : lay.Valid) {codeFetch romFetch : Fetch}
    {env : Nat → Bool} {sav : Nat → UInt32} {s s' : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) (h : stepSym lay codeFetch romFetch s = some s') :
    ∃ m', RV32Permissions.mappedStep codeFetch romFetch lay.writable lay.writable m = some m' ∧
      s'.Matches lay env sav m' := by
  have hpc := hm.pcEq
  unfold stepSym at h
  cases hfi : fetchInst codeFetch s.pc with
  | some inst =>
    simp only [hfi] at h
    refine ⟨⟨execute m.cpu inst, m.data⟩, ?_, stepInst_sound hm h⟩
    simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi]
  | none =>
    simp only [hfi] at h
    cases hst : storeAt codeFetch s.pc with
    | some st =>
      simp only [hst] at h
      cases hca : s.constAddr? st.base st.displacement <;> simp only [hca] at h
      · cases h
      · rename_i addr; cases hsb : s.storeByte? lay addr (s.readReg st.src) <;> simp only [hsb] at h
        · cases h
        · rename_i arena'; cases h
          have had : st.address m.cpu = addr := hm.constAddr hca
          obtain ⟨hw, hm'⟩ := hm.storeByte_sound hv hsb (s.pc + 4)
          refine ⟨write m st, ?_, ?_⟩
          · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, had, hw, guard]
          · simp only [write, had, hpc, hm.regsEq st.src]; exact hm'
    | none =>
      simp only [hst] at h
      cases hsk : stackAt codeFetch s.pc with
      | some op =>
        simp only [hsk] at h
        cases hca : s.constAddr? 2 op.offset <;> simp only [hca] at h
        · cases h
        · rename_i addr; have had : op.address m.cpu = addr := hm.constAddr hca
          cases hsav : op.saving
          · simp only [hsav, Bool.false_eq_true, ite_false] at h
            cases hlw : s.loadWord? lay addr <;> simp only [hlw] at h
            · cases h
            · rename_i w; cases h; obtain ⟨hw, hev⟩ := hm.loadWord_sound hv hlw
              refine ⟨stackExec m op, ?_, ?_⟩
              · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, had, hw, guard]
              · simpa only [stackExec, State.write, hsav, Bool.false_eq_true, ite_false, had, hpc, ← hev] using
                  hm.writeReg_matches op.reg w (s.pc + 2)
          · simp only [hsav, ite_true] at h
            cases hsw : s.storeWord? lay addr (s.readReg op.reg) <;> simp only [hsw] at h
            · cases h
            · rename_i p; rcases p with ⟨st', ar'⟩; cases h
              obtain ⟨hw, hm'⟩ := hm.storeWord_sound hv hsw (s.pc + 2)
              refine ⟨stackExec m op, ?_, ?_⟩
              · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, had, hw, guard]
              · simpa only [stackExec, hsav, ite_true, had, hpc, hm.regsEq op.reg] using hm'
      | none =>
        simp only [hsk] at h
        cases hld : loadAt codeFetch s.pc with
        | some ld =>
          simp only [hld] at h
          cases hca : s.constAddr? ld.base ld.displacement <;> simp only [hca] at h
          · cases h
          · rename_i addr; cases hlb : s.loadByte? lay addr <;> simp only [hlb] at h
            · cases h
            · rename_i b; cases h; have had : ld.address m.cpu = addr := hm.constAddr hca
              obtain ⟨hw, hev⟩ := hm.loadByte_sound hlb
              refine ⟨readByte m ld, ?_, ?_⟩
              · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, hld, had, hw, guard]
              · have hof := SymWord.eval_ofByte env sav b; rw [hev] at hof
                simpa only [readByte, State.write, had, hpc, ← hof] using hm.writeReg_matches ld.dst (SymWord.ofByte b) (s.pc + 4)
        | none =>
          simp only [hld] at h
          cases hwd : wordAt codeFetch s.pc with
          | some op =>
            simp only [hwd] at h
            cases hca : s.constAddr? op.base op.displacement <;> simp only [hca] at h
            · cases h
            · rename_i addr; have had : op.address m.cpu = addr := hm.constAddr hca
              cases hsav : op.saving
              · simp only [hsav, Bool.false_eq_true, ite_false] at h
                cases hlw : s.loadWord? lay addr <;> simp only [hlw] at h
                · cases h
                · rename_i w; cases h; obtain ⟨hw, hev⟩ := hm.loadWord_sound hv hlw
                  refine ⟨wordExec m op, ?_, ?_⟩
                  · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, hld, hwd, had, hw, guard]
                  · simpa only [wordExec, State.write, hsav, Bool.false_eq_true, ite_false, had, hpc, ← hev] using
                      hm.writeReg_matches op.reg w (s.pc + 4)
              · simp only [hsav, ite_true] at h
                cases hsw : s.storeWord? lay addr (s.readReg op.reg) <;> simp only [hsw] at h
                · cases h
                · rename_i p; rcases p with ⟨st', ar'⟩; cases h
                  obtain ⟨hw, hm'⟩ := hm.storeWord_sound hv hsw (s.pc + 4)
                  refine ⟨wordExec m op, ?_, ?_⟩
                  · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, hld, hwd, had, hw, guard]
                  · simpa only [wordExec, hsav, ite_true, had, hpc, hm.regsEq op.reg] using hm'
          | none =>
            simp only [hwd] at h
            cases hcp : compactAt codeFetch s.pc <;> simp only [hcp] at h
            · cases h
            · rename_i ld; cases hca : s.constAddr? ld.base ld.displacement <;> simp only [hca] at h
              · cases h
              · rename_i addr; cases hro : readOnlyWord romFetch lay.writable addr <;> simp only [hro] at h
                · cases h
                · rename_i word; cases h; have had : ld.address m.cpu = addr := hm.constAddr hca
                  refine ⟨⟨{ m.cpu.write ld.dst word with pc := m.cpu.pc + 2 }, m.data⟩, ?_, ?_⟩
                  · simp [RV32Permissions.mappedStep, RV32Permissions.step, RV32Leaf.step, hpc, hfi, hst, hsk, hld, hwd, hcp, had, hro]
                  · simpa only [hpc, SymWord.eval] using hm.writeReg_matches ld.dst (.const word) (s.pc + 2)

def scanSym (lay : SymLayout) (codeFetch romFetch : Fetch) : Nat → SymState → Option SymState
  | 0, s => some s
  | n + 1, s => (stepSym lay codeFetch romFetch s).bind (scanSym lay codeFetch romFetch n)

theorem scanSym_sound {lay : SymLayout} (hv : lay.Valid) {codeFetch romFetch : Fetch}
    {env : Nat → Bool} {sav : Nat → UInt32} {steps : Nat} {s s' : SymState} {m : Machine}
    (hm : s.Matches lay env sav m) (h : scanSym lay codeFetch romFetch steps s = some s') :
    ∃ m', RV32Permissions.mappedRun codeFetch romFetch lay.writable lay.writable steps m = some m' ∧
      s'.Matches lay env sav m' := by
  induction steps generalizing s m with
  | zero => cases h; exact ⟨m, rfl, hm⟩
  | succ n ih =>
    simp only [scanSym, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨m1, hm1, hmat1⟩ := stepSym_sound hv hm h1
    obtain ⟨m', hm', hmat'⟩ := ih hmat1 h2
    exact ⟨m', by rw [RV32Permissions.mappedRun, hm1, Option.bind_some]; exact hm', hmat'⟩

theorem loaded_scanSym {lay : SymLayout} {fetch rom : Fetch}
    {codeBase romBase : UInt32} {codeBytes romBytes : List UInt8}
    {codeDepth romDepth steps : Nat} {env : Nat → Bool} {sav : Nat → UInt32}
    {s s' : SymState} {m : Machine}
    (hlay : lay.check = true)
    (hcode : Loaded fetch codeBase codeBytes) (hrom : Loaded rom romBase romBytes)
    (hm : s.Matches lay env sav m)
    (h : scanSym lay (fetchTree codeBase codeDepth (Tree.ofList codeDepth codeBytes))
                     (fetchTree romBase romDepth (Tree.ofList romDepth romBytes)) steps s = some s') :
    ∃ m', RV32Permissions.mappedRun fetch rom lay.writable lay.writable steps m = some m' ∧
      s'.Matches lay env sav m' := by
  obtain ⟨m', hrun, hmat'⟩ := scanSym_sound (SymLayout.valid_of_check hlay) hm h
  exact ⟨m', RV32Permissions.mappedRun_extends
    (fetchTree_extends_of_loaded hcode codeDepth)
    (fetchTree_extends_of_loaded hrom romDepth) hrun, hmat'⟩

theorem loaded_ret_step {lay : SymLayout} {fetch rom : Fetch}
    {codeBase : UInt32} {codeBytes : List UInt8} {codeDepth : Nat}
    {env : Nat → Bool} {sav : Nat → UInt32} {s : SymState} {m : Machine}
    (hcode : Loaded fetch codeBase codeBytes) (hm : s.Matches lay env sav m)
    (hjr : fetchInst (fetchTree codeBase codeDepth (Tree.ofList codeDepth codeBytes)) s.pc = some (.jr 1))
    (hra : s.readReg 1 = .saved 1) :
    RV32Permissions.mappedRun fetch rom lay.writable lay.writable 1 m =
      some ⟨{ m.cpu with pc := sav 1 &&& 0xfffffffe }, m.data⟩ := by
  have hstep : RV32Permissions.step (fetchTree codeBase codeDepth (Tree.ofList codeDepth codeBytes))
      lay.writable lay.writable m = some ⟨execute m.cpu (.jr 1), m.data⟩ := by
    simp [RV32Permissions.step, RV32Leaf.step, hm.pcEq, hjr]
  have hext := (RV32Permissions.step_extends (fetchTree_extends_of_loaded hcode codeDepth) hstep).2
  have h1 : m.cpu.read 1 = sav 1 := by rw [hm.regsEq 1, hra]; rfl
  simp only [RV32Permissions.mappedRun, RV32Permissions.mappedStep, hext, execute, h1]; rfl

end LeanNative.RV32Anf
