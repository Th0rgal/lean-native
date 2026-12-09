import LeanNative.Metal.Syntax
import LeanNative.Semantics.Wave2Specs

/-!
# Wave 2 GPU lowering theorems — Metal half (`LeanNative.Metal.MapLowerProofs`)

Kernel-checked theorems for the `LNIR0 -> Metal 3.0` lowering of `map`-shaped loops:

1. the lowering round-trips (`readbackLane_lowerLaneBody`, `mslLaneCode_lowerMapKernel`);
2. the `OmniEval` lane refinement (`evalLaneCode_of_omniEval`, `mslLaneVal_eq_of_laneBodyComputes`);
3. the roadmap Gate 2 `RefinesOn` theorem (`metalMapLane_refines`);
4. the two refuted mutants (`metalMapLaneOob_not_contract`, `stagedStencilNoBarrier_not_contract`);
5. the reachable positive traces (`metalMapLane_traces`).
-/

namespace LeanNative.Metal

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave2Specs

/-! ## Round-trip of the emitted lane statements -/

theorem laneVarNames_roundtrip :
    ((List.range 64).all fun x => parseVarName ((mslVarName x).getD "") == some x) = true := by
  decide

theorem mslVarName_lt {x : VarId} {s : String} (h : mslVarName x = some s) : x < 64 := by
  unfold mslVarName at h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa [laneVarNames] using hi

theorem parseVarName_mslVarName {x : VarId} {s : String} (h : mslVarName x = some s) :
    parseVarName s = some x := by
  have hx : x < 64 := mslVarName_lt h
  have hall : (parseVarName ((mslVarName x).getD "") == some x) = true :=
    List.all_eq_true.mp laneVarNames_roundtrip x (List.mem_range.mpr hx)
  rw [h] at hall
  simpa using hall

theorem readbackScalarTy_lowerScalarTy {s : ScalarTy} {m : MSLType}
    (h : lowerScalarTy s = some m) : readbackScalarTy m = some s := by
  cases s
  all_goals simp [lowerScalarTy] at h
  all_goals cases h
  all_goals rfl

theorem readbackPrimOp_lowerPrimOp {op : PrimOp} {s : ScalarTy} {x y : VarId} {a b : String}
    {e : MSLExpr} (hx : mslVarName x = some a) (hy : mslVarName y = some b)
    (hOp : lowerPrimOp op s [.var a, .var b] = some e) :
    readbackPrimOp s e = some (op, [x, y]) := by
  have hx' := parseVarName_mslVarName hx
  have hy' := parseVarName_mslVarName hy
  cases op <;> simp only [lowerPrimOp] at hOp <;> try cases hOp
  all_goals
    split at hOp
    · cases hOp
      simp [readbackPrimOp, *]
    · cases hOp

theorem readbackLane_store (r : String) :
    readbackLane [.indexAssign "out" (.var "tid") (.var r)] =
      match parseVarName r with
      | some x => some (.ret x)
      | none => none := by
  rw [readbackLane]; rfl

theorem readbackLane_varDecl (ty : MSLType) (nm : String) (e : MSLExpr) (rest : List MSLStmt) :
    readbackLane (.varDecl ty nm e :: rest) =
      match readbackScalarTy ty with
      | none => none
      | some s =>
        match parseVarName nm with
        | none => none
        | some dst =>
          match readbackPrimOp s e with
          | none => none
          | some (op, args) =>
            match readbackLane rest with
            | none => none
            | some k => some (.letOp dst (.scalar s) op args k) := by
  rw [readbackLane]; rfl

/-- The statements the lowering emits for an accepted lane body read back to that body. -/
theorem readbackLane_lowerLaneBody {c : Code} {stmts : List MSLStmt}
    (hc : MapLaneBody c) (h : lowerLaneBody c = some stmts) : readbackLane stmts = some c := by
  induction hc generalizing stmts with
  | ret x =>
    simp only [lowerLaneBody] at h
    cases hx : mslVarName x with
    | none => rw [hx] at h; cases h
    | some nm =>
      rw [hx] at h
      cases h
      rw [readbackLane_store, parseVarName_mslVarName hx]
  | letOp dst s op x y k _ ih =>
    simp only [lowerLaneBody] at h
    cases hm : lowerScalarTy s with
    | none => rw [hm] at h; simp only [] at h; cases h
    | some mty =>
      cases hd : mslVarName dst with
      | none => rw [hm, hd] at h; simp only [] at h; cases h
      | some dstNm =>
        cases hxn : mslVarName x with
        | none => rw [hm, hd, hxn] at h; simp only [] at h; cases h
        | some xNm =>
          cases hyn : mslVarName y with
          | none => rw [hm, hd, hxn, hyn] at h; simp only [] at h; cases h
          | some yNm =>
            rw [hm, hd, hxn, hyn] at h
            simp only [] at h
            cases he : lowerPrimOp op s [.var xNm, .var yNm] with
            | none => rw [he] at h; simp only [] at h; cases h
            | some e =>
              cases hr : lowerLaneBody k with
              | none => rw [he, hr] at h; simp only [] at h; cases h
              | some rest =>
                rw [he, hr] at h
                simp only [] at h
                cases h
                rw [readbackLane_varDecl, readbackScalarTy_lowerScalarTy hm]
                simp only []
                rw [parseVarName_mslVarName hd]
                simp only []
                rw [readbackPrimOp_lowerPrimOp hxn hyn he]
                simp only []
                rw [ih hr]


/-! ### 1. The lowering round-trips on `map` kernels -/

theorem MSLBlock.toList_ofList (l : List MSLStmt) : (MSLBlock.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons st rest ih => simp [MSLBlock.ofList, MSLBlock.toList, ih]

/-- The kernel a lowered `map` loop produces reads back to that loop's lane body. -/
theorem mslLaneCode_lowerMapKernel {L : MapLoop} {k : MSLKernelDecl} {stmts : List MSLStmt}
    (hLower : lowerMapKernel L = some k) (hStmts : lowerLaneBody L.body = some stmts)
    (hBody : MapLaneBody L.body) :
    mslLaneCode k = some L.body := by
  unfold lowerMapKernel at hLower
  cases hP : L.params with
  | nil => rw [hP] at hLower; cases hLower
  | cons p ps =>
    cases ps with
    | cons _ _ => rw [hP] at hLower; cases hLower
    | nil =>
      rw [hP] at hLower
      simp only [] at hLower
      cases hn : mslVarName p.id with
      | none => rw [hn] at hLower; simp only [] at hLower; cases hLower
      | some pn =>
        cases hty : p.ty with
        | obj => rw [hn, hty] at hLower; simp only [] at hLower; cases hLower
        | unit => rw [hn, hty] at hLower; simp only [] at hLower; cases hLower
        | scalar s =>
          cases he : lowerScalarTy L.elem with
          | none => rw [hn, hty, he] at hLower; simp only [] at hLower; cases hLower
          | some mty =>
            rw [hn, hty, he] at hLower
            simp only [] at hLower
            split at hLower
            · rw [hStmts] at hLower
              simp only [] at hLower
              cases hLower
              simp only [mslLaneCode, MSLBlock.toList_ofList]
              exact readbackLane_lowerLaneBody hBody hStmts
            · cases hLower

/-- The kernel a lowered `map` loop produces reads back to `guard (tid < n) body
    unreachable`: the MSL `if (tid < n) { … }` predicate becomes an `LNIR0` `guard`. -/
theorem mslMapLaneCode_lowerMapKernel {L : MapLoop} {k : MSLKernelDecl} {stmts : List MSLStmt}
    (hLower : lowerMapKernel L = some k) (hStmts : lowerLaneBody L.body = some stmts)
    (hBody : MapLaneBody L.body) :
    mslMapLaneCode k =
      some (.guard (.wordUlt .i32 mslTidVar mslLenVar) L.body .unreachable) := by
  simp only [mslMapLaneCode, mslLaneCode_lowerMapKernel hLower hStmts hBody, Option.map_some]

/-! ### 2. `OmniEval` refinement of the lowered lane -/

/-- The Metal lane evaluator agrees with the source lane body: whatever `OmniEval` proves
    about an accepted lane body, `evalLaneCode` computes. -/
theorem evalLaneCode_of_omniEval {prog : ProgEnv} {env : VarEnv} {h : Heap} {c : Code}
    {r : Val} (hc : MapLaneBody c)
    (hEval : OmniEval prog env [] h c (fun r' h' => r' = r ∧ h' = h)) :
    evalLaneCode c env h = some r := by
  induction hc generalizing env r with
  | ret x =>
    cases hEval with
    | ret hx _ hQ =>
      obtain ⟨rfl, _⟩ := hQ
      simp [evalLaneCode, hx]
  | letOp dst s op x y k _ ih =>
    cases hEval with
    | letOp hArgs hOp hK =>
      simp [evalLaneCode, hArgs, hOp, ih hK]

/-- A lowered `map` kernel's lane computes exactly the function its source lane body
    computes: the Metal half of the `OmniEval` refinement. -/
theorem mslLaneVal_eq_of_laneBodyComputes {prog : ProgEnv} {L : MapLoop} {k : MSLKernelDecl}
    {stmts : List MSLStmt} {f : List Val → Option Val} {h : Heap} {args : List Val}
    (hLower : lowerMapKernel L = some k) (hStmts : lowerLaneBody L.body = some stmts)
    (hBody : MapLaneBody L.body)
    (hC : LaneBodyComputes prog L.params L.body f h [args]) :
    mslLaneVal k L.params args h = f args := by
  obtain ⟨r, env, hF, _, hBind, hEval⟩ := hC args (List.mem_singleton_self args)
  rw [hF]
  simp [mslLaneVal, laneValOf, mslLaneCode_lowerMapKernel hLower hStmts hBody, hBind,
    evalLaneCode_of_omniEval hBody hEval]

/-! ### 3. Gate 2: `RefinesOn` for the lowered `map` lane -/

/-- Admitted lane configurations: the kernel's `[[thread_position_in_grid]]` parameter and
    its `n` uniform are bound to `i32` words and the lane is predicated (`tid < n`). The
    lane parameters themselves are bound by the `OmniEval` premise. -/
def mapLaneAdmitted : List Addr → VarEnv → Heap → Prop :=
  fun _ env _ => ∃ t n,
    env.lookup? mslTidVar = some (.word .i32 t) ∧
    env.lookup? mslLenVar = some (.word .i32 n) ∧
    (ScalarTy.i32.clamp t).ult (ScalarTy.i32.clamp n) = true

theorem evalGuard_tid_lt {env : VarEnv} {h : Heap} {t n : BitVec 64}
    (ht : env.lookup? mslTidVar = some (.word .i32 t))
    (hn : env.lookup? mslLenVar = some (.word .i32 n))
    (hlt : (ScalarTy.i32.clamp t).ult (ScalarTy.i32.clamp n) = true) :
    evalGuard (.wordUlt .i32 mslTidVar mslLenVar) env h = some true := by
  simp [evalGuard, ht, hn, hlt, scalarTy_beq_self]

/-- The `LNIR0` lane code a lowered `map` kernel reads back to (`unreachable` when the
    kernel is not a lowered `map` kernel). -/
def mapLaneCodeOf (k : MSLKernelDecl) : Code := (mslMapLaneCode k).getD .unreachable

/-- **Gate 2.** Every observation of the source lane body of a lowered `map` loop is also an
    observation of the `LNIR0` code the Metal kernel reads back to, on every admitted lane
    configuration. -/
theorem metalMapLane_refines {prog : ProgEnv} {L : MapLoop} {k : MSLKernelDecl}
    {stmts : List MSLStmt} (hLower : lowerMapKernel L = some k)
    (hStmts : lowerLaneBody L.body = some stmts) (hBody : MapLaneBody L.body) :
    RefinesOn prog prog mapLaneAdmitted L.body (mapLaneCodeOf k) := by
  have hCode : mapLaneCodeOf k =
      .guard (.wordUlt .i32 mslTidVar mslLenVar) L.body .unreachable := by
    simp [mapLaneCodeOf, mslMapLaneCode_lowerMapKernel hLower hStmts hBody]
  intro roots env h Q hAdm _ hEval
  obtain ⟨t, n, ht, hn, hlt⟩ :
      ∃ t n, env.lookup? mslTidVar = some (.word .i32 t) ∧
        env.lookup? mslLenVar = some (.word .i32 n) ∧
        (ScalarTy.i32.clamp t).ult (ScalarTy.i32.clamp n) = true := hAdm
  rw [hCode]
  exact .guardTrue (evalGuard_tid_lt ht hn hlt) hEval


/-! ### 4. The two refuted mutants -/

/-- The Metal `map` lane candidate: lane `tid` of the lowered kernel `k` runs the kernel's
    read-back lane body on its arguments and writes output lane `tid`, predicated on
    `tid < n`. The `f` argument is ignored: the candidate is the kernel's own meaning, and
    `mslLaneVal_eq_of_laneBodyComputes` shows it agrees with every `f` the source body
    computes. -/
def metalMapLane (k : MSLKernelDecl) (params : List Param) :
    (List Val → Option Val) → MapLaunch → Nat → Heap → Option Heap :=
  fun _ L tid h => refLane .map (fun args => mslLaneVal k params args h) L tid h

/-- The same candidate with the kernel's `tid < n` predicate dropped. -/
def metalMapLaneOob (k : MSLKernelDecl) (params : List Param) :
    (List Val → Option Val) → MapLaunch → Nat → Heap → Option Heap :=
  fun _ L tid h =>
    refLane .map (fun args => laneValOf (mslLaneCodeNoGuard (dropTidGuard k)) params args h)
      { L with n := L.grid } tid h

/-- A concrete lowered `map` kernel: `x ↦ x + x` on `i32`. -/
def doubleLoop : MapLoop :=
  { name := "double", params := doubleParams, body := doubleBody, elem := .i32 }

def doubleKernel : MSLKernelDecl :=
  (lowerMapKernel doubleLoop).getD { name := "double", params := [], body := [] }

def doubleStmts : List MSLStmt := (lowerLaneBody doubleBody).getD []

theorem doubleLoop_lowers : lowerMapKernel doubleLoop = some doubleKernel := by decide

theorem doubleBody_lowers : lowerLaneBody doubleBody = some doubleStmts := by decide

theorem doubleBody_accepted : MapLaneBody doubleBody :=
  .letOp 1 .i32 (.add .i32) 0 0 (.ret 1) (MapLaneBody.ret 1)

theorem doubleLaneCode : mslLaneCode doubleKernel = some doubleBody := rfl

theorem doubleLaneCodeNoGuard :
    mslLaneCodeNoGuard (dropTidGuard doubleKernel) = some doubleBody := rfl

theorem doubleLaneVal_eq (args : List Val) (h : Heap) :
    mslLaneVal doubleKernel doubleParams args h = doubleFn args := by
  simp only [mslLaneVal, laneValOf, doubleLaneCode]
  cases args with
  | nil => simp [doubleParams, bindParamList, doubleFn]
  | cons v vs =>
    cases vs with
    | cons _ _ => simp [doubleParams, bindParamList, doubleFn]
    | nil =>
      cases v with
      | word ty a => cases ty <;> rfl
      | imm _ => rfl
      | ptr _ => rfl
      | unit => rfl

theorem doubleLaneValNoGuard_eq (args : List Val) (h : Heap) :
    laneValOf (mslLaneCodeNoGuard (dropTidGuard doubleKernel)) doubleParams args h =
      doubleFn args := by
  simp only [laneValOf, doubleLaneCodeNoGuard]
  cases args with
  | nil => simp [doubleParams, bindParamList, doubleFn]
  | cons v vs =>
    cases vs with
    | cons _ _ => simp [doubleParams, bindParamList, doubleFn]
    | nil =>
      cases v with
      | word ty a => cases ty <;> rfl
      | imm _ => rfl
      | ptr _ => rfl
      | unit => rfl

theorem metalMapLane_eq_refLane (f : List Val → Option Val) (L : MapLaunch) (tid : Nat)
    (h : Heap) :
    metalMapLane doubleKernel doubleParams f L tid h = refLane .map doubleFn L tid h := by
  simp only [metalMapLane, refLane, doubleLaneVal_eq]

theorem metalMapLaneOob_eq_mutant (f : List Val → Option Val) (L : MapLaunch) (tid : Nat)
    (h : Heap) :
    metalMapLaneOob doubleKernel doubleParams f L tid h =
      oobGridThreadMutant .map doubleFn L tid h := by
  simp only [metalMapLaneOob, oobGridThreadMutant, refLane, doubleLaneValNoGuard_eq]

theorem metalMapLaneOob_clobbersTail :
    runLanes (metalMapLaneOob doubleKernel doubleParams doubleFn mapLaunch) [0, 1, 2, 3]
      gpuHeap = some (afterOut [w32 2, w32 4, w32 6, w32 8]) := by
  have hEq : metalMapLaneOob doubleKernel doubleParams doubleFn mapLaunch =
      oobGridThreadMutant .map doubleFn mapLaunch := by
    funext tid h
    exact metalMapLaneOob_eq_mutant doubleFn mapLaunch tid h
  rw [hEq]
  decide

/-- **Mutant 2 (out-of-bounds lane).** Dropping the kernel's `tid < n` predicate breaks
    `gpuKernelContract`: the mutant clobbers the launch's tail lanes. -/
theorem metalMapLaneOob_not_contract :
    ¬ gpuKernelContract .map laneProg doubleParams doubleBody
        (metalMapLaneOob doubleKernel doubleParams) := by
  intro hC
  obtain ⟨h', hRun, _, outO, outO', _, hOut, hOut', _, _, hTail, _⟩ :=
    hC doubleFn gpuHeap mapLaunch [0, 1, 2, 3] gpuHeap_pre.1 gpuMap_allOrdersPosWitness.1
      (List.Perm.refl _)
  rw [metalMapLaneOob_clobbersTail] at hRun
  cases hRun
  rw [show gpuHeap.lookup? mapLaunch.outAddr = some (outCell [w32 0, w32 0, w32 9, w32 9]) by
    decide] at hOut
  cases hOut
  rw [show (afterOut [w32 2, w32 4, w32 6, w32 8]).lookup? mapLaunch.outAddr =
      some (outCell [w32 2, w32 4, w32 6, w32 8]) by decide] at hOut'
  cases hOut'
  have hT := hTail 2 (by decide)
  revert hT
  decide

/-! ### 5. The barrier mutant -/

/-- A concrete lowered staged-stencil kernel. -/
def stagedStencil : StagedStencil := { name := "stencil", elem := .i32 }

def stagedKernel : MSLKernelDecl :=
  (lowerStagedStencilKernel stagedStencil).getD { name := "stencil", params := [], body := [] }

theorem stagedStencil_lowers : lowerStagedStencilKernel stagedStencil = some stagedKernel := by
  decide

/-- The scratch trace a staged-stencil kernel issues: lane `t` stores slot `t` in epoch `0`,
    then loads its neighbour's slot in the epoch after the kernel's barriers. -/
def mslScratchTrace (k : MSLKernelDecl) (lanes : Nat) : List SharedAccess :=
  (List.range lanes).map (fun t => ⟨t, 0, t, true⟩) ++
  (List.range lanes).map (fun t =>
    ⟨t, mslBarrierCount k, if t + 1 < lanes then t + 1 else t, false⟩)

theorem mslScratchTrace_eq (k : MSLKernelDecl) (b : Nat) (hb : mslBarrierCount k = b)
    (lanes : Nat) :
    mslScratchTrace k lanes =
      (List.range lanes).map (fun t => ⟨t, 0, t, true⟩) ++
      (List.range lanes).map (fun t => ⟨t, b, if t + 1 < lanes then t + 1 else t, false⟩) := by
  simp only [mslScratchTrace, hb]

/-- The lowered staged-stencil kernel's scratch trace satisfies `barrierEpochContract`. -/
theorem stagedStencil_barrierEpochContract :
    barrierEpochContract (mslScratchTrace stagedKernel) := by
  have hEq : mslScratchTrace stagedKernel = neighborExchange true := by
    funext lanes
    rw [mslScratchTrace_eq stagedKernel 1 (by decide) lanes]
    rfl
  rw [hEq]
  exact neighborExchange_barrier_contract

/-- **Mutant 1 (missing barrier).** Dropping the kernel's `threadgroup_barrier` breaks
    `barrierEpochContract`: lane `1`'s store and lane `0`'s load of slot `1` share an
    epoch. -/
theorem stagedStencilNoBarrier_not_contract :
    ¬ barrierEpochContract (mslScratchTrace (dropBarriers stagedKernel)) := by
  intro hC
  have hEq : mslScratchTrace (dropBarriers stagedKernel) = missingBarrierMutant := by
    funext lanes
    rw [mslScratchTrace_eq (dropBarriers stagedKernel) 0 (by decide) lanes]
    rfl
  rw [hEq] at hC
  exact missingBarrierMutant_not_contract hC

/-- Without the barrier, the interleaving `[store 0, load 0, store 1, load 1]` is a valid
    order of the mutant kernel's scratch accesses, and lane `0` loads slot `1` before lane
    `1` stores it: it reads the stale `.unit`, not `w32 1`. -/
theorem stagedStencilNoBarrier_readsStale :
    List.Perm [⟨0, 0, 0, true⟩, ⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 0, 1, false⟩]
      (mslScratchTrace (dropBarriers stagedKernel) 2) ∧
    runShared w32 [.unit, .unit]
        [⟨0, 0, 0, true⟩, ⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 0, 1, false⟩] =
      ([w32 0, w32 1], [(0, .unit), (1, w32 1)]) := by
  constructor <;> decide

/-! ### 6. Reachable positive traces -/

theorem metalMapLane_traces :
    runLanes (metalMapLane doubleKernel doubleParams doubleFn mapLaunch) [0, 1] gpuHeap =
      some (afterOut [w32 2, w32 4, w32 9, w32 9]) ∧
    runLanes (metalMapLane doubleKernel doubleParams doubleFn stencilLaunch) [0, 1, 2] gpuHeap =
      some (afterOut [w32 2, w32 4, w32 6, w32 9]) := by
  decide

end LeanNative.Metal
