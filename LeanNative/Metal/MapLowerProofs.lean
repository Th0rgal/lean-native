import LeanNative.Metal.Syntax
import LeanNative.Metal.Eval
import LeanNative.Semantics.Wave2Specs

/-!
# Wave 2 GPU lowering theorems — Metal half (`LeanNative.Metal.MapLowerProofs`)

Kernel-checked theorems for the `LNIR0 -> Metal 3.0` lowering of `map`-shaped loops:

1. the lowering round-trips (`readbackLane_lowerLaneBody`, `mslLaneCode_lowerMapKernel`);
2. the `OmniEval` lane refinement (`evalLaneCode_of_omniEval`, `mslLaneVal_eq_of_laneBodyComputes`);
3. the roadmap Gate 2 `RefinesOn` theorem (`metalMapLane_refines`);
4. the refuted mutants (`metalMapLaneOob_not_contract`, `stagedStencilNoBarrier_not_contract`,
   `rightKernel_not_loadsPublished`);
5. the staged left stencil on the real evaluator (`mslScratchTrace_stagedKernel`,
   `stagedStencil_barrierEpochContract`, `stagedKernel_run`, `stagedKernel_twoGroups_run`) and
   the reachable positive traces (`metalMapLane_traces`);
6. the printer correspondence (`mslTextBarrierCount_eq_of_clean`,
   `mslTextBarrierCount_stagedKernel`, `mslTextBarrierCount_dropBarriers_stagedKernel`).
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


/-! ### 0. Accepted lane bodies: typed SSA chains (B3, B6) -/

/-- The lane bodies `lowerMapKernel` accepts, given the variables `defined` so far: a
    straight-line chain of two-operand `letOp`s at the element type `elem` in SSA form — every
    operand and the returned variable are defined, and no `letOp` redefines a variable. -/
inductive MapLaneBodyWF (elem : ScalarTy) : List VarId → Code → Prop
  | ret {defined : List VarId} (x : VarId) (hx : x ∈ defined) :
      MapLaneBodyWF elem defined (.ret x)
  | letOp {defined : List VarId} (dst : VarId) (op : PrimOp) (x y : VarId) (k : Code)
      (hx : x ∈ defined) (hy : y ∈ defined) (hdst : dst ∉ defined)
      (hk : MapLaneBodyWF elem (dst :: defined) k) :
      MapLaneBodyWF elem defined (.letOp dst (.scalar elem) op [x, y] k)

/-- `laneBodyWF` decides `MapLaneBodyWF` (soundness). -/
theorem laneBodyWF_sound {elem : ScalarTy} {defined : List VarId} {c : Code}
    (h : laneBodyWF elem defined c = true) : MapLaneBodyWF elem defined c := by
  fun_induction laneBodyWF elem defined c with
  | case1 defined x => exact .ret x (by simpa using h)
  | case2 defined dst s op x y k ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem] at h
    obtain ⟨⟨⟨⟨rfl, hx⟩, hy⟩, hd⟩, hk⟩ := h
    exact .letOp dst op x y k (by simpa using hx) (by simpa using hy) (by simpa using hd) (ih hk)
  | case3 => simp at h

/-- `laneBodyWF` decides `MapLaneBodyWF` (completeness). -/
theorem laneBodyWF_complete {elem : ScalarTy} {defined : List VarId} {c : Code}
    (h : MapLaneBodyWF elem defined c) : laneBodyWF elem defined c = true := by
  induction h with
  | ret x hx => simpa [laneBodyWF] using hx
  | letOp dst op x y k hx hy hd _ ih => simp [laneBodyWF, hx, hy, hd, ih]

/-- An accepted lane body has the structural shape `lowerLaneBody` handles. -/
theorem MapLaneBodyWF.structural {elem : ScalarTy} {defined : List VarId} {c : Code}
    (h : MapLaneBodyWF elem defined c) : MapLaneBody c := by
  induction h with
  | ret x _ => exact .ret x
  | letOp dst op x y k _ _ _ _ ih => exact .letOp dst elem op x y k ih

/-! ### 1. The lowering round-trips on `map` kernels -/

theorem MSLBlock.toList_ofList (l : List MSLStmt) : (MSLBlock.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons st rest ih => simp [MSLBlock.ofList, MSLBlock.toList, ih]

/-- **Exact characterization of the `map` lowering.** `lowerMapKernel` succeeds exactly on a
    single element-typed parameter, an `MapLaneBodyWF` lane body (typed SSA chain, B3/B6) that
    `lowerLaneBody` lowers, a non-`i1` element type and a `v0` … `v63` parameter; and the kernel
    is then exactly the guarded lane with the `in[tid]` load inside the guard (B4). -/
theorem lowerMapKernel_spec {L : MapLoop} {k : MSLKernelDecl} :
    lowerMapKernel L = some k ↔
      ∃ p stmts mty pn, L.params = [p] ∧ p.ty = .scalar L.elem ∧
        MapLaneBodyWF L.elem [p.id] L.body ∧ lowerLaneBody L.body = some stmts ∧
        lowerScalarTy L.elem = some mty ∧ mslVarName p.id = some pn ∧
        k = { name := L.name, params := mapKernelParams mty, sharedDecls := []
              body := [ .ifElse (.lt (.var "tid") (.var "n"))
                          (.ofList (.varDecl mty pn (.index "in" (.var "tid")) :: stmts)) .nil ] } := by
  constructor
  · intro h
    unfold lowerMapKernel at h
    split at h
    · rename_i p hP
      split at h
      · rename_i pn s mty hn hty he
        split at h
        · rename_i hc
          obtain ⟨rfl, hwf⟩ := hc
          split at h
          · rename_i stmts hs
            cases h
            exact ⟨p, stmts, mty, pn, hP, hty, laneBodyWF_sound hwf, hs, he, hn, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨p, stmts, mty, pn, hP, hty, hwf, hs, he, hn, rfl⟩
    simp [lowerMapKernel, hP, hty, hn, he, laneBodyWF_complete hwf, hs]

/-- Every lowered `map` kernel comes from an accepted, lowerable lane body. -/
theorem lowerMapKernel_wf {L : MapLoop} {k : MSLKernelDecl} (h : lowerMapKernel L = some k) :
    ∃ p stmts, L.params = [p] ∧ MapLaneBodyWF L.elem [p.id] L.body ∧
      lowerLaneBody L.body = some stmts := by
  obtain ⟨p, stmts, _, _, hP, _, hwf, hs, _⟩ := lowerMapKernel_spec.mp h
  exact ⟨p, stmts, hP, hwf, hs⟩

/-- The kernel a lowered `map` loop produces reads back to that loop's lane body. -/
theorem mslLaneCode_lowerMapKernel {L : MapLoop} {k : MSLKernelDecl}
    (hLower : lowerMapKernel L = some k) :
    mslLaneCode k = some L.body := by
  obtain ⟨p, stmts, mty, pn, _, _, hwf, hs, _, _, rfl⟩ := lowerMapKernel_spec.mp hLower
  simp only [mslLaneCode, MSLBlock.toList_ofList]
  exact readbackLane_lowerLaneBody hwf.structural hs

/-- The kernel a lowered `map` loop produces reads back to `guard (tid < n) body
    unreachable`: the MSL `if (tid < n) { … }` predicate becomes an `LNIR0` `guard`. -/
theorem mslMapLaneCode_lowerMapKernel {L : MapLoop} {k : MSLKernelDecl}
    (hLower : lowerMapKernel L = some k) :
    mslMapLaneCode k =
      some (.guard (.wordUlt .i32 mslTidVar mslLenVar) L.body .unreachable) := by
  simp only [mslMapLaneCode, mslLaneCode_lowerMapKernel hLower, Option.map_some]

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
    {f : List Val → Option Val} {h : Heap} {args : List Val}
    (hLower : lowerMapKernel L = some k)
    (hC : LaneBodyComputes prog L.params L.body f h [args]) :
    mslLaneVal k L.params args h = f args := by
  obtain ⟨p, _, _, hwf, _⟩ := lowerMapKernel_wf hLower
  obtain ⟨r, env, hF, _, hBind, hEval⟩ := hC args (List.mem_singleton_self args)
  rw [hF]
  simp [mslLaneVal, laneValOf, mslLaneCode_lowerMapKernel hLower, hBind,
    evalLaneCode_of_omniEval hwf.structural hEval]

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
    (hLower : lowerMapKernel L = some k) :
    RefinesOn prog prog mapLaneAdmitted L.body (mapLaneCodeOf k) := by
  have hCode : mapLaneCodeOf k =
      .guard (.wordUlt .i32 mslTidVar mslLenVar) L.body .unreachable := by
    simp [mapLaneCodeOf, mslMapLaneCode_lowerMapKernel hLower]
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
  { name := "ln_double", params := doubleParams, body := doubleBody, elem := .i32 }

def doubleKernel : MSLKernelDecl :=
  (lowerMapKernel doubleLoop).getD { name := "ln_double", params := [], body := [] }

def doubleStmts : List MSLStmt := (lowerLaneBody doubleBody).getD []

theorem doubleLoop_lowers : lowerMapKernel doubleLoop = some doubleKernel := by decide

/-- `x ↦ x + x` on `i1`: the same shape as `doubleLoop` with an `i1` element type. -/
def i1Loop : MapLoop :=
  { name := "ln_double_i1", params := [{ id := 0, ty := .scalar .i1 }]
    body := .letOp 1 (.scalar .i1) (.add .i1) [0, 0] (.ret 1), elem := .i1 }

/-- **`.i1` rejected.** An `i1` map is not lowered (MSL `bool` arithmetic saturates). -/
theorem i1Loop_rejected : lowerMapKernel i1Loop = none := by decide

/-- **`.i1` rejected in a lane body.** An `i1` `letOp` inside an otherwise `i32` lane body is
    not lowered. -/
theorem lowerLaneBody_i1_rejected (dst x y : VarId) (op : PrimOp) (k : Code) :
    lowerLaneBody (.letOp dst (.scalar .i1) op [x, y] k) = none := by
  simp [lowerLaneBody, lowerScalarTy]

/-! ### B6: every `letOp` result has the element type

`lowerLaneBody` accepts each `letOp` at its own scalar type, and the MSL lane declares the
result at that width; the MSL evaluator's `varDecl` masks the stored value to it. A mixed-width
body is stuck in `LNIR0` (`evalPrimOp` requires operands of the op's type), but its MSL lane
silently truncates and returns a value. `laneBodyWF` rejects it. -/

/-- An `i32` map whose lane body narrows through an `i8` intermediate. -/
def mixedBody : Code :=
  .letOp 1 (.scalar .i8) (.add .i8) [0, 0] (.letOp 2 (.scalar .i32) (.add .i32) [1, 1] (.ret 2))

def mixedLoop : MapLoop :=
  { name := "ln_mixed", params := [{ id := 0, ty := .scalar .i32 }], body := mixedBody
    elem := .i32 }

/-- **B6 fixed.** The mixed-width map is not lowered. -/
theorem mixedLoop_rejected : lowerMapKernel mixedLoop = none := by decide

/-- A `letOp` whose result type differs from the element type is rejected. -/
theorem laneBodyWF_letOp_ne {elem s : ScalarTy} (hs : s ≠ elem) (defined : List VarId)
    (dst : VarId) (op : PrimOp) (x y : VarId) (k : Code) :
    laneBodyWF elem defined (.letOp dst (.scalar s) op [x, y] k) = false := by
  simp [laneBodyWF, hs]

/-- The source lane is stuck on `in = 100`: `.add .i8` does not accept an `i32` operand. -/
theorem mixedBody_source_stuck (h : Heap) :
    laneValOf (some mixedBody) mixedLoop.params [.word .i32 100#64] h = none := by
  rfl

/-- The kernel the pre-fix lowering (no `laneBodyWF` check) emitted for `mixedLoop`. -/
def mixedKernelUnchecked : MSLKernelDecl :=
  { name := "ln_mixed", params := mapKernelParams .uint, sharedDecls := []
    body := [ .ifElse (.lt (.var "tid") (.var "n"))
                (.ofList (.varDecl .uint "v0" (.index "in" (.var "tid")) ::
                  (lowerLaneBody mixedBody).getD [])) .nil ] }

/-- The pre-fix lowering did accept `mixedBody` statement by statement. -/
theorem mixedBody_lowerLaneBody_accepted : (lowerLaneBody mixedBody).isSome = true := by decide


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

/-! ## B4: the `in[tid]` load is guarded (real MSL evaluator)

The lowered kernel performs its `in[tid]` load inside `if (tid < n)`. These runs use the
operational Metal semantics (`initGroupState` + `runGroup`) with an `in` buffer holding exactly
`n = 2` elements and a 4-lane threadgroup. -/

/-- The pre-fix kernel shape: the `in[tid]` load hoisted above the `tid < n` guard. -/
def hoistLoad (k : MSLKernelDecl) : MSLKernelDecl :=
  match k.body with
  | [.ifElse c blk .nil] =>
    match blk.toList with
    | load :: rest => { k with body := [load, .ifElse c (.ofList rest) .nil] }
    | _ => k
  | _ => k

/-- One threadgroup of 4 lanes; `in` (buffer 0) holds exactly `n = 2` words, `out` (buffer 1)
    holds 4 sentinel words, `n` (buffer 2) is `2`. -/
def guardedLoadGroup (k : MSLKernelDecl) : MSLGroupState :=
  initGroupState k { x := 4 } { x := 4 } { x := 0 }
    [ (0, ByteMemory.ofU32Words [1#32, 2#32])
    , (1, ByteMemory.ofU32Words [9#32, 9#32, 9#32, 9#32]) ]
    [ (2, ByteMemory.ofU32Words [2#32]) ]

/-- The `out` buffer of a finished threadgroup, or the failing outcome. -/
def outBufferOf : MSLOutcome MSLGroupState → MSLOutcome (Option ByteMemory)
  | .ok g => .ok (g.deviceBuffers.lookup 1)
  | .outOfBoundsLoad s b i => .outOfBoundsLoad s b i
  | _ => .fuelExhausted

/-- **B4 fixed.** With `in` sized exactly `n`, the lowered kernel runs to completion: lanes
    `0, 1` store `2 * in[tid]`, lanes `2, 3` leave the sentinel untouched. -/
theorem doubleKernel_guardedLoad_run :
    outBufferOf (runGroup 64 (guardedLoadGroup doubleKernel)) =
      .ok (some (ByteMemory.ofU32Words [2#32, 4#32, 9#32, 9#32])) := by
  decide +kernel

/-- **B4 mutant refuted.** Hoisting the load above the guard reads `in[2]` past the end of the
    `n`-element buffer. -/
theorem hoistLoad_doubleKernel_outOfBounds :
    runGroup 64 (guardedLoadGroup (hoistLoad doubleKernel)) = .outOfBoundsLoad .device 0 2 := by
  decide

/-! ### B3: lane bodies are in SSA form

Each `letOp` becomes an MSL declaration `uint vN = …;`. MSL rejects a redeclaration in the same
scope and a use before declaration, so a non-SSA lane body lowered to MSL that does not compile.
`laneBodyWF` rejects every such body. -/

/-- An `i32` map with lane body `body` and the `doubleLoop` parameter `v0`. -/
def ssaLoop (body : Code) : MapLoop :=
  { name := "ln_ssa", params := doubleParams, body, elem := .i32 }

/-- The result redefines the lane parameter: `uint v0 = v0 + v0;`. -/
def reusedParamBody : Code := .letOp 0 (.scalar .i32) (.add .i32) [0, 0] (.ret 0)

/-- Two results share one variable: `uint v1 = …; uint v1 = …;`. -/
def dupDstBody : Code :=
  .letOp 1 (.scalar .i32) (.add .i32) [0, 0] (.letOp 1 (.scalar .i32) (.add .i32) [1, 1] (.ret 1))

/-- An operand is used before it is defined: `uint v1 = v0 + v2;`. -/
def useBeforeDefBody : Code := .letOp 1 (.scalar .i32) (.add .i32) [0, 2] (.ret 1)

/-- The returned variable is never defined: `out[tid] = v2;`. -/
def retUndefBody : Code := .letOp 1 (.scalar .i32) (.add .i32) [0, 0] (.ret 2)

/-- The statement-level lowering alone accepted the non-SSA bodies. -/
theorem nonSSA_lowerLaneBody_accepted :
    (lowerLaneBody reusedParamBody).isSome = true ∧ (lowerLaneBody dupDstBody).isSome = true ∧
      (lowerLaneBody useBeforeDefBody).isSome = true ∧
      (lowerLaneBody retUndefBody).isSome = true := by decide

/-- **B3 fixed.** None of the non-SSA bodies is lowered. -/
theorem reusedParam_rejected : lowerMapKernel (ssaLoop reusedParamBody) = none := by decide
theorem dupDst_rejected : lowerMapKernel (ssaLoop dupDstBody) = none := by decide
theorem useBeforeDef_rejected : lowerMapKernel (ssaLoop useBeforeDefBody) = none := by decide
theorem retUndef_rejected : lowerMapKernel (ssaLoop retUndefBody) = none := by decide

/-- A lane body that redefines an already defined variable is rejected. -/
theorem laneBodyWF_redef {elem : ScalarTy} {defined : List VarId} {dst : VarId}
    (hd : dst ∈ defined) (op : PrimOp) (x y : VarId) (k : Code) :
    laneBodyWF elem defined (.letOp dst (.scalar elem) op [x, y] k) = false := by
  simp [laneBodyWF, hd]

/-- A lane body that reads an undefined operand is rejected. -/
theorem laneBodyWF_undef {elem : ScalarTy} {defined : List VarId} {x : VarId}
    (hx : x ∉ defined) (dst : VarId) (op : PrimOp) (y : VarId) (k : Code) :
    laneBodyWF elem defined (.letOp dst (.scalar elem) op [x, y] k) = false ∧
      laneBodyWF elem defined (.letOp dst (.scalar elem) op [y, x] k) = false ∧
      laneBodyWF elem defined (.ret x) = false := by
  simp [laneBodyWF, hx]

/-- The kernel the pre-fix lowering emitted for an `i32` map with lane body `body`. -/
def ssaKernelUnchecked (body : Code) : MSLKernelDecl :=
  { name := "ln_ssa", params := mapKernelParams .uint, sharedDecls := []
    body := [ .ifElse (.lt (.var "tid") (.var "n"))
                (.ofList (.varDecl .uint "v0" (.index "in" (.var "tid")) ::
                  (lowerLaneBody body).getD [])) .nil ] }

/-- **B3 mutant (use before def).** On the real MSL evaluator the pre-fix kernel for
    `useBeforeDefBody` fails with `unboundIdentifier "v2"`. (A redeclaration is not an
    evaluator error: `varDecl` rebinds, which is more permissive than MSL, where it is a
    compile error; `dupDst_rejected` rejects it statically.) -/
theorem useBeforeDefUnchecked_unbound :
    runGroup 64 (initGroupState (ssaKernelUnchecked useBeforeDefBody) { x := 1 } { x := 1 }
      { x := 0 } [(0, ByteMemory.ofU32Words [5#32]), (1, ByteMemory.ofU32Words [0#32])]
      [(2, ByteMemory.ofU32Words [1#32])]) = .unboundIdentifier "v2" := by
  decide

/-- **B6 mutant.** On the real MSL evaluator the unchecked kernel stores `v1 = 200` as a
    `uchar`, then computes `v1 + v1` at `uchar` width (both operands are `uchar`) and stores
    `144 = 400 mod 256`, where the source lane has no value (`mixedBody_source_stuck`). -/
theorem mixedKernelUnchecked_truncates :
    outBufferOf (runGroup 64 (initGroupState mixedKernelUnchecked { x := 1 } { x := 1 } { x := 0 }
      [(0, ByteMemory.ofU32Words [100#32]), (1, ByteMemory.ofU32Words [0#32])]
      [(2, ByteMemory.ofU32Words [1#32])])) =
      .ok (some (ByteMemory.ofU32Words [144#32])) := by
  decide +kernel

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

/-! ### 5. The staged left stencil and its barrier (B7)

`lowerStagedStencilKernel` emits a genuine `Stencil.left` kernel. Its scratch trace is not
assumed: `mslScratchTrace` runs the real kernel lane by lane through `execNonBarrierStmt`,
advances the epoch at each uniform `threadgroup_barrier`, and keeps the accesses to the
`threadgroup` array `scratch` (lane = `thread_position_in_threadgroup`). -/

/-- A concrete lowered staged-stencil kernel. -/
def stagedStencil : StagedStencil := { name := "stencil", elem := .i32 }

def stagedKernel : MSLKernelDecl :=
  (lowerStagedStencilKernel stagedStencil).getD { name := "stencil", params := [], body := [] }

theorem stagedStencil_lowers : lowerStagedStencilKernel stagedStencil = some stagedKernel := by
  decide

/-- The pre-fix right-neighbour kernel, kept as the B7 mutant. -/
def rightKernel : MSLKernelDecl :=
  (rightStencilKernel stagedStencil).getD { name := "stencil", params := [], body := [] }

/-- `i1` stencils are rejected (`lowerScalarTy .i1 = none`). -/
theorem lowerStagedStencilKernel_i1 (name : String) :
    lowerStagedStencilKernel { name, elem := .i1 } = none := rfl

/-- Run one lane through `execNonBarrierStmt` until it halts or parks on a barrier,
    collecting the accesses each statement records. -/
def laneScratchSteps : Nat → MSLGroupState → MSLThreadState → List MSLAccess →
    Option (MSLThreadState × MSLGroupState × List MSLAccess)
  | 0, _, _, _ => none
  | f + 1, g, th, acc =>
    match th.stmts with
    | [] => some (th, g, acc)
    | .threadgroupBarrier :: _ => some (th, g, acc)
    | stmt :: rest =>
      match execNonBarrierStmt { g with epochLog := [] } th stmt rest with
      | .ok (th', g') => laneScratchSteps f g' th' (acc ++ g'.epochLog.reverse)
      | _ => none

/-- Run every lane of the group through one barrier phase, in lane order. -/
def phaseScratchRun (g : MSLGroupState) : List MSLThreadState →
    Option (List MSLThreadState × MSLGroupState × List MSLAccess)
  | [] => some ([], g, [])
  | th :: rest =>
    match laneScratchSteps 32 g th [] with
    | some (th', g', l) =>
      match phaseScratchRun g' rest with
      | some (ths, g'', l') => some (th' :: ths, g'', l ++ l')
      | none => none
    | none => none

/-- The `scratch` accesses of an access log, tagged with barrier epoch `epoch`. -/
def scratchAccesses (epoch : Nat) (log : List MSLAccess) : List SharedAccess :=
  log.filterMap fun a =>
    if a.target = .threadgroupArr "scratch" then
      some { tid := a.tid.x, epoch, slot := a.addr / a.width, write := a.isWrite }
    else none

/-- Run a group phase by phase; every uniform barrier starts a new epoch. -/
def groupScratchTrace : Nat → Nat → MSLGroupState → Option (List SharedAccess)
  | 0, _, _ => none
  | f + 1, epoch, g =>
    match phaseScratchRun g g.threads with
    | some (ths, g', log) =>
      if ths.all (·.stmts.isEmpty) then some (scratchAccesses epoch log)
      else if ths.all threadAtBarrier then
        (scratchAccesses epoch log ++ ·) <$>
          groupScratchTrace f (epoch + 1)
            { g' with threads := ths.map advanceBarrierThread, epochLog := [] }
      else none
    | none => none

/-- One threadgroup of `lanes` lanes over `n` elements; `in` has exactly `n` elements
    (one when `n = 0`), `in[i] = i + 1`, and `out` holds the sentinel `9`. -/
def stencilGroup (k : MSLKernelDecl) (n lanes : Nat) : MSLGroupState :=
  initGroupState k { x := lanes } { x := lanes } { x := 0 }
    [ (0, ByteMemory.ofU32Words ((List.range (max n 1)).map fun i => BitVec.ofNat 32 (i + 1)))
    , (1, ByteMemory.ofU32Words (List.replicate lanes 9#32)) ]
    [ (2, ByteMemory.ofU32Words [BitVec.ofNat 32 n]) ]

/-- The scratch trace kernel `k` issues on one threadgroup of `lanes` lanes over `n`
    elements, derived by running the kernel (`[]` if the run does not finish). -/
def mslScratchTrace (k : MSLKernelDecl) (n lanes : Nat) : List SharedAccess :=
  (groupScratchTrace 4 0 (stencilGroup k n lanes)).getD []

/-- Left exchange over `m` active lanes: lane `t` stores slot `t` in epoch `0`; in epoch `1`
    lane `0` loads its own slot and lane `t ≥ 1` loads slot `t - 1` and then slot `t`. -/
def leftExchange (m : Nat) : List SharedAccess :=
  (List.range m).map (fun t => ⟨t, 0, t, true⟩) ++
  (List.range m).flatMap (fun t =>
    if t = 0 then [⟨0, 1, 0, false⟩] else [⟨t, 1, t - 1, false⟩, ⟨t, 1, t, false⟩])

/-- **Derived trace.** For every `n, lanes ≤ 8` the real kernel's scratch trace is the left
    exchange over its `min n lanes` active lanes. (Checked by kernel evaluation over that
    range; the equality for unbounded `n` and `lanes` is not proved.) -/
theorem mslScratchTrace_stagedKernel :
    ∀ n < 9, ∀ lanes < 9, mslScratchTrace stagedKernel n lanes = leftExchange (min n lanes) := by
  decide +kernel

theorem mem_leftExchange {m tid epoch slot : Nat} {write : Bool}
    (h : (⟨tid, epoch, slot, write⟩ : SharedAccess) ∈ leftExchange m) :
    (write = true ∧ epoch = 0 ∧ tid < m ∧ slot = tid) ∨
      (write = false ∧ epoch = 1 ∧ tid < m ∧ (slot = tid ∨ slot + 1 = tid)) := by
  simp only [leftExchange, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at h
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · simp only [SharedAccess.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, ht, rfl⟩
  · split at h
    · subst t
      simp only [List.mem_singleton, SharedAccess.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, rfl, ht, Or.inl rfl⟩
    · simp only [List.mem_cons, SharedAccess.mk.injEq, List.not_mem_nil,
        or_false] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, ht, Or.inr (by omega)⟩
      · exact Or.inr ⟨rfl, rfl, ht, Or.inl rfl⟩

/-- The left exchange separates every pair of conflicting accesses by the barrier. -/
theorem leftExchange_barrierEpochContract (n : Nat) :
    barrierEpochContract (fun lanes => leftExchange (min n lanes)) := by
  intro lanes ⟨t1, e1, s1, w1⟩ ha ⟨t2, e2, s2, w2⟩ hb ⟨hTid, hSlot, hW⟩
  simp only at hTid hSlot hW ⊢
  rcases mem_leftExchange ha with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, _⟩ <;>
    rcases mem_leftExchange hb with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, _⟩
  · exact absurd hSlot hTid
  · decide
  · decide
  · simp at hW

/-- Every scratch load reads a slot some lane stored in an earlier epoch. -/
def LoadsPublished (σ : List SharedAccess) : Prop :=
  ∀ a ∈ σ, a.write = false → ∃ b ∈ σ, b.write = true ∧ b.slot = a.slot ∧ b.epoch < a.epoch

theorem leftExchange_loadsPublished (m : Nat) : LoadsPublished (leftExchange m) := by
  intro ⟨t, e, s, w⟩ ha hw
  simp only at hw
  rcases mem_leftExchange ha with ⟨rfl, _⟩ | ⟨_, rfl, ht, hs⟩
  · simp at hw
  · refine ⟨⟨s, 0, s, true⟩, ?_, rfl, rfl, Nat.zero_lt_one⟩
    simp only [leftExchange, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨s, by omega, rfl⟩

/-- **B7 fixed.** On every derived trace (`n, lanes ≤ 8`) conflicting scratch accesses lie
    in different barrier epochs and every scratch load reads a slot stored before the
    barrier. -/
theorem stagedStencil_barrierEpochContract :
    ∀ n < 9, ∀ lanes < 9,
      (∀ a ∈ mslScratchTrace stagedKernel n lanes, ∀ b ∈ mslScratchTrace stagedKernel n lanes,
        Conflict a b → a.epoch ≠ b.epoch) ∧
      LoadsPublished (mslScratchTrace stagedKernel n lanes) := by
  intro n hn lanes hl
  rw [mslScratchTrace_stagedKernel n hn lanes hl]
  exact ⟨leftExchange_barrierEpochContract n lanes, leftExchange_loadsPublished _⟩

/-- **Missing-barrier mutant.** Without the barrier every access is in epoch `0`; lane `0`'s
    store of slot `0` and lane `1`'s load of it share that epoch. -/
theorem stagedStencilNoBarrier_not_contract :
    ¬ barrierEpochContract (mslScratchTrace (dropBarriers stagedKernel) 2) := by
  intro hC
  exact hC 2 ⟨0, 0, 0, true⟩ (by decide +kernel) ⟨1, 0, 0, false⟩ (by decide +kernel)
    ⟨by decide, rfl, Or.inl rfl⟩ rfl

/-- On the real evaluator the missing-barrier mutant traps with a `threadgroup` data race. -/
theorem stagedStencilNoBarrier_dataRace :
    runGroup 64 (stencilGroup (dropBarriers stagedKernel) 2 2) = .dataRace .threadgroup 0 := by
  decide +kernel

/-- **Right-neighbour mutant.** With `n = 3` on four lanes the pre-fix kernel's lane `2`
    loads scratch slot `3`, which no lane stores. -/
theorem rightKernel_not_loadsPublished :
    ¬ LoadsPublished (mslScratchTrace rightKernel 3 4) := by
  unfold LoadsPublished
  decide +kernel

/-- **B7 fixed, end to end.** One threadgroup of four lanes over `n = 3`, `in = [1, 2, 3]`
    (exactly `n` elements): `out = [1+1, 1+2, 2+3, 9]` — the frozen `Stencil.left` result
    (`gpuStencil_allOrdersPosWitness`). -/
theorem stagedKernel_run :
    outBufferOf (runGroup 64 (stencilGroup stagedKernel 3 4)) =
      .ok (some (ByteMemory.ofU32Words [2#32, 3#32, 5#32, 9#32])) := by
  decide +kernel

/-- The right-neighbour mutant stores `[3, 5, 3, 9]` on the same launch. -/
theorem rightKernel_run :
    outBufferOf (runGroup 64 (stencilGroup rightKernel 3 4)) =
      .ok (some (ByteMemory.ofU32Words [3#32, 5#32, 3#32, 9#32])) := by
  decide +kernel

/-- Threadgroup `gid` of two lanes over `n = 4`, `in = [1, 2, 3, 4]`; `out` starts at `9`. -/
def pairedGroupLaunch (k : MSLKernelDecl) (gid : Nat) (out : List (BitVec 32)) : MSLGroupState :=
  initGroupState k { x := 4 } { x := 2 } { x := gid }
    [ (0, ByteMemory.ofU32Words [1#32, 2#32, 3#32, 4#32]), (1, ByteMemory.ofU32Words out) ]
    [ (2, ByteMemory.ofU32Words [4#32]) ]

/-- **Across threadgroups.** Two groups of two lanes over `n = 4`: group `0` stores
    `[2, 3]`, then group `1`'s first lane reads `in[1]` from device memory (its left
    neighbour lives in group `0`) and the out buffer is `[2, 3, 5, 7]`. -/
theorem stagedKernel_twoGroups_run :
    outBufferOf (runGroup 64 (pairedGroupLaunch stagedKernel 0 [9#32, 9#32, 9#32, 9#32])) =
        .ok (some (ByteMemory.ofU32Words [2#32, 3#32, 9#32, 9#32])) ∧
    outBufferOf (runGroup 64 (pairedGroupLaunch stagedKernel 1 [2#32, 3#32, 9#32, 9#32])) =
        .ok (some (ByteMemory.ofU32Words [2#32, 3#32, 5#32, 7#32])) := by
  constructor <;> decide +kernel

/-! ### 6. Reachable positive traces -/

theorem metalMapLane_traces :
    runLanes (metalMapLane doubleKernel doubleParams doubleFn mapLaunch) [0, 1] gpuHeap =
      some (afterOut [w32 2, w32 4, w32 9, w32 9]) ∧
    runLanes (metalMapLane doubleKernel doubleParams doubleFn stencilLaunch) [0, 1, 2] gpuHeap =
      some (afterOut [w32 2, w32 4, w32 6, w32 9]) := by
  decide


/-! ### 7. Printer correspondence: emitted MSL text vs. the barrier counter -/

/-- The MSL token `threadgroup_barrier`, as a character list. -/
def barrierToken : List Char := "_barrier".toList

/-- Tail-recursive prefix test: does `cs` start with `pat`? -/
def startsWithPat : List Char → List Char → Bool → Bool
  | [], _, acc => acc
  | _ :: _, [], _ => false
  | p :: ps, c :: cs', acc => startsWithPat ps cs' (acc && p == c)

/-- Tail-recursive occurrence counter: occurrences of `pat` in `cs`, scanning every position
    (overlapping occurrences count). -/
def countOccAux (pat : List Char) : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => countOccAux pat cs (acc + if startsWithPat pat (c :: cs) true then 1 else 0)

/-- Occurrences of `pat` in `cs`. -/
def countOcc (pat cs : List Char) : Nat := countOccAux pat cs 0

/-- No occurrence of `pat` can start inside `cs` and run past its end: no suffix of `cs` of
    length `j` (`1 ≤ j ≤ |cs|`, `j < |pat|`) is the `j`-prefix of `pat`. -/
def noStraddleAux (pat cs : List Char) : Nat → Bool
  | 0 => true
  | k + 1 => (!decide (cs.drop (cs.length - (k + 1)) = pat.take (k + 1))) && noStraddleAux pat cs k

/-- No occurrence of `pat` straddles the junction after `cs`. -/
def noStraddle (pat cs : List Char) : Bool :=
  noStraddleAux pat cs (min cs.length (pat.length - 1))

/-- `cs` is `pat`-free: it contains no occurrence of `pat`, and no occurrence can straddle a
    junction after it.  This is the invariant that makes occurrence counting additive over
    `++`. -/
def occFree (pat cs : List Char) : Bool :=
  decide (countOcc pat cs = 0) && noStraddle pat cs

/-- `occFree` on a `String`. -/
def occFreeS (pat : List Char) (s : String) : Bool := occFree pat s.toList

/-- Occurrences of the barrier token in a rendered string. -/
def barrierOccs (s : String) : Nat := countOcc barrierToken s.toList

theorem char_beq_comm (x y : Char) : (x == y) = (y == x) := by
  cases h1 : (x == y) <;> cases h2 : (y == x)
  · rfl
  · exfalso; rw [beq_iff_eq] at h2; exact absurd h2.symm (by simpa [beq_iff_eq] using h1)
  · exfalso; rw [beq_iff_eq] at h1; exact absurd h1.symm (by simpa [beq_iff_eq] using h2)
  · rfl

theorem startsWithPat_acc (pat cs : List Char) (b : Bool) :
    startsWithPat pat cs b = (b && startsWithPat pat cs true) := by
  induction pat generalizing cs b with
  | nil => simp [startsWithPat]
  | cons p ps ih =>
    cases cs with
    | nil => simp [startsWithPat]
    | cons c cs' =>
      simp only [startsWithPat]
      rw [ih cs' (b && p == c), ih cs' (true && p == c)]
      cases b <;> cases (p == c) <;> rfl

theorem startsWithPat_append_of_le (pat a b : List Char) (h : pat.length ≤ a.length) :
    startsWithPat pat (a ++ b) true = startsWithPat pat a true := by
  induction pat generalizing a with
  | nil => simp [startsWithPat]
  | cons p ps ih =>
    cases a with
    | nil => simp at h
    | cons c a' =>
      simp only [startsWithPat, List.cons_append]
      rw [startsWithPat_acc ps (a' ++ b) (true && p == c),
        startsWithPat_acc ps a' (true && p == c)]
      rw [ih a' (by simp only [List.length_cons] at h; omega)]

theorem startsWithPat_true_imp (pat cs : List Char)
    (h : startsWithPat pat cs true = true) : cs.take pat.length = pat := by
  induction pat generalizing cs with
  | nil => simp
  | cons p ps ih =>
    cases cs with
    | nil => simp [startsWithPat] at h
    | cons c cs' =>
      simp only [startsWithPat] at h
      rw [startsWithPat_acc ps cs' (true && p == c), Bool.and_eq_true] at h
      obtain ⟨hpc, hps⟩ := h
      have hpc' : p = c := by simpa [beq_iff_eq] using hpc
      have := ih cs' hps
      simp [List.take_succ_cons, hpc', this]

theorem startsWithPat_false_of_lt (pat cs : List Char) (h : cs.length < pat.length) :
    startsWithPat pat cs true = false := by
  cases hst : startsWithPat pat cs true
  · rfl
  · exfalso
    have htake := startsWithPat_true_imp pat cs hst
    have hcs : cs.take pat.length = cs := List.take_of_length_le (by omega)
    rw [hcs] at htake
    have : cs.length = pat.length := by rw [htake]
    omega

theorem countOccAux_add (pat : List Char) : ∀ (cs : List Char) (m n : Nat),
    countOccAux pat cs (m + n) = m + countOccAux pat cs n
  | [], m, n => by simp [countOccAux]
  | c :: cs, m, n => by
      simp only [countOccAux]
      rw [Nat.add_assoc, countOccAux_add pat cs m (n + _)]

theorem noStraddleAux_eq_true_iff (pat cs : List Char) (k : Nat) :
    noStraddleAux pat cs k = true ↔
      ∀ j, 1 ≤ j → j ≤ k → cs.drop (cs.length - j) ≠ pat.take j := by
  induction k with
  | zero =>
    simp only [noStraddleAux, true_iff]
    intro j hj1 hj2; omega
  | succ k ih =>
    simp only [noStraddleAux, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
      · exact h1
      · exact h2 j hj1 (by omega)
    · intro h
      exact ⟨h (k + 1) (by omega) (by omega), fun j hj1 hj2 => h j hj1 (by omega)⟩

theorem noStraddle_eq_true_iff (pat cs : List Char) :
    noStraddle pat cs = true ↔
      ∀ j, 1 ≤ j → j ≤ cs.length → j < pat.length → cs.drop (cs.length - j) ≠ pat.take j := by
  simp only [noStraddle, noStraddleAux_eq_true_iff]
  constructor
  · intro h j hj1 hj2 hj3; exact h j hj1 (by omega)
  · intro h j hj1 hj2
    by_cases hlt : j < pat.length
    · exact h j hj1 (by omega) hlt
    · exfalso; omega

theorem noStraddleAux_of_cons (pat : List Char) (c : Char) (a : List Char) {k' k : Nat}
    (hk : k' ≤ k) (hka : k' ≤ a.length)
    (h : noStraddleAux pat (c :: a) k = true) : noStraddleAux pat a k' = true := by
  rw [noStraddleAux_eq_true_iff] at h ⊢
  intro j hj1 hj2
  have h4 := h j hj1 (by omega)
  have hdrop : (c :: a).drop ((c :: a).length - j) = a.drop (a.length - j) := by
    simp only [List.length_cons]
    have : a.length + 1 - j = (a.length - j) + 1 := by omega
    rw [this, List.drop_succ_cons]
  rwa [hdrop] at h4

theorem noStraddle_of_cons (pat : List Char) (c : Char) (a : List Char)
    (h : noStraddle pat (c :: a) = true) : noStraddle pat a = true := by
  simp only [noStraddle] at h ⊢
  refine noStraddleAux_of_cons pat c a (k := min (c :: a).length (pat.length - 1)) ?_ ?_ h
  · simp only [List.length_cons]
    exact Nat.le_min.mpr ⟨by have := Nat.min_le_left a.length (pat.length - 1); omega,
      Nat.min_le_right _ _⟩
  · exact Nat.min_le_left _ _

theorem countOccAux_append (pat : List Char) : ∀ (a b : List Char) (acc : Nat),
    noStraddle pat a = true →
    countOccAux pat (a ++ b) acc = acc + countOccAux pat a 0 + countOccAux pat b 0
  | [], b, acc, _ => by
      simp only [List.nil_append, countOccAux]
      have h0 := countOccAux_add pat b acc 0
      simp only [Nat.add_zero] at h0 ⊢; omega
  | c :: a', b, acc, h => by
      simp only [List.cons_append, countOccAux]
      have h' : noStraddle pat a' = true := noStraddle_of_cons pat c a' h
      have hd : startsWithPat pat (c :: (a' ++ b)) true = startsWithPat pat (c :: a') true := by
        by_cases hle : pat.length ≤ (c :: a').length
        · exact startsWithPat_append_of_le pat (c :: a') b hle
        · have hlt : (c :: a').length < pat.length := by omega
          have hns := (noStraddle_eq_true_iff pat (c :: a')).mp h
          have hfa : startsWithPat pat (c :: a') true = false :=
            startsWithPat_false_of_lt pat (c :: a') hlt
          cases hst : startsWithPat pat (c :: (a' ++ b)) true
          · exact hfa.symm
          · exfalso
            have htake := startsWithPat_true_imp pat (c :: (a' ++ b)) hst
            have ha : pat.take (c :: a').length = c :: a' := by
              rw [← htake, List.take_take, Nat.min_eq_left (by omega)]
              exact List.take_left
            have hne := hns (c :: a').length (by simp) (Nat.le_refl _) hlt
            simp only [Nat.sub_self, List.drop] at hne
            exact hne ha.symm
      rw [hd, countOccAux_append pat a' b (acc + _) h']
      have e2 : countOccAux pat a' (if startsWithPat pat (c :: a') true then 1 else 0) =
          (if startsWithPat pat (c :: a') true then 1 else 0) + countOccAux pat a' 0 := by
        have := countOccAux_add pat a' (if startsWithPat pat (c :: a') true then 1 else 0) 0
        rwa [Nat.add_zero] at this
      simp only [Nat.zero_add] at e2 ⊢
      omega

theorem countOcc_append (pat a b : List Char) (h : noStraddle pat a = true) :
    countOcc pat (a ++ b) = countOcc pat a + countOcc pat b := by
  simp only [countOcc]
  rw [countOccAux_append pat a b 0 h]
  omega

theorem drop_append_ge (a b : List Char) (i : Nat) (h : a.length ≤ i) :
    (a ++ b).drop i = b.drop (i - a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons c a' ih =>
    cases i with
    | zero => simp at h
    | succ i' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons] at h ⊢
      rw [ih i' (by omega)]
      congr 1; omega

theorem drop_append_lt (a b : List Char) (i : Nat) (h : i ≤ a.length) :
    (a ++ b).drop i = a.drop i ++ b := by
  induction a generalizing i with
  | nil =>
    have hi : i = 0 := by simpa using h
    rw [hi]; simp
  | cons c a' ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons] at h ⊢
      rw [ih i' (by omega)]

theorem noStraddle_append (pat a b : List Char)
    (ha : noStraddle pat a = true) (hb : noStraddle pat b = true) :
    noStraddle pat (a ++ b) = true := by
  rw [noStraddle_eq_true_iff] at ha hb ⊢
  intro j hj1 hj2 hj3
  by_cases hjb : j ≤ b.length
  · have hdrop : (a ++ b).drop ((a ++ b).length - j) = b.drop (b.length - j) := by
      simp only [List.length_append]
      rw [drop_append_ge a b _ (by omega)]
      have hidx : a.length + b.length - j - a.length = b.length - j := by omega
      rw [hidx]
    rw [hdrop]; exact hb j hj1 hjb hj3
  · let m := j - b.length
    have hlen : (a ++ b).length = a.length + b.length := List.length_append
    have hm1 : 1 ≤ m := by omega
    have hm2 : m ≤ a.length := by omega
    have hm3 : m < pat.length := by omega
    have hdrop : (a ++ b).drop ((a ++ b).length - j) = a.drop (a.length - m) ++ b := by
      simp only [List.length_append]
      have hidx : a.length + b.length - j = a.length - m := by omega
      rw [hidx, drop_append_lt a b _ (by omega)]
    rw [hdrop]
    intro heq
    have htake : (a.drop (a.length - m) ++ b).take m = (pat.take j).take m := by rw [heq]
    rw [List.take_append_of_le_length (by simp [List.length_drop]; omega),
      List.take_of_length_le (by simp [List.length_drop]; omega)] at htake
    have htake2 : (pat.take j).take m = pat.take m := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake2] at htake
    exact ha m hm1 hm2 hm3 htake

theorem occFree_append (pat a b : List Char)
    (ha : occFree pat a = true) (hb : occFree pat b = true) :
    occFree pat (a ++ b) = true := by
  simp only [occFree, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  refine ⟨?_, noStraddle_append pat a b ha.2 hb.2⟩
  have hc := countOcc_append pat a b ha.2
  rw [ha.1, hb.1] at hc; omega

theorem occFreeS_append (pat : List Char) (a b : String)
    (ha : occFreeS pat a = true) (hb : occFreeS pat b = true) :
    occFreeS pat (a ++ b) = true := by
  simp only [occFreeS] at ha hb ⊢
  rw [String.toList_append]
  exact occFree_append pat a.toList b.toList ha hb

theorem barrierOccs_append (a b : String) (h : occFreeS barrierToken a = true) :
    barrierOccs (a ++ b) = barrierOccs a + barrierOccs b := by
  simp only [occFreeS, occFree, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [barrierOccs]
  rw [String.toList_append]
  exact countOcc_append barrierToken a.toList b.toList h.2

theorem occ_app2 (a b : String) (ha : occFreeS barrierToken a = true) :
    barrierOccs (a ++ b) = barrierOccs a + barrierOccs b := barrierOccs_append a b ha

theorem barrierOccs_eq_zero_of_free {s : String} (h : occFreeS barrierToken s = true) :
    barrierOccs s = 0 := by
  simp only [occFreeS, occFree, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem free_app2 (a b : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) : occFreeS barrierToken (a ++ b) = true :=
  occFreeS_append barrierToken a b ha hb
theorem free_app3 (a b c : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true) :
    occFreeS barrierToken (a ++ b ++ c) = true :=
  occFreeS_append barrierToken _ _ (occFreeS_append barrierToken a b ha hb) hc
theorem free_app4 (a b c d : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true)
    (hd : occFreeS barrierToken d = true) : occFreeS barrierToken (a ++ b ++ c ++ d) = true :=
  occFreeS_append barrierToken _ _ (free_app3 a b c ha hb hc) hd
theorem free_app5 (a b c d e : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true)
    (hd : occFreeS barrierToken d = true) (he : occFreeS barrierToken e = true) :
    occFreeS barrierToken (a ++ b ++ c ++ d ++ e) = true :=
  occFreeS_append barrierToken _ _ (free_app4 a b c d ha hb hc hd) he
theorem free_app6 (a b c d e f : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true)
    (hd : occFreeS barrierToken d = true) (he : occFreeS barrierToken e = true)
    (hf : occFreeS barrierToken f = true) :
    occFreeS barrierToken (a ++ b ++ c ++ d ++ e ++ f) = true :=
  occFreeS_append barrierToken _ _ (free_app5 a b c d e ha hb hc hd he) hf
theorem free_app7 (a b c d e f g : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true)
    (hd : occFreeS barrierToken d = true) (he : occFreeS barrierToken e = true)
    (hf : occFreeS barrierToken f = true) (hg : occFreeS barrierToken g = true) :
    occFreeS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g) = true :=
  occFreeS_append barrierToken _ _ (free_app6 a b c d e f ha hb hc hd he hf) hg
theorem free_app8 (a b c d e f g h : String) (ha : occFreeS barrierToken a = true)
    (hb : occFreeS barrierToken b = true) (hc : occFreeS barrierToken c = true)
    (hd : occFreeS barrierToken d = true) (he : occFreeS barrierToken e = true)
    (hf : occFreeS barrierToken f = true) (hg : occFreeS barrierToken g = true)
    (hh : occFreeS barrierToken h = true) :
    occFreeS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) = true :=
  occFreeS_append barrierToken _ _ (free_app7 a b c d e f g ha hb hc hd he hf hg) hh

theorem intercalate_singleton (sep a : String) : String.intercalate sep [a] = a := by
  simp [String.intercalate]; rfl

theorem intercalate_acc_step (sep acc b : String) (bs : List String) :
    String.intercalate sep (acc :: b :: bs) =
      String.intercalate sep ((acc ++ sep ++ b) :: bs) := by
  simp [String.intercalate]; rfl

theorem occFreeS_intercalate (pat : List Char) (sep : String) :
    ∀ (args : List String) (acc : String),
      occFreeS pat acc = true → occFreeS pat sep = true →
      (∀ a ∈ args, occFreeS pat a = true) →
      occFreeS pat (String.intercalate sep (acc :: args)) = true
  | [], acc, hacc, _, _ => by
      rw [intercalate_singleton]; exact hacc
  | b :: bs, acc, hacc, hs, h => by
      rw [intercalate_acc_step]
      exact occFreeS_intercalate pat sep bs (acc ++ sep ++ b)
        (occFreeS_append pat _ _ (occFreeS_append pat acc sep hacc hs) (h b (by simp)))
        hs (fun a ha => h a (by simp [ha]))

theorem occFreeS_intercalate' (sep : String) (args : List String)
    (hs : occFreeS barrierToken sep = true)
    (h : ∀ a ∈ args, occFreeS barrierToken a = true) :
    occFreeS barrierToken (String.intercalate sep args) = true := by
  cases args with
  | nil => rw [show String.intercalate sep [] = "" from rfl]; decide
  | cons a as =>
    have hacc : occFreeS barrierToken a = true := h a (by simp)
    have h2 : ∀ x ∈ as, occFreeS barrierToken x = true := fun x hx => h x (by simp [hx])
    exact occFreeS_intercalate barrierToken sep as a hacc hs h2

/-! #### The syntactic, decidable token-free predicate -/

/-- **Syntactic** token-freeness of one identifier/string field of the MSL AST: the field itself
    contains no `threadgroup_barrier` token, and no occurrence can straddle a junction after it.
    This inspects the field's own characters and never looks at any rendered statement. -/
def fieldClean (s : String) : Bool := occFreeS barrierToken s

/-- Syntactic token-freeness of the identifier fields of a type. -/
def typeClean : MSLType → Bool
  | .pointer _ _ el => typeClean el
  | .ref _ elem => typeClean elem
  | .threadArr _ el n => typeClean el && fieldClean (toString n)
  | .structTy name => fieldClean name
  | _ => true

mutual
/-- Syntactic token-freeness of the identifier fields of an expression, restricted to the
    constructors the Metal map-lane lowering emits. -/
def exprClean : MSLExpr → Bool
  | .var name => fieldClean name
  | .immU64 v => fieldClean (toString v.toNat)
  | .immBool _ => true
  | .fieldAccess e f => exprClean e && fieldClean f
  | .bitNot a => exprClean a
  | .logNot a => exprClean a
  | .neg a => exprClean a
  | .clz a => exprClean a
  | .deref ptr => fieldClean ptr
  | .cast ty a => typeClean ty && exprClean a
  | .add a b => exprClean a && exprClean b
  | .sub a b => exprClean a && exprClean b
  | .mul a b => exprClean a && exprClean b
  | .div a b => exprClean a && exprClean b
  | .rem a b => exprClean a && exprClean b
  | .bitAnd a b => exprClean a && exprClean b
  | .bitOr a b => exprClean a && exprClean b
  | .bitXor a b => exprClean a && exprClean b
  | .shl a b => exprClean a && exprClean b
  | .shr a b => exprClean a && exprClean b
  | .logAnd a b => exprClean a && exprClean b
  | .logOr a b => exprClean a && exprClean b
  | .eq a b => exprClean a && exprClean b
  | .ne a b => exprClean a && exprClean b
  | .lt a b => exprClean a && exprClean b
  | .le a b => exprClean a && exprClean b
  | .gt a b => exprClean a && exprClean b
  | .ge a b => exprClean a && exprClean b
  | .select c t f => exprClean c && exprClean t && exprClean f
  | .builtinSelect f t c => exprClean f && exprClean t && exprClean c
  | .fma a b c => exprClean a && exprClean b && exprClean c
  | .index arr idx => fieldClean arr && exprClean idx
  | _ => false
end

/-! #### The correspondence -/

theorem intercalate_occ_acc (sep : String) :
    ∀ (args : List String) (acc : String),
      occFreeS barrierToken acc = true → occFreeS barrierToken sep = true →
      (∀ a ∈ args, occFreeS barrierToken a = true) →
      barrierOccs (String.intercalate sep (acc :: args)) =
        barrierOccs acc + (args.map barrierOccs).sum
  | [], _, _, _, _ => by rw [intercalate_singleton]; simp
  | b :: bs, acc, hacc, hs, h => by
      rw [intercalate_acc_step]
      rw [intercalate_occ_acc sep bs (acc ++ sep ++ b)
        (occFreeS_append barrierToken _ _
          (occFreeS_append barrierToken acc sep hacc hs) (h b (by simp)))
        hs (fun a ha => h a (by simp [ha]))]
      rw [barrierOccs_append _ _ (occFreeS_append barrierToken acc sep hacc hs),
        barrierOccs_append acc sep hacc, barrierOccs_eq_zero_of_free hs]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem intercalate_occ (sep : String) (args : List String)
    (hs : occFreeS barrierToken sep = true)
    (h : ∀ a ∈ args, occFreeS barrierToken a = true) :
    barrierOccs (String.intercalate sep args) = (args.map barrierOccs).sum := by
  cases args with
  | nil => rw [show String.intercalate sep [] = "" from rfl]; simp; decide
  | cons a as =>
    exact intercalate_occ_acc sep as a (h a (by simp)) hs
      (fun x hx => h x (by simp [hx]))

theorem ppMSLAddressSpace_free (sp : MSLAddressSpace) :
    occFreeS barrierToken (ppMSLAddressSpace sp) = true := by
  cases sp <;> decide

theorem typeClean_free : ∀ {t : MSLType}, typeClean t = true →
    occFreeS barrierToken (ppMSLType t) = true
  | .pointer sp isConst el, h => by
      simp only [typeClean] at h
      simp only [ppMSLType]
      split
      · exact free_app4 _ _ _ _ (ppMSLAddressSpace_free sp) (by decide) (typeClean_free h)
          (by decide)
      · exact free_app4 _ _ _ _ (ppMSLAddressSpace_free sp) (by decide) (typeClean_free h)
          (by decide)
  | .ref sp elem, h => by
      simp only [typeClean] at h
      simp only [ppMSLType]
      exact free_app4 _ _ _ _ (ppMSLAddressSpace_free sp) (by decide) (typeClean_free h)
        (by decide)
  | .threadArr isConst el n, h => by
      obtain ⟨hel, hn⟩ : typeClean el = true ∧ fieldClean (toString n) = true := by
        simpa [typeClean, Bool.and_eq_true] using h
      have hp1 : occFreeS barrierToken "thread const " = true := by decide
      have hq1 : occFreeS barrierToken "thread " = true := by decide
      have hp2 : occFreeS barrierToken (ppMSLType el) = true := typeClean_free hel
      have hp3 : occFreeS barrierToken "[" = true := by decide
      have hp4 := hn
      have hp5 : occFreeS barrierToken "]" = true := by decide
      simp only [ppMSLType]
      split
      · exact free_app3 "thread const " (ppMSLType el) (toString "[" ++ toString n ++ toString "]")
          hp1 hp2 (free_app3 "[" (toString n) "]" hp3 hp4 hp5)
      · exact free_app3 "thread " (ppMSLType el) (toString "[" ++ toString n ++ toString "]")
          hq1 hp2 (free_app3 "[" (toString n) "]" hp3 hp4 hp5)
  | .structTy name, h => by
      simp only [typeClean] at h
      simp only [ppMSLType]
      exact h
  | .void, _ => by simp only [ppMSLType]; decide
  | .bool, _ => by simp only [ppMSLType]; decide
  | .uchar, _ => by simp only [ppMSLType]; decide
  | .ushort, _ => by simp only [ppMSLType]; decide
  | .uint, _ => by simp only [ppMSLType]; decide
  | .int, _ => by simp only [ppMSLType]; decide
  | .ulong, _ => by simp only [ppMSLType]; decide
  | .long, _ => by simp only [ppMSLType]; decide
  | .half, _ => by simp only [ppMSLType]; decide
  | .float, _ => by simp only [ppMSLType]; decide
  | .double, _ => by simp only [ppMSLType]; decide
  | .uint2, _ => by simp only [ppMSLType]; decide
  | .uint3, _ => by simp only [ppMSLType]; decide
  | .uint4, _ => by simp only [ppMSLType]; decide
  | .ulong2, _ => by simp only [ppMSLType]; decide
  | .atomicUint, _ => by simp only [ppMSLType]; decide
  | .u256, _ => by simp only [ppMSLType]; decide

theorem exprClean_free : ∀ {e : MSLExpr}, exprClean e = true →
    occFreeS barrierToken (ppMSLExpr e) = true
  | .var name, h => by simp only [exprClean] at h; simp only [ppMSLExpr]; exact h
  | .immU64 v, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app2 _ _ h (by decide)
  | .immBool b, _ => by
      simp only [ppMSLExpr]; cases b <;> decide
  | .fieldAccess e f, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      simp only [ppMSLExpr]
      exact free_app3 _ _ _ (exprClean_free h.1) (by decide) h.2
  | .bitNot a, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app3 _ _ _ (by decide) (exprClean_free h) (by decide)
  | .logNot a, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app3 _ _ _ (by decide) (exprClean_free h) (by decide)
  | .neg a, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app3 _ _ _ (by decide) (exprClean_free h) (by decide)
  | .clz a, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app3 _ _ _ (by decide) (exprClean_free h) (by decide)
  | .deref ptr, h => by
      simp only [exprClean] at h; simp only [ppMSLExpr]
      exact free_app3 _ _ _ (by decide) h (by decide)
  | .cast ty a, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (typeClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .add a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .sub a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .mul a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .div a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .rem a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .bitAnd a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .bitOr a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .bitXor a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .shl a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .shr a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .logAnd a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .logOr a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .eq a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .ne a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .lt a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .le a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .gt a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .ge a b, h => by
      simp only [exprClean, Bool.and_eq_true] at h; simp only [ppMSLExpr]
      exact free_app5 _ _ _ _ _ (by decide) (exprClean_free h.1) (by decide)
        (exprClean_free h.2) (by decide)
  | .select c t f, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      obtain ⟨⟨hc, ht⟩, hf⟩ := h
      simp only [ppMSLExpr]
      exact free_app7 _ _ _ _ _ _ _ (by decide) (exprClean_free hc) (by decide)
        (exprClean_free ht) (by decide) (exprClean_free hf) (by decide)
  | .builtinSelect f t c, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      obtain ⟨⟨hf, ht⟩, hc⟩ := h
      simp only [ppMSLExpr]
      exact free_app7 _ _ _ _ _ _ _ (by decide) (exprClean_free hf) (by decide)
        (exprClean_free ht) (by decide) (exprClean_free hc) (by decide)
  | .fma a b c, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      simp only [ppMSLExpr]
      exact free_app7 _ _ _ _ _ _ _ (by decide) (exprClean_free ha) (by decide)
        (exprClean_free hb) (by decide) (exprClean_free hc) (by decide)
  | .index arr idx, h => by
      simp only [exprClean, Bool.and_eq_true] at h
      simp only [ppMSLExpr]
      exact free_app4 _ _ _ _ h.1 (by decide) (exprClean_free h.2) (by decide)

/-! #### Syntactic predicates over statement fields -/

def noStraddleS (pat : List Char) (s : String) : Bool := noStraddle pat s.toList

theorem noStraddleS_of_occFreeS {s : String} (h : occFreeS barrierToken s = true) :
    noStraddleS barrierToken s = true := by
  simp only [occFreeS, occFree, Bool.and_eq_true] at h
  exact h.2

theorem noStraddleS_append (pat : List Char) (a b : String)
    (ha : noStraddleS pat a = true) (hb : noStraddleS pat b = true) :
    noStraddleS pat (a ++ b) = true := by
  simp only [noStraddleS] at ha hb ⊢
  rw [String.toList_append]
  exact noStraddle_append pat a.toList b.toList ha hb

theorem barrierOccs_append' (a b : String) (h : noStraddleS barrierToken a = true) :
    barrierOccs (a ++ b) = barrierOccs a + barrierOccs b := by
  simp only [noStraddleS] at h
  simp only [barrierOccs]
  rw [String.toList_append]
  exact countOcc_append barrierToken a.toList b.toList h

def AllFree : List String → Prop
  | [] => True
  | a :: rest => occFreeS barrierToken a = true ∧ AllFree rest

theorem allFree_cons {a : String} {l : List String}
    (ha : occFreeS barrierToken a = true) (h : AllFree l) : AllFree (a :: l) := ⟨ha, h⟩

theorem allFree_nil : AllFree [] := trivial

def AllNs : List String → Prop
  | [] => True
  | a :: rest => noStraddleS barrierToken a = true ∧ AllNs rest

theorem allNs_cons {a : String} {l : List String}
    (ha : noStraddleS barrierToken a = true) (h : AllNs l) : AllNs (a :: l) := ⟨ha, h⟩

theorem allNs_nil : AllNs [] := trivial

theorem free_foldl : ∀ (l : List String) (acc : String),
    occFreeS barrierToken acc = true → AllFree l →
    occFreeS barrierToken (l.foldl String.append acc) = true
  | [], _, hacc, _ => hacc
  | a :: rest, acc, hacc, h =>
    free_foldl rest (acc ++ a) (occFreeS_append barrierToken acc a hacc h.1) h.2

theorem free_chain {l : List String} (h : AllFree l) :
    occFreeS barrierToken (l.foldl String.append "") = true :=
  free_foldl l "" (by decide) h

theorem noStraddle_foldl : ∀ (l : List String) (acc : String),
    noStraddleS barrierToken acc = true → AllNs l →
    noStraddleS barrierToken (l.foldl String.append acc) = true
  | [], _, hacc, _ => hacc
  | a :: rest, acc, hacc, h =>
    noStraddle_foldl rest (acc ++ a) (noStraddleS_append barrierToken acc a hacc h.1) h.2

theorem noStraddle_chain {l : List String} (h : AllNs l) :
    noStraddleS barrierToken (l.foldl String.append "") = true :=
  noStraddle_foldl l "" (by decide) h

theorem noStraddleS_intercalate (sep : String) :
    ∀ (args : List String) (acc : String),
      noStraddleS barrierToken acc = true → noStraddleS barrierToken sep = true →
      (∀ a ∈ args, noStraddleS barrierToken a = true) →
      noStraddleS barrierToken (String.intercalate sep (acc :: args)) = true
  | [], _, hacc, _, _ => by rw [intercalate_singleton]; exact hacc
  | b :: bs, acc, hacc, hs, h => by
      rw [intercalate_acc_step]
      exact noStraddleS_intercalate sep bs (acc ++ sep ++ b)
        (noStraddleS_append barrierToken _ _
          (noStraddleS_append barrierToken acc sep hacc hs) (h b (by simp)))
        hs (fun a ha => h a (by simp [ha]))

theorem noStraddleS_intercalate' (sep : String) (args : List String)
    (hs : noStraddleS barrierToken sep = true)
    (h : ∀ a ∈ args, noStraddleS barrierToken a = true) :
    noStraddleS barrierToken (String.intercalate sep args) = true := by
  cases args with
  | nil => rw [show String.intercalate sep [] = "" from rfl]; decide
  | cons a as =>
    exact noStraddleS_intercalate sep as a (h a (by simp)) hs
      (fun x hx => h x (by simp [hx]))

theorem intercalate_occ_acc' (sep : String) :
    ∀ (args : List String) (acc : String),
      noStraddleS barrierToken acc = true → occFreeS barrierToken sep = true →
      (∀ a ∈ args, noStraddleS barrierToken a = true) →
      barrierOccs (String.intercalate sep (acc :: args)) =
        barrierOccs acc + (args.map barrierOccs).sum
  | [], _, _, _, _ => by rw [intercalate_singleton]; simp
  | b :: bs, acc, hacc, hs, h => by
      rw [intercalate_acc_step]
      rw [intercalate_occ_acc' sep bs (acc ++ sep ++ b)
        (noStraddleS_append barrierToken _ _
          (noStraddleS_append barrierToken acc sep hacc
            (noStraddleS_of_occFreeS hs)) (h b (by simp)))
        hs (fun a ha => h a (by simp [ha]))]
      rw [barrierOccs_append' _ _ (noStraddleS_append barrierToken acc sep hacc
        (noStraddleS_of_occFreeS hs)),
        barrierOccs_append' acc sep hacc, barrierOccs_eq_zero_of_free hs]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem intercalate_occ' (sep : String) (args : List String)
    (hs : occFreeS barrierToken sep = true)
    (h : ∀ a ∈ args, noStraddleS barrierToken a = true) :
    barrierOccs (String.intercalate sep args) = (args.map barrierOccs).sum := by
  cases args with
  | nil => rw [show String.intercalate sep [] = "" from rfl]; simp; decide
  | cons a as =>
    exact intercalate_occ_acc' sep as a (h a (by simp)) hs
      (fun x hx => h x (by simp [hx]))

mutual
/-- Syntactic cleanliness of the identifier/string fields of a statement. -/
def stmtClean : MSLStmt → Bool
  | .varDecl ty name rhs => typeClean ty && fieldClean name && exprClean rhs
  | .assign name rhs => fieldClean name && exprClean rhs
  | .fieldAssign v f rhs => fieldClean v && fieldClean f && exprClean rhs
  | .indexAssign t idx rhs => fieldClean t && exprClean idx && exprClean rhs
  | .derefAssign p rhs => fieldClean p && exprClean rhs
  | .exprStmt e => exprClean e
  | .ifElse c tb eb => exprClean c && blockClean tb && blockClean eb
  | .threadgroupBarrier => true
  | .returnVal e => exprClean e
  | .returnStmt => true
  | _ => false
/-- Syntactic cleanliness of a block. -/
def blockClean : MSLBlock → Bool
  | .nil => true
  | .cons s rest => stmtClean s && blockClean rest
end

mutual
/-- A statement that renders no barrier marker at all. -/
def stmtNoBarrier : MSLStmt → Bool
  | .threadgroupBarrier => false
  | .ifElse _ tb eb => blockNoBarrier tb && blockNoBarrier eb
  | _ => true
def blockNoBarrier : MSLBlock → Bool
  | .nil => true
  | .cons s rest => stmtNoBarrier s && blockNoBarrier rest
end

/-! #### The statement-level correspondence -/

theorem ns_app2 (a b : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) : noStraddleS barrierToken (a ++ b) = true :=
  noStraddleS_append barrierToken a b ha hb

theorem ns_app3 (a b c : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true) :
    noStraddleS barrierToken (a ++ b ++ c) = true := ns_app2 _ _ (ns_app2 a b ha hb) hc

theorem ns_app4 (a b c d : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d) = true :=
  ns_app3 _ _ _ (ns_app2 a b ha hb) hc hd

theorem ns_app5 (a b c d e : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e) = true :=
  ns_app4 _ _ _ _ (ns_app2 a b ha hb) hc hd he

theorem ns_app6 (a b c d e f : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f) = true :=
  ns_app5 _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf

theorem ns_app7 (a b c d e f g : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) (hg : noStraddleS barrierToken g = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g) = true :=
  ns_app6 _ _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf hg

theorem ns_app8 (a b c d e f g h : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) (hg : noStraddleS barrierToken g = true)
    (hh : noStraddleS barrierToken h = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) = true :=
  ns_app7 _ _ _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf hg hh

theorem ns_of_free {s : String} (h : occFreeS barrierToken s = true) :
    noStraddleS barrierToken s = true := noStraddleS_of_occFreeS h

mutual
theorem stmtClean_free (indent : String) (hi : occFreeS barrierToken indent = true) :
    ∀ {s : MSLStmt}, stmtClean s = true → stmtNoBarrier s = true →
      occFreeS barrierToken (ppMSLStmt indent s) = true
  | .varDecl ty name rhs, h, _ => by
      obtain ⟨⟨hty, hn⟩, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact free_app7 _ _ _ _ _ _ _ hi (typeClean_free hty) (by decide) hn (by decide)
        (exprClean_free hv) (by decide)
  | .assign name rhs, h, _ => by
      obtain ⟨hn, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact free_app5 _ _ _ _ _ hi hn (by decide) (exprClean_free hv) (by decide)
  | .fieldAssign v f rhs, h, _ => by
      obtain ⟨⟨hv1, hf⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact free_app7 _ _ _ _ _ _ _ hi hv1 (by decide) hf (by decide) (exprClean_free hr)
        (by decide)
  | .indexAssign t idx rhs, h, _ => by
      obtain ⟨⟨ht, hix⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact free_app7 _ _ _ _ _ _ _ hi ht (by decide) (exprClean_free hix) (by decide)
        (exprClean_free hr) (by decide)
  | .derefAssign p rhs, h, _ => by
      obtain ⟨hp, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact free_app6 _ _ _ _ _ _ hi (by decide) hp (by decide) (exprClean_free hr)
        (by decide)
  | .exprStmt e, h, _ => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt]
      exact free_app3 _ _ _ hi (exprClean_free h) (by decide)
  | .returnVal e, h, _ => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt]
      exact free_app4 _ _ _ _ hi (by decide) (exprClean_free h) (by decide)
  | .returnStmt, _, _ => by
      simp only [ppMSLStmt]
      exact free_app3 _ _ _ hi (by decide) (by decide)
  | .ifElse c tb eb, h, hnb => by
      obtain ⟨⟨hc, htb⟩, heb⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      obtain ⟨hntb, hneb⟩ := by simpa [stmtNoBarrier, Bool.and_eq_true] using hnb
      have hii : occFreeS barrierToken (indent ++ "    ") = true :=
        occFreeS_append barrierToken indent "    " hi (by decide)
      have htb' : occFreeS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) = true :=
        occFreeS_intercalate' "\n" _ (by decide)
          (blockClean_lines_free (indent ++ "    ") hii htb hntb)
      have heb' : occFreeS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb)) = true :=
        occFreeS_intercalate' "\n" _ (by decide)
          (blockClean_lines_free (indent ++ "    ") hii heb hneb)
      simp only [ppMSLStmt]
      split
      · exact free_app8 _ _ _ _ _ _ _ _ hi (by decide) (exprClean_free hc) (by decide)
          htb' (by decide) hi (by decide)
      · exact occFreeS_append barrierToken _ _ (occFreeS_append barrierToken _ _
          (occFreeS_append barrierToken _ _
            (occFreeS_append barrierToken _ _
              (free_app8 _ _ _ _ _ _ _ _ hi (by decide) (exprClean_free hc) (by decide)
                htb' (by decide) hi (by decide))
              heb') (by decide)) hi) (by decide)
  | .threadgroupBarrier, _, hnb => by simp [stmtNoBarrier] at hnb
theorem blockClean_lines_free (indent : String) (hi : occFreeS barrierToken indent = true) :
    ∀ {b : MSLBlock}, blockClean b = true → blockNoBarrier b = true →
      ∀ a ∈ ppMSLBlockLines indent b, occFreeS barrierToken a = true
  | .nil, _, _, a, ha => by simp [ppMSLBlockLines] at ha
  | .cons s rest, h, hnb, a, ha => by
      obtain ⟨hs, hr⟩ := by simpa [blockClean, Bool.and_eq_true] using h
      obtain ⟨hns, hnr⟩ := by simpa [blockNoBarrier, Bool.and_eq_true] using hnb
      simp only [ppMSLBlockLines, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact stmtClean_free indent hi hs hns
      · exact blockClean_lines_free indent hi hr hnr a ha
end

mutual
theorem stmtClean_ns (indent : String) (hns : noStraddleS barrierToken indent = true) :
    ∀ {s : MSLStmt}, stmtClean s = true →
      noStraddleS barrierToken (ppMSLStmt indent s) = true
  | .varDecl ty name rhs, h => by
      obtain ⟨⟨hty, hn⟩, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact ns_app7 _ _ _ _ _ _ _ hns (ns_of_free (typeClean_free hty)) (by decide)
        (ns_of_free hn) (by decide) (ns_of_free (exprClean_free hv)) (by decide)
  | .assign name rhs, h => by
      obtain ⟨hn, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact ns_app5 _ _ _ _ _ hns (ns_of_free hn) (by decide)
        (ns_of_free (exprClean_free hv)) (by decide)
  | .fieldAssign v f rhs, h => by
      obtain ⟨⟨hv1, hf⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact ns_app7 _ _ _ _ _ _ _ hns (ns_of_free hv1) (by decide) (ns_of_free hf)
        (by decide) (ns_of_free (exprClean_free hr)) (by decide)
  | .indexAssign t idx rhs, h => by
      obtain ⟨⟨ht, hix⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact ns_app7 _ _ _ _ _ _ _ hns (ns_of_free ht) (by decide)
        (ns_of_free (exprClean_free hix)) (by decide) (ns_of_free (exprClean_free hr))
        (by decide)
  | .derefAssign p rhs, h => by
      obtain ⟨hp, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt]
      exact ns_app6 _ _ _ _ _ _ hns (by decide) (ns_of_free hp) (by decide)
        (ns_of_free (exprClean_free hr)) (by decide)
  | .exprStmt e, h => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt]
      exact ns_app3 _ _ _ hns (ns_of_free (exprClean_free h)) (by decide)
  | .returnVal e, h => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt]
      exact ns_app4 _ _ _ _ hns (by decide) (ns_of_free (exprClean_free h)) (by decide)
  | .returnStmt, _ => by
      simp only [ppMSLStmt]
      exact ns_app3 _ _ _ hns (by decide) (by decide)
  | .threadgroupBarrier, _ => by
      simp only [ppMSLStmt]
      exact ns_app3 _ _ _ hns (by decide) (by decide)
  | .ifElse c tb eb, h => by
      obtain ⟨⟨hc, htb⟩, heb⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      have hii : noStraddleS barrierToken (indent ++ "    ") = true :=
        noStraddleS_append barrierToken indent "    " hns (by decide)
      have htb' : noStraddleS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) = true :=
        noStraddleS_intercalate' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") hii htb)
      have heb' : noStraddleS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb)) = true :=
        noStraddleS_intercalate' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") hii heb)
      simp only [ppMSLStmt]
      split
      · exact ns_app8 _ _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
          (by decide) htb' (by decide) hns (by decide)
      · exact noStraddleS_append barrierToken _ _
          (noStraddleS_append barrierToken _ _
            (noStraddleS_append barrierToken _ _
              (noStraddleS_append barrierToken _ _
                (ns_app8 _ _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
                  (by decide) htb' (by decide) hns (by decide))
                heb') (by decide)) hns) (by decide)
theorem blockClean_ns (indent : String) (hns : noStraddleS barrierToken indent = true) :
    ∀ {b : MSLBlock}, blockClean b = true →
      ∀ a ∈ ppMSLBlockLines indent b, noStraddleS barrierToken a = true
  | .nil, _, a, ha => by simp [ppMSLBlockLines] at ha
  | .cons s rest, h, a, ha => by
      obtain ⟨hs, hr⟩ := by simpa [blockClean, Bool.and_eq_true] using h
      simp only [ppMSLBlockLines, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact stmtClean_ns indent hns hs
      · exact blockClean_ns indent hns hr a ha
end

theorem ns_app9 (a b c d e f g h i : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) (hg : noStraddleS barrierToken g = true)
    (hh : noStraddleS barrierToken h = true) (hi : noStraddleS barrierToken i = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i) = true :=
  ns_app8 _ _ _ _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf hg hh hi

theorem ns_app10 (a b c d e f g h i j : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) (hg : noStraddleS barrierToken g = true)
    (hh : noStraddleS barrierToken h = true) (hi : noStraddleS barrierToken i = true)
    (hj : noStraddleS barrierToken j = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j) = true :=
  ns_app9 _ _ _ _ _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf hg hh hi hj

theorem ns_app11 (a b c d e f g h i j k : String) (ha : noStraddleS barrierToken a = true)
    (hb : noStraddleS barrierToken b = true) (hc : noStraddleS barrierToken c = true)
    (hd : noStraddleS barrierToken d = true) (he : noStraddleS barrierToken e = true)
    (hf : noStraddleS barrierToken f = true) (hg : noStraddleS barrierToken g = true)
    (hh : noStraddleS barrierToken h = true) (hi : noStraddleS barrierToken i = true)
    (hj : noStraddleS barrierToken j = true) (hk : noStraddleS barrierToken k = true) :
    noStraddleS barrierToken (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i ++ j ++ k) = true :=
  ns_app10 _ _ _ _ _ _ _ _ _ _ (ns_app2 a b ha hb) hc hd he hf hg hh hi hj hk

theorem blockBarrierCount_of_isEmpty {b : MSLBlock} (h : b.isEmpty = true) :
    blockBarrierCount b = 0 := by
  cases b
  · rfl
  · simp [MSLBlock.isEmpty] at h

theorem occs_split (a b : String) (h : noStraddleS barrierToken a = true) :
    barrierOccs (a ++ b) = barrierOccs a + barrierOccs b := barrierOccs_append' a b h

mutual
theorem stmtClean_occ (indent : String) (hi : occFreeS barrierToken indent = true) :
    ∀ {s : MSLStmt}, stmtClean s = true →
      barrierOccs (ppMSLStmt indent s) = stmtBarrierCount s
  | .varDecl ty name rhs, h => by
      obtain ⟨⟨hty, hn⟩, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app7 _ _ _ _ _ _ _ hi (typeClean_free hty)
        (by decide) hn (by decide) (exprClean_free hv) (by decide))
  | .assign name rhs, h => by
      obtain ⟨hn, hv⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app5 _ _ _ _ _ hi hn (by decide)
        (exprClean_free hv) (by decide))
  | .fieldAssign v f rhs, h => by
      obtain ⟨⟨hv1, hf⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app7 _ _ _ _ _ _ _ hi hv1 (by decide) hf
        (by decide) (exprClean_free hr) (by decide))
  | .indexAssign t idx rhs, h => by
      obtain ⟨⟨ht, hix⟩, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app7 _ _ _ _ _ _ _ hi ht (by decide)
        (exprClean_free hix) (by decide) (exprClean_free hr) (by decide))
  | .derefAssign p rhs, h => by
      obtain ⟨hp, hr⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app6 _ _ _ _ _ _ hi (by decide) hp (by decide)
        (exprClean_free hr) (by decide))
  | .exprStmt e, h => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app3 _ _ _ hi (exprClean_free h) (by decide))
  | .returnVal e, h => by
      simp only [stmtClean] at h
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app4 _ _ _ _ hi (by decide) (exprClean_free h)
        (by decide))
  | .returnStmt, _ => by
      simp only [ppMSLStmt, stmtBarrierCount]
      exact barrierOccs_eq_zero_of_free (free_app3 _ _ _ hi (by decide) (by decide))
  | .threadgroupBarrier, _ => by
      simp only [ppMSLStmt, stmtBarrierCount]
      have s2 := occs_split (indent ++ "threadgroup_barrier(mem_flags::mem_threadgroup)") ";"
        (ns_app2 _ _ (ns_of_free hi) (by decide))
      have s1 := occs_split indent "threadgroup_barrier(mem_flags::mem_threadgroup)"
        (ns_of_free hi)
      rw [s2, s1, barrierOccs_eq_zero_of_free hi]
      decide
  | .ifElse c tb eb, h => by
      obtain ⟨⟨hc, htb⟩, heb⟩ := by simpa [stmtClean, Bool.and_eq_true] using h
      have hns : noStraddleS barrierToken indent = true := ns_of_free hi
      have hii : occFreeS barrierToken (indent ++ "    ") = true :=
        occFreeS_append barrierToken indent "    " hi (by decide)
      have htb' : barrierOccs
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) =
          blockBarrierCount tb := by
        rw [intercalate_occ' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") (ns_of_free hii) htb)]
        exact blockClean_occ (indent ++ "    ") hii htb
      have heb' : barrierOccs
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb)) =
          blockBarrierCount eb := by
        rw [intercalate_occ' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") (ns_of_free hii) heb)]
        exact blockClean_occ (indent ++ "    ") hii heb
      have htbns : noStraddleS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) = true :=
        noStraddleS_intercalate' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") (ns_of_free hii) htb)
      have hebns : noStraddleS barrierToken
          (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb)) = true :=
        noStraddleS_intercalate' "\n" _ (by decide)
          (blockClean_ns (indent ++ "    ") (ns_of_free hii) heb)
      have z1 : barrierOccs indent = 0 := barrierOccs_eq_zero_of_free hi
      have z2 : barrierOccs "if (" = 0 := by decide
      have z3 : barrierOccs (ppMSLExpr c) = 0 :=
        barrierOccs_eq_zero_of_free (exprClean_free hc)
      have z4 : barrierOccs ") {\n" = 0 := by decide
      have z5 : barrierOccs "\n" = 0 := by decide
      have z6 : barrierOccs "} else {\n" = 0 := by decide
      have z7 : barrierOccs "}" = 0 := by decide
      simp only [ppMSLStmt, stmtBarrierCount]
      split
      · have s7 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent) "}"
            (ns_app7 _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
              (by decide) htbns (by decide) hns)
        have s6 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n")
            indent
            (ns_app6 _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide)
              htbns (by decide))
        have s5 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) "\n"
            (ns_app5 _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide)
              htbns)
        have s4 := occs_split (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n")
            (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb))
            (ns_app4 _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide))
        have s3 := occs_split (indent ++ "if (" ++ ppMSLExpr c) ") {\n"
            (ns_app3 _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)))
        have s2 := occs_split (indent ++ "if (") (ppMSLExpr c)
            (ns_app2 _ _ hns (by decide))
        have s1 := occs_split indent "if (" hns
        rw [s7, s6, s5, s4, s3, s2, s1, z1, z2, z3, z4, htb', z5, z7]
        have hE : blockBarrierCount eb = 0 :=
          blockBarrierCount_of_isEmpty (by assumption)
        omega
      · have s11 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent ++ "} else {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb) ++ "\n" ++
              indent) "}"
            (ns_app11 _ _ _ _ _ _ _ _ _ _ _ hns (by decide)
              (ns_of_free (exprClean_free hc)) (by decide) htbns (by decide) hns (by decide)
              hebns (by decide) hns)
        have s10 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent ++ "} else {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb) ++ "\n")
            indent
            (ns_app10 _ _ _ _ _ _ _ _ _ _ hns (by decide)
              (ns_of_free (exprClean_free hc)) (by decide) htbns (by decide) hns (by decide)
              hebns (by decide))
        have s9 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent ++ "} else {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb)) "\n"
            (ns_app9 _ _ _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
              (by decide) htbns (by decide) hns (by decide) hebns)
        have s8 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent ++ "} else {\n")
            (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") eb))
            (ns_app8 _ _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
              (by decide) htbns (by decide) hns (by decide))
        have s7 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n" ++
              indent) "} else {\n"
            (ns_app7 _ _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc))
              (by decide) htbns (by decide) hns)
        have s6 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb) ++ "\n")
            indent
            (ns_app6 _ _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide)
              htbns (by decide))
        have s5 := occs_split
            (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n" ++
              String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb)) "\n"
            (ns_app5 _ _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide)
              htbns)
        have s4 := occs_split (indent ++ "if (" ++ ppMSLExpr c ++ ") {\n")
            (String.intercalate "\n" (ppMSLBlockLines (indent ++ "    ") tb))
            (ns_app4 _ _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)) (by decide))
        have s3 := occs_split (indent ++ "if (" ++ ppMSLExpr c) ") {\n"
            (ns_app3 _ _ _ hns (by decide) (ns_of_free (exprClean_free hc)))
        have s2 := occs_split (indent ++ "if (") (ppMSLExpr c)
            (ns_app2 _ _ hns (by decide))
        have s1 := occs_split indent "if (" hns
        rw [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          z1, z2, z3, z4, htb', z5, z6, heb', z7]
        omega
theorem blockClean_occ (indent : String) (hi : occFreeS barrierToken indent = true) :
    ∀ {b : MSLBlock}, blockClean b = true →
      ((ppMSLBlockLines indent b).map barrierOccs).sum = blockBarrierCount b
  | .nil, _ => rfl
  | .cons s rest, h => by
      obtain ⟨hs, hr⟩ := by simpa [blockClean, Bool.and_eq_true] using h
      simp only [ppMSLBlockLines, List.map_cons, List.sum_cons, blockBarrierCount]
      rw [stmtClean_occ indent hi hs, blockClean_occ indent hi hr]
end

theorem stmtList_ns (indent : String) (hns : noStraddleS barrierToken indent = true) :
    ∀ (l : List MSLStmt), (∀ x ∈ l, stmtClean x = true) →
      ∀ a ∈ l.map (ppMSLStmt indent), noStraddleS barrierToken a = true
  | [], _, a, ha => by simp at ha
  | s :: rest, h, a, ha => by
      simp only [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact stmtClean_ns indent hns (h s (by simp))
      · exact stmtList_ns indent hns rest (fun x hx => h x (by simp [hx])) a ha

theorem stmtList_occ (indent : String) (hi : occFreeS barrierToken indent = true) :
    ∀ (l : List MSLStmt), (∀ x ∈ l, stmtClean x = true) →
      ((l.map (ppMSLStmt indent)).map barrierOccs).sum = (l.map stmtBarrierCount).sum
  | [], _ => rfl
  | s :: rest, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [stmtClean_occ indent hi (h s (by simp)),
        stmtList_occ indent hi rest (fun x hx => h x (by simp [hx]))]

/-! #### Kernel-level barrier counts in the rendered text -/

def attrClean : MSLAttr → Bool
  | .buffer idx => fieldClean (toString idx)
  | _ => true

theorem attrClean_free : ∀ {a : MSLAttr}, attrClean a = true →
    occFreeS barrierToken (ppMSLAttr a) = true
  | .buffer idx, h => by
      simp only [attrClean] at h
      simp only [ppMSLAttr]
      exact free_app3 _ _ _ (by decide) h (by decide)
  | .threadPositionInGrid, _ => by simp only [ppMSLAttr]; decide
  | .threadPositionInThreadgroup, _ => by simp only [ppMSLAttr]; decide
  | .threadgroupPositionInGrid, _ => by simp only [ppMSLAttr]; decide
  | .threadsPerThreadgroup, _ => by simp only [ppMSLAttr]; decide
  | .threadIndexInSimdgroup, _ => by simp only [ppMSLAttr]; decide
  | .simdgroupIndexInThreadgroup, _ => by simp only [ppMSLAttr]; decide

/-- Parameters of `threadArr` type are excluded (their qualifier depends on a flag that is
    not part of any identifier or string field). -/
def paramClean (p : MSLParamDecl) : Bool :=
  (match p.ty with | .threadArr _ _ _ => false | _ => true) &&
    typeClean p.ty && fieldClean p.name &&
    (match p.attr with | some a => attrClean a | none => true)

theorem ppMSLParam_not_threadArr {p : MSLParamDecl}
    (h : (match p.ty with | .threadArr _ _ _ => false | _ => true) = true) :
    ppMSLParam p = (match p.attr with
      | some attr =>
        "    " ++ ppMSLType p.ty ++ " " ++ p.name ++ " [[" ++ ppMSLAttr attr ++ "]]"
      | none => ppMSLType p.ty ++ " " ++ p.name) := by
  unfold ppMSLParam
  split
  · rename_i isConst elemTy count heq
    rw [heq] at h
    simp at h
  · rfl

theorem paramClean_free {p : MSLParamDecl} (h : paramClean p = true) :
    occFreeS barrierToken (ppMSLParam p) = true := by
  obtain ⟨⟨⟨hnt, hty⟩, hn⟩, ha⟩ := by simpa [paramClean, Bool.and_eq_true] using h
  rw [ppMSLParam_not_threadArr hnt]
  cases hpa : p.attr with
  | none =>
    simp [hpa] at ha
    exact free_app3 (ppMSLType p.ty) " " p.name (typeClean_free hty) (by decide) hn
  | some a =>
    simp [hpa] at ha
    exact free_app7 "    " (ppMSLType p.ty) " " p.name " [[" (ppMSLAttr a) "]]"
      (by decide) (typeClean_free hty) (by decide) hn (by decide) (attrClean_free ha)
      (by decide)

def sharedDeclClean (d : MSLThreadgroupDecl) : Bool :=
  typeClean d.elemTy && fieldClean d.name && fieldClean (toString d.count)

theorem sharedDeclClean_free {d : MSLThreadgroupDecl} (h : sharedDeclClean d = true) :
    occFreeS barrierToken (ppMSLThreadgroupDecl d) = true := by
  obtain ⟨⟨hty, hn⟩, hcnt⟩ := by simpa [sharedDeclClean, Bool.and_eq_true] using h
  simp only [ppMSLThreadgroupDecl]
  exact free_app7 _ _ _ _ _ _ _ (by decide) (typeClean_free hty) (by decide) hn
    (by decide) hcnt (by decide)

theorem paramList_occ : ∀ (l : List MSLParamDecl), (∀ x ∈ l, paramClean x = true) →
    ((l.map ppMSLParam).map barrierOccs).sum = 0
  | [], _ => rfl
  | p :: rest, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [barrierOccs_eq_zero_of_free (paramClean_free (h p (by simp))),
        paramList_occ rest (fun x hx => h x (by simp [hx]))]

theorem paramList_ns (l : List MSLParamDecl) (h : ∀ x ∈ l, paramClean x = true) :
    ∀ a ∈ l.map ppMSLParam, noStraddleS barrierToken a = true := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons p rest ih =>
    intro a ha
    simp only [List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ns_of_free (paramClean_free (h p (by simp)))
    · exact ih (fun x hx => h x (by simp [hx])) a ha

theorem sharedList_occ : ∀ (l : List MSLThreadgroupDecl),
    (∀ x ∈ l, sharedDeclClean x = true) →
    ((l.map ppMSLThreadgroupDecl).map barrierOccs).sum = 0
  | [], _ => rfl
  | d :: rest, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [barrierOccs_eq_zero_of_free (sharedDeclClean_free (h d (by simp))),
        sharedList_occ rest (fun x hx => h x (by simp [hx]))]

theorem sharedList_ns (l : List MSLThreadgroupDecl)
    (h : ∀ x ∈ l, sharedDeclClean x = true) :
    ∀ a ∈ l.map ppMSLThreadgroupDecl, noStraddleS barrierToken a = true := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons d rest ih =>
    intro a ha
    simp only [List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ns_of_free (sharedDeclClean_free (h d (by simp)))
    · exact ih (fun x hx => h x (by simp [hx])) a ha

/-- Syntactic cleanliness of a whole kernel declaration: the kernel name, every parameter,
    every shared declaration and every body statement. -/
def KernelTokenClean (k : MSLKernelDecl) : Bool :=
  fieldClean k.name && k.params.all paramClean && k.sharedDecls.all sharedDeclClean &&
    k.body.all stmtClean

/-- Number of barrier markers in the rendered MSL text of a kernel. -/
def mslTextBarrierCount (k : MSLKernelDecl) : Nat := barrierOccs (ppMSLKernel k)

/-- **The correspondence.**  A syntactically clean kernel renders exactly as many barrier
    markers as `mslBarrierCount` counts statements, at any nesting depth. -/
theorem mslTextBarrierCount_eq_of_clean {k : MSLKernelDecl} (h : KernelTokenClean k = true) :
    mslTextBarrierCount k = mslBarrierCount k := by
  obtain ⟨⟨⟨hn, hp⟩, hs⟩, hb⟩ := by simpa [KernelTokenClean, Bool.and_eq_true] using h
  have hpre : occFreeS barrierToken (ppMSLKernelSignaturePrefix k.name) = true :=
    free_app3 _ _ _ (by decide) hn (by decide)
  have hprens : noStraddleS barrierToken (ppMSLKernelSignaturePrefix k.name) = true :=
    ns_of_free hpre
  have hplns : ∀ a ∈ k.params.map ppMSLParam, noStraddleS barrierToken a = true :=
    paramList_ns k.params hp
  have hpl : barrierOccs (String.intercalate ",\n" (k.params.map ppMSLParam)) =
      ((k.params.map ppMSLParam).map barrierOccs).sum :=
    intercalate_occ' ",\n" _ (by decide) hplns
  have hpl0 : ((k.params.map ppMSLParam).map barrierOccs).sum = 0 := paramList_occ k.params hp
  have hslns : ∀ a ∈ k.sharedDecls.map ppMSLThreadgroupDecl,
      noStraddleS barrierToken a = true := sharedList_ns k.sharedDecls hs
  have hblns : ∀ a ∈ k.body.map (ppMSLStmt "    "),
      noStraddleS barrierToken a = true :=
    stmtList_ns "    " (by decide) k.body hb
  have hinn : barrierOccs (String.intercalate "\n"
        (k.sharedDecls.map ppMSLThreadgroupDecl ++ k.body.map (ppMSLStmt "    "))) =
      ((k.sharedDecls.map ppMSLThreadgroupDecl ++
        k.body.map (ppMSLStmt "    ")).map barrierOccs).sum := by
    refine intercalate_occ' "\n" _ (by decide) ?_
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hslns a ha
    · exact hblns a ha
  have hinn0 : ((k.sharedDecls.map ppMSLThreadgroupDecl ++
        k.body.map (ppMSLStmt "    ")).map barrierOccs).sum = mslBarrierCount k := by
    rw [List.map_append, List.sum_append, sharedList_occ k.sharedDecls hs]
    have hbody : ((k.body.map (ppMSLStmt "    ")).map barrierOccs).sum =
        (k.body.map stmtBarrierCount).sum :=
      stmtList_occ "    " (by decide) k.body hb
    rw [hbody]
    simp [mslBarrierCount]
  have hinner : noStraddleS barrierToken (String.intercalate "\n"
        (k.sharedDecls.map ppMSLThreadgroupDecl ++ k.body.map (ppMSLStmt "    "))) = true := by
    refine noStraddleS_intercalate' "\n" _ (by decide) ?_
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hslns a ha
    · exact hblns a ha
  have hplns' : noStraddleS barrierToken
      (String.intercalate ",\n" (k.params.map ppMSLParam)) = true :=
    noStraddleS_intercalate' ",\n" _ (by decide) hplns
  have zpre : barrierOccs (ppMSLKernelSignaturePrefix k.name) = 0 :=
    barrierOccs_eq_zero_of_free hpre
  have zmid : barrierOccs "\n) {\n" = 0 := by decide
  have zend : barrierOccs "\n}" = 0 := by decide
  simp only [mslTextBarrierCount, ppMSLKernel]
  have s4 := occs_split
    (ppMSLKernelSignaturePrefix k.name ++
      String.intercalate ",\n" (k.params.map ppMSLParam) ++ "\n) {\n" ++
      String.intercalate "\n" (k.sharedDecls.map ppMSLThreadgroupDecl ++
        k.body.map (ppMSLStmt "    "))) "\n}"
    (ns_app4 _ _ _ _ hprens hplns' (by decide) hinner)
  have s3 := occs_split
    (ppMSLKernelSignaturePrefix k.name ++
      String.intercalate ",\n" (k.params.map ppMSLParam) ++ "\n) {\n")
    (String.intercalate "\n" (k.sharedDecls.map ppMSLThreadgroupDecl ++
      k.body.map (ppMSLStmt "    ")))
    (ns_app3 _ _ _ hprens hplns' (by decide))
  have s2 := occs_split
    (ppMSLKernelSignaturePrefix k.name ++
      String.intercalate ",\n" (k.params.map ppMSLParam)) "\n) {\n"
    (ns_app2 _ _ hprens hplns')
  have s1 := occs_split (ppMSLKernelSignaturePrefix k.name)
    (String.intercalate ",\n" (k.params.map ppMSLParam)) hprens
  rw [s4, s3, s2, s1, zpre, hpl, hpl0, zmid, hinn, hinn0, zend]
  omega

/-- `stagedKernel` is syntactically clean. -/
theorem stagedKernel_tokenClean : KernelTokenClean stagedKernel = true := by decide

/-- `dropBarriers stagedKernel` is syntactically clean. -/
theorem dropBarriers_stagedKernel_tokenClean :
    KernelTokenClean (dropBarriers stagedKernel) = true := by decide

/-- **The lowered staged-stencil kernel renders exactly one barrier marker.** -/
theorem mslTextBarrierCount_stagedKernel : mslTextBarrierCount stagedKernel = 1 := by
  rw [mslTextBarrierCount_eq_of_clean stagedKernel_tokenClean]
  decide

/-- **The missing-barrier mutant renders no barrier marker at all.** -/
theorem mslTextBarrierCount_dropBarriers_stagedKernel :
    mslTextBarrierCount (dropBarriers stagedKernel) = 0 := by
  rw [mslTextBarrierCount_eq_of_clean dropBarriers_stagedKernel_tokenClean]
  decide

/-! ### 8. Per-op agreement between the emitted MSL and `evalPrimOp`

`evalLaneCode` (Gate 1) is an `LNIR0` interpreter, so `evalLaneCode_of_omniEval` never mentions
an MSL instruction.  This section supplies the missing link: for every op the Metal lowering
emits, the **real** MSL evaluator `evalMSLExpr` (`LeanNative/Metal/Eval.lean`) computes exactly
what `evalPrimOp` computes on the source operands, at the MSL type `lowerScalarTy` emits.

`.i1` is not lowered (`lowerScalarTy_i1`), so the lowering never emits MSL `bool`:
`maskForType .bool` is `if v = 0 then 0 else 1` while `ScalarTy.i1.clamp` is `v &&& 1`, and they
disagree on `.add` (`1 + 1` is `1` in MSL and `0` in `LNIR0`, `bool_add_disagrees`).  Every type
`lowerScalarTy` returns is therefore inside the agreement, with no side condition on `s`. -/

/-- `.i1` lanes are rejected: there is no MSL type for them. -/
theorem lowerScalarTy_i1 : lowerScalarTy .i1 = none := rfl

/-- Why `.i1` is rejected: MSL `bool` arithmetic saturates where `LNIR0` `i1` wraps. -/
theorem bool_add_disagrees :
    maskForType .bool (1#64 + 1#64) ≠ ScalarTy.i1.clamp (1#64 + 1#64) := by decide

/-- The lowering never emits an MSL `bool`. -/
theorem lowerScalarTy_ne_bool {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty) :
    mty ≠ .bool := by
  cases s <;> simp [lowerScalarTy] at hTy <;> subst hTy <;> decide

/-- At the MSL type `lowerScalarTy` emits, `maskForType` is `ScalarTy.clamp`. -/
theorem lowerScalarTy_ne_i1 {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (v : BitVec 64) : maskForType mty v = s.clamp v := by
  cases s
  all_goals simp [lowerScalarTy] at hTy
  all_goals subst hTy
  all_goals simp [maskForType, ScalarTy.clamp, ScalarTy.mask64]
  all_goals try rw [BitVec.and_assoc, BitVec.and_self]
  all_goals try rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from by decide,
    BitVec.and_allOnes]

/-- The usual-arithmetic-conversion facts the MSL evaluator needs at a lowered scalar type. -/
theorem lowerScalarTy_facts {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty) :
    promoteMSLArithType mty mty = mty ∧ mty.isVector = false ∧ mty.isFloat = false ∧
      mty.isSigned = false ∧ promoteMSLArithType mty .ulong = .ulong := by
  cases s
  all_goals simp [lowerScalarTy] at hTy
  all_goals subst hTy
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem mslCast_self {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (v : BitVec 64) : evalMSLCast mty mty v = .ok (maskForType mty v) := by
  cases s
  all_goals simp [lowerScalarTy] at hTy
  all_goals subst hTy
  all_goals simp [evalMSLCast, maskForType, MSLType.isSigned, MSLType.bitWidth]
  all_goals try rw [BitVec.and_assoc, BitVec.and_self]
  all_goals try rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from by decide,
    BitVec.and_allOnes]

theorem mslCast_ulong {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (v : BitVec 64) : evalMSLCast .ulong mty v = .ok (maskForType mty v) := by
  cases s
  all_goals simp [lowerScalarTy] at hTy
  all_goals subst hTy
  all_goals simp [evalMSLCast, maskForType, MSLType.isSigned, MSLType.bitWidth]
  all_goals try rw [BitVec.and_assoc, BitVec.and_self]
  all_goals try rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from by decide,
    BitVec.and_allOnes]

theorem mslCast_ulong_self (v : BitVec 64) : evalMSLCast .ulong .ulong v = .ok v := by
  simp [evalMSLCast, maskForType, MSLType.isSigned, MSLType.bitWidth]

/-- `evalTypedBin` at a lowered scalar type is the masked `BitVec` operation. -/
theorem mslTypedBin {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (op : MSLBin) (va vb : BitVec 64) :
    evalTypedBin mty op va vb = (match op with
      | .add => .ok (maskForType mty (va + vb))
      | .sub => .ok (maskForType mty (va - vb))
      | .mul => .ok (maskForType mty (va * vb))
      | .div => if vb == 0#64 then .divisionByZero else .ok (maskForType mty (va / vb))
      | .rem => if vb == 0#64 then .divisionByZero else .ok (maskForType mty (va % vb))) := by
  cases s
  all_goals simp [lowerScalarTy] at hTy
  all_goals subst hTy
  all_goals cases op <;> simp [evalTypedBin, maskForType]

/-- The shift amount `lowerPrimOp` emits (`b &&& s.shiftMask64`) is always in range for the
    MSL evaluator's `shiftOutOfRange` guard. -/
theorem shiftAmount_lt {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (b : BitVec 64) :
    (b &&& s.shiftMask64).toNat < mty.bitWidth ∧ mty.bitWidth ≠ 0 := by
  cases s
  · simp [lowerScalarTy] at hTy
  · simp [lowerScalarTy] at hTy
    subst hTy
    simp only [ScalarTy.shiftMask64, MSLType.bitWidth]
    refine ⟨?_, by decide⟩
    rw [BitVec.toNat_and]
    have h : (7#64 : BitVec 64).toNat = 7 := by decide
    rw [h]
    have h2 : b.toNat &&& 7 ≤ 7 := Nat.and_le_right
    omega
  · simp [lowerScalarTy] at hTy
    subst hTy
    simp only [ScalarTy.shiftMask64, MSLType.bitWidth]
    refine ⟨?_, by decide⟩
    rw [BitVec.toNat_and]
    have h : (15#64 : BitVec 64).toNat = 15 := by decide
    rw [h]
    have h2 : b.toNat &&& 15 ≤ 15 := Nat.and_le_right
    omega
  · simp [lowerScalarTy] at hTy
    subst hTy
    simp only [ScalarTy.shiftMask64, MSLType.bitWidth]
    refine ⟨?_, by decide⟩
    rw [BitVec.toNat_and]
    have h : (31#64 : BitVec 64).toNat = 31 := by decide
    rw [h]
    have h2 : b.toNat &&& 31 ≤ 31 := Nat.and_le_right
    omega
  · simp [lowerScalarTy] at hTy
    subst hTy
    simp only [ScalarTy.shiftMask64, MSLType.bitWidth]
    refine ⟨?_, by decide⟩
    rw [BitVec.toNat_and]
    have h : (63#64 : BitVec 64).toNat = 63 := by decide
    rw [h]
    have h2 : b.toNat &&& 63 ≤ 63 := Nat.and_le_right
    omega
  · simp [lowerScalarTy] at hTy

/-- **`add`.** The emitted `a + b` evaluates to `evalPrimOp (.add s)`. -/
theorem mslAdd_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.add (.var x) (.var y)) =
      .ok (s.clamp (ax + bx)) := by
  obtain ⟨hprom, hvec, _, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBin, inferExprType, hxt, hyt, hprom, hvec]
  rw [show (false && mty == mty) = false from by simp]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx, mslTypedBin hTy,
    lowerScalarTy_ne_i1 hTy]

/-- **`sub`.** The emitted `a - b` evaluates to `evalPrimOp (.sub s)`. -/
theorem mslSub_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.sub (.var x) (.var y)) =
      .ok (s.clamp (ax - bx)) := by
  obtain ⟨hprom, hvec, _, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBin, inferExprType, hxt, hyt, hprom, hvec]
  rw [show (false && mty == mty) = false from by simp]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx, mslTypedBin hTy,
    lowerScalarTy_ne_i1 hTy]

/-- **`mul`.** The emitted `a * b` evaluates to `evalPrimOp (.mul s)`. -/
theorem mslMul_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.mul (.var x) (.var y)) =
      .ok (s.clamp (ax * bx)) := by
  obtain ⟨hprom, hvec, _, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBin, inferExprType, hxt, hyt, hprom, hvec]
  rw [show (false && mty == mty) = false from by simp]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx, mslTypedBin hTy,
    lowerScalarTy_ne_i1 hTy]

/-- **`band`.** The emitted `a & b` evaluates to `evalPrimOp (.band s)`. -/
theorem mslBitAnd_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.bitAnd (.var x) (.var y)) =
      .ok (s.clamp (ax &&& bx)) := by
  obtain ⟨hprom, hvec, hfl, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBitwise, inferExprType, hxt, hyt, hprom, hvec, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx,
    lowerScalarTy_ne_i1 hTy]

/-- **`bor`.** The emitted `a | b` evaluates to `evalPrimOp (.bor s)`. -/
theorem mslBitOr_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.bitOr (.var x) (.var y)) =
      .ok (s.clamp (ax ||| bx)) := by
  obtain ⟨hprom, hvec, hfl, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBitwise, inferExprType, hxt, hyt, hprom, hvec, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx,
    lowerScalarTy_ne_i1 hTy]

/-- **`bxor`.** The emitted `a ^ b` evaluates to `evalPrimOp (.bxor s)`. -/
theorem mslBitXor_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } (.bitXor (.var x) (.var y)) =
      .ok (s.clamp (ax ^^^ bx)) := by
  obtain ⟨hprom, hvec, hfl, _, _⟩ := lowerScalarTy_facts hTy
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBitwise, inferExprType, hxt, hyt, hprom, hvec, hfl]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_self hTy, hax, hbx,
    lowerScalarTy_ne_i1 hTy]

/-- **`shl`.** The emitted `a << (b & s.shiftMask64)` evaluates to `evalPrimOp (.shl s)`, and
    the emitted mask keeps the amount inside the MSL evaluator's `shiftOutOfRange` guard. -/
theorem mslShl_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (_hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls }
        (.shl (.var x) (.bitAnd (.var y) (.immU64 s.shiftMask64))) =
      .ok (s.clamp (ax <<< (bx &&& s.shiftMask64))) := by
  obtain ⟨_, hvec, hfl, hsg, hpu⟩ := lowerScalarTy_facts hTy
  obtain ⟨hr, hw⟩ := shiftAmount_lt hTy bx
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBitwise, inferExprType, hxt, hyt, hpu]
  simp only [MSLType.isFloat, MSLType.isVector]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_ulong hTy, hbx, mslCast_ulong_self]
  simp only [show maskForType .ulong (bx &&& s.shiftMask64) = bx &&& s.shiftMask64 from rfl]
  simp only [finishShift, inferExprType, hxt, hfl, hvec, hsg]
  have h1 : (mty.bitWidth == 0) = false := by simp [hw]
  have h2 : ((bx &&& s.shiftMask64).toNat >= mty.bitWidth) = false := by
    have h3 : ¬ (mty.bitWidth ≤ (bx &&& s.shiftMask64).toNat) := Nat.not_le.mpr hr
    simp only [ge_iff_le, h3, Bool.false_eq_true]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  simp only [lowerScalarTy_ne_i1 hTy]
  rfl

/-- **`lshr`.** The emitted `a >> (b & s.shiftMask64)` evaluates to `evalPrimOp (.lshr s)`. -/
theorem mslLshr_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (x y : String) (ax bx : BitVec 64)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (_hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx) :
    evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls }
        (.shr (.var x) (.bitAnd (.var y) (.immU64 s.shiftMask64))) =
      .ok (s.clamp (ax >>> (bx &&& s.shiftMask64))) := by
  obtain ⟨_, hvec, hfl, hsg, hpu⟩ := lowerScalarTy_facts hTy
  obtain ⟨hr, hw⟩ := shiftAmount_lt hTy bx
  simp only [evalMSLExpr, evalExprWithCall, bindEval, hx, hy]
  simp only [finishBitwise, inferExprType, hxt, hyt, hpu]
  simp only [MSLType.isFloat, MSLType.isVector]
  simp only [Bool.false_eq_true, ↓reduceIte, mslCast_ulong hTy, hbx, mslCast_ulong_self]
  simp only [show maskForType .ulong (bx &&& s.shiftMask64) = bx &&& s.shiftMask64 from rfl]
  simp only [finishShift, inferExprType, hxt, hfl, hvec, hsg]
  have h1 : (mty.bitWidth == 0) = false := by simp [hw]
  have h2 : ((bx &&& s.shiftMask64).toNat >= mty.bitWidth) = false := by
    have h3 : ¬ (mty.bitWidth ≤ (bx &&& s.shiftMask64).toNat) := Nat.not_le.mpr hr
    simp only [ge_iff_le, h3, Bool.false_eq_true]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  simp only [lowerScalarTy_ne_i1 hTy]
  rfl

theorem scalarTy_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> decide

theorem evalPrimOp_add (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.add s) [.word s a, .word s b] h = some (.word s (s.clamp (a + b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_sub (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.sub s) [.word s a, .word s b] h = some (.word s (s.clamp (a - b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_mul (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.mul s) [.word s a, .word s b] h = some (.word s (s.clamp (a * b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_band (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.band s) [.word s a, .word s b] h = some (.word s (s.clamp (a &&& b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_bor (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.bor s) [.word s a, .word s b] h = some (.word s (s.clamp (a ||| b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_bxor (s : ScalarTy) (a b : BitVec 64) (h : Heap) :
    evalPrimOp (.bxor s) [.word s a, .word s b] h = some (.word s (s.clamp (a ^^^ b))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte]

theorem evalPrimOp_shl {s : ScalarTy} (a b : BitVec 64) (h : Heap) (ha : s.clamp a = a) :
    evalPrimOp (.shl s) [.word s a, .word s b] h =
      some (.word s (s.clamp (a <<< (b &&& s.shiftMask64)))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte, ha]

theorem evalPrimOp_lshr {s : ScalarTy} (a b : BitVec 64) (h : Heap) (ha : s.clamp a = a) :
    evalPrimOp (.lshr s) [.word s a, .word s b] h =
      some (.word s (s.clamp (a >>> (b &&& s.shiftMask64)))) := by
  simp only [evalPrimOp, scalarTy_beq_self s, Bool.true_and, ↓reduceIte, ha]

/-! #### 8.1. Local-store lemmas needed to lift §8 over the lane stream

`execNonBarrierStmt`'s `.varDecl` arm writes through `bindValue` → `MSLLocals.bindScalar` →
`setAssoc`/`setTypeAssoc`.  These four lemmas are the read-back facts the lane-stream lift
needs; they are stated here so the lift itself is a pure induction on `Code`. -/

theorem lookup_setAssoc_self : ∀ (l : List (String × BitVec 64)) (k : String) (v : BitVec 64),
    (MSLLocals.setAssoc l k v).lookup k = some v
  | [], k, v => by simp [MSLLocals.setAssoc]
  | (a, b) :: rest, k, v => by
    simp only [MSLLocals.setAssoc]
    by_cases h : a = k
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rw [List.lookup]; simp only [beq_self_eq_true]
    · have hb : (a == k) = false := beq_eq_false_iff_ne.mpr h
      have hc : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [List.lookup]; simp only [hc]
      exact lookup_setAssoc_self rest k v

theorem lookup_setAssoc_ne : ∀ (l : List (String × BitVec 64)) (k k' : String) (v : BitVec 64),
    k' ≠ k → (MSLLocals.setAssoc l k v).lookup k' = l.lookup k'
  | [], k, k', v, hne => by
    simp only [MSLLocals.setAssoc, List.lookup]
    cases hq : (k' == k)
    · rfl
    · exact absurd (beq_iff_eq.mp hq) hne
  | (a, b) :: rest, k, k', v, hne => by
    simp only [MSLLocals.setAssoc]
    by_cases h : a = k
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.lookup]
      have hc : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hc]
    · have hb : (a == k) = false := beq_eq_false_iff_ne.mpr h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hq : (k' == a)
      · exact lookup_setAssoc_ne rest k k' v hne
      · rfl

theorem lookupType_setTypeAssoc_self : ∀ (l : List (String × MSLType)) (k : String)
    (t : MSLType), (MSLLocals.setTypeAssoc l k t).lookup k = some t
  | [], k, t => by simp [MSLLocals.setTypeAssoc]
  | (a, b) :: rest, k, t => by
    simp only [MSLLocals.setTypeAssoc]
    by_cases h : a = k
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      rw [List.lookup]; simp only [beq_self_eq_true]
    · have hb : (a == k) = false := beq_eq_false_iff_ne.mpr h
      have hc : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [List.lookup]; simp only [hc]
      exact lookupType_setTypeAssoc_self rest k t

theorem lookupType_setTypeAssoc_ne : ∀ (l : List (String × MSLType)) (k k' : String)
    (t : MSLType), k' ≠ k → (MSLLocals.setTypeAssoc l k t).lookup k' = l.lookup k'
  | [], k, k', t, hne => by
    simp only [MSLLocals.setTypeAssoc, List.lookup]
    cases hq : (k' == k)
    · rfl
    · exact absurd (beq_iff_eq.mp hq) hne
  | (a, b) :: rest, k, k', t, hne => by
    simp only [MSLLocals.setTypeAssoc]
    by_cases h : a = k
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.lookup]
      have hc : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hc]
    · have hb : (a == k) = false := beq_eq_false_iff_ne.mpr h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hq : (k' == a)
      · exact lookupType_setTypeAssoc_ne rest k k' t hne
      · rfl

/-- Reading back a name just bound by `bindScalar`. -/
theorem lookup_bindScalar_self (ls : MSLLocals) (nm : String) (ty : MSLType) (v : BitVec 64) :
    (ls.bindScalar nm ty v).lookup? nm = some v := lookup_setAssoc_self ls.vars nm v

theorem lookupType_bindScalar_self (ls : MSLLocals) (nm : String) (ty : MSLType) (v : BitVec 64) :
    (ls.bindScalar nm ty v).lookupType? nm = some ty := lookupType_setTypeAssoc_self ls.types nm ty

theorem lookup_bindScalar_ne (ls : MSLLocals) (nm nm' : String) (ty : MSLType) (v : BitVec 64)
    (hne : nm' ≠ nm) : (ls.bindScalar nm ty v).lookup? nm' = ls.lookup? nm' :=
  lookup_setAssoc_ne ls.vars nm nm' v hne

theorem lookupType_bindScalar_ne (ls : MSLLocals) (nm nm' : String) (ty : MSLType) (v : BitVec 64)
    (hne : nm' ≠ nm) : (ls.bindScalar nm ty v).lookupType? nm' = ls.lookupType? nm' :=
  lookupType_setTypeAssoc_ne ls.types nm nm' ty hne

/-- **The per-op correspondence, uniformly over `lowerPrimOp`.**  Whatever `lowerPrimOp` emits
    for `op` at scalar type `s`, the MSL evaluator computes exactly the value `evalPrimOp`
    computes on the source operands. -/
theorem lowerPrimOp_agrees {s : ScalarTy} {mty : MSLType} (hTy : lowerScalarTy s = some mty)
    (g : MSLGroupState) (ls : MSLLocals) (op : PrimOp) (x y : String)
    (ax bx : BitVec 64) (h : Heap) (e : MSLExpr)
    (hx : ls.lookup? x = some ax) (hy : ls.lookup? y = some bx)
    (hxt : ls.lookupType? x = some mty) (hyt : ls.lookupType? y = some mty)
    (hax : maskForType mty ax = ax) (hbx : maskForType mty bx = bx)
    (he : lowerPrimOp op s [.var x, .var y] = some e) :
    ∃ v, evalPrimOp op [.word s ax, .word s bx] h = some (.word s v) ∧
      evalMSLExpr g { tid := ⟨0, 0, 0⟩, locals := ls } e = .ok v := by
  have hclamp : s.clamp ax = ax := by rw [← lowerScalarTy_ne_i1 hTy, hax]
  cases op <;> simp [lowerPrimOp] at he
  all_goals try (obtain ⟨rfl, rfl⟩ := he; first
    | exact ⟨_, evalPrimOp_add _ ax bx h, mslAdd_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_sub _ ax bx h, mslSub_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_mul _ ax bx h, mslMul_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_band _ ax bx h, mslBitAnd_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_bor _ ax bx h, mslBitOr_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_bxor _ ax bx h, mslBitXor_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_shl ax bx h hclamp,
        mslShl_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩
    | exact ⟨_, evalPrimOp_lshr ax bx h hclamp,
        mslLshr_agrees hTy g ls x y ax bx hx hy hxt hyt hax hbx⟩)

end LeanNative.Metal
