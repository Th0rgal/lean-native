import LeanNative.Semantics.PerceusCert

namespace LeanNative.Proofs.Lowering
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure

theorem replay_liveWeight_le_rc {ρ : LEnv} {h : Heap} {os : Owners} {p : PerceusCode}
    {r : CheckedRun ρ h p} (hr : replayPerceus ρ h os p = some r)
    {a : LeanNative.IR.Addr} {o : HeapObj} (ho : (a, o) ∈ h.cells) : liveWeight ρ h os a ≤ o.rc := by
  have hw : owned ρ h os = true := by
    cases he : owned ρ h os with
    | true => rfl
    | false => cases p <;> simp [replayPerceus, he, guard] at hr <;> cases hr
  simp only [owned, Bool.and_eq_true] at hw
  have hb := List.all_eq_true.mp hw.2 (a, o) ho
  exact of_decide_eq_true hb

theorem replay_countPtr_le_rc {ρ : LEnv} {h : Heap} {os : Owners} {p : PerceusCode}
    {r : CheckedRun ρ h p} (hr : replayPerceus ρ h os p = some r)
    {a : LeanNative.IR.Addr} {o : HeapObj} (ho : (a, o) ∈ h.cells) : countPtr ρ os a ≤ o.rc :=
  Nat.le_trans (Nat.le_add_right _ _) (replay_liveWeight_le_rc hr ho)

theorem perceusCert_sound {ρ : LEnv} {h : Heap} {m : MonoDecl} {p : PerceusCode}
    (hc : checkPerceusDecl ρ h m p = true) (prog : LProg) :
    ∃ env t, monoInputs ρ h = some env ∧ evalMonoCode env m.body = some t ∧
      LCNFEval prog ρ [] h p.impure (MonoImpureRel t) := by
  simp only [checkPerceusDecl, Bool.and_eq_true] at hc
  have hcheck := hc.2
  unfold checkPerceusCode at hcheck
  simp only [Bool.and_eq_true] at hcheck
  replace hcheck := hcheck.2
  cases he : monoInputs ρ h with
  | none => simp [he] at hcheck
  | some env =>
    cases hm : evalMonoCode env m.body with
    | none => simp [he, hm] at hcheck
    | some t =>
      cases hr : replayPerceus ρ h (ρ.map Prod.fst) p with
      | none => simp [he, hm, hr] at hcheck
      | some r =>
        refine ⟨env, t, rfl, hm, r.valid prog _ ?_⟩
        simpa [he, hm, hr, MonoImpureRel] using hcheck

namespace PerceusExamples
def x : Lean.FVarId := ⟨`x⟩
def y : Lean.FVarId := ⟨`y⟩
def z : Lean.FVarId := ⟨`z⟩
def t : Lean.FVarId := ⟨`t⟩
def cell (rc : Nat) : Heap := ⟨[(0, ⟨rc, 0, [.imm 5], []⟩)], 1⟩
def inputs : LEnv := [(x, .ptr 0), (y, .imm 7)]
def source : MonoDecl := ⟨`replace, [x, y], .ctor z 1 [y] (.ret z)⟩
def info : Lean.Compiler.LCNF.CtorInfo := { name := `R, cidx := 1, size := 1, usize := 0, ssize := 0 }
def target : PerceusCode := .resetReuse z t x info [y] (.ret z)
set_option maxHeartbeats 2000000


theorem exclusive_reuses : checkPerceusDecl inputs (cell 1) source target = true ∧
    (replayPerceus inputs (cell 1) [x, y] target).map (fun r => (r.result, r.finalHeap.nextAddr)) =
      some (.ptr 0, 1) := by cbv

theorem shared_allocates : checkPerceusDecl inputs (cell 2) source target = true ∧
    (replayPerceus inputs (cell 2) [x, y] target).map (fun r => (r.result, r.finalHeap.lookup? 0)) =
      some (.ptr 1, some ⟨1, 0, [.imm 5], []⟩) := by cbv

theorem fresh_allocates : checkPerceusDecl inputs (cell 1) source
    (.inc x (.dec x (.dec x (.ctor z info [y] (.ret z))))) = true := by
  cbv

theorem use_after_dec_rejected : checkPerceusCode inputs (cell 2) (.ret x) (.dec x (.ret x)) = false := by
  cbv

theorem aliased_reset_rejected : checkPerceusCode ((⟨`alias⟩, .ptr 0) :: inputs) (cell 1)
    source.body target = false := by cbv

def roundTrip (ty : Lean.Expr) : PerceusCode := .box y x (.const `UInt32 []) (.unbox z y ty (.ret z))
def wordInput : LEnv := [(x, .word .i32 257#64)]

theorem box_roundtrip : checkPerceusCode wordInput {} (.box y x .i32 (.unbox z y .i32 (.ret z)))
    (roundTrip (.const `UInt32 [])) = true := by cbv

theorem wrong_unbox_rejected : checkPerceusCode wordInput {} (.ret x)
    (roundTrip (.const `UInt8 [])) = false := by cbv
end PerceusExamples
end LeanNative.Proofs.Lowering
