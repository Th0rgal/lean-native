import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv

/-!
# `lnir_wp` Weakest-Precondition Tactic for `OmniEval` (`LeanNative.Proofs.WP`)

Provides deterministic, syntax-directed weakest-precondition stepping rules over `LNIR0.Code`
and the `lnir_wp` tactic macro combining ANF symbolic execution with `decide` and `omega`
on fixed-width word and arithmetic proof obligations.
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

theorem wp_ret {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {x : VarId} {v : Val}
    {Q : Val → Heap → Prop}
    (hx : env.lookup? x = some v) (hwf : valWellFormed h v = true) (hQ : Q v h) :
    OmniEval prog env jps h (.ret x) Q :=
  .ret hx hwf hQ

theorem wp_letLit {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {lit : Lit} {k : Code} {Q : Val → Heap → Prop}
    (hk : OmniEval prog (env.bind dst (evalLit lit)) jps h k Q) :
    OmniEval prog env jps h (.letLit dst ty lit k) Q :=
  .letLit hk

theorem wp_letOp {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val}
    {v : Val} {k : Code} {Q : Val → Heap → Prop}
    (hArgs : args.mapM env.lookup? = some argVals)
    (hOp : evalPrimOp op argVals h = some v)
    (hk : OmniEval prog (env.bind dst v) jps h k Q) :
    OmniEval prog env jps h (.letOp dst ty op args k) Q :=
  .letOp hArgs hOp hk

theorem wp_call_internal {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId} {argVals : List Val}
    {d : Decl} {calleeEnv : VarEnv} {k : Code} {Q : Val → Heap → Prop}
    (hArgs : args.mapM env.lookup? = some argVals)
    (hFn : prog.decls.find? (·.name == fn) = some d)
    (hBind : bindParamList d.params argVals [] = some calleeEnv)
    (hBody : OmniEval prog calleeEnv [] h d.body (fun v hMid => OmniEval prog (env.bind dst v) jps hMid k Q)) :
    OmniEval prog env jps h (.call dst ty fn args k) Q :=
  .callInternal hArgs hFn hBind hBody (fun _ _ hv => hv)

theorem wp_guard {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {cond : GuardCond} {fast refFallback : Code} {b : Bool} {Q : Val → Heap → Prop}
    (hCond : evalGuard cond env h = some b)
    (hFast : b = true → OmniEval prog env jps h fast Q)
    (hFall : b = false → OmniEval prog env jps h refFallback Q) :
    OmniEval prog env jps h (.guard cond fast refFallback) Q := by
  cases b with
  | true => exact .guardTrue hCond (hFast rfl)
  | false => exact .guardFalse hCond (hFall rfl)

/-- Step-by-step `OmniEval` weakest-precondition automation discharging scalar word & index obligations
    via `simp`, `decide`, and `omega`. -/
macro "lnir_wp_step" : tactic =>
  `(tactic|
    first
    | apply wp_letLit
    | (apply wp_letOp; (try rfl); (try rfl))
    | (apply wp_ret; (try rfl); (try rfl))
    | apply OmniEval.jp
    | (apply OmniEval.alloc; (try rfl); (try rfl); (try rfl))
    | (apply OmniEval.reuse; (try rfl); (try rfl); (try rfl); (try rfl))
    | (apply OmniEval.rcInc; (try rfl); (try rfl))
    | (apply OmniEval.rcDec; (try rfl); (try rfl))
    | (apply OmniEval.cases; (try rfl); (try rfl))
    | (apply OmniEval.jmp; (try rfl); (try rfl); (try rfl)))

/-- `BitVec` word algebra fallback for `lnir_wp`: strips full-width `&&& mask64` and
    discharges re-associated `^^^`/`&&&` identities in the pure kernel (no SAT solver). -/
private theorem bitvec_mask64_and (x : BitVec 64) :
    x &&& 18446744073709551615#64 = x := by
  have h : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [h, BitVec.and_allOnes]

private theorem bitvec_xor_self_assoc (a b c : BitVec 64) :
    a ^^^ b ^^^ (a ^^^ b ^^^ c) = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> exact fun _ => rfl

macro "lnir_wp" : tactic =>
  `(tactic|
    ((repeat lnir_wp_step);
     (try simp [VarEnv.lookup?, VarEnv.bind, evalLit, evalPrimOp, ScalarTy.clamp, ScalarTy.mask64,
                ScalarTy.shiftMask64, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell,
                ObsEquiv, observe, denote, denoteAux, denoteListAux]);
     (try simp only [bitvec_mask64_and]);
     (try first | rfl | decide | omega | exact bitvec_xor_self_assoc _ _ _)))

/-- Concrete `lnir_wp` witness (`decide`-backed): XOR swap in `LNIR0` returns swapped 64-bit words. -/
def xorSwapFirstCode : Code :=
  .letOp 2 (.scalar .i64) (.bxor .i64) [0, 1]
    (.letOp 3 (.scalar .i64) (.bxor .i64) [2, 1]
      (.letOp 4 (.scalar .i64) (.bxor .i64) [2, 3]
        (.ret 4)))

theorem xorSwapFirstCode_correct (prog : ProgEnv) (a b : BitVec 64) (h : Heap) :
    OmniEval prog [(0, .word .i64 a), (1, .word .i64 b)] [] h xorSwapFirstCode
      (fun v h' => v = .word .i64 b ∧ h' = h) := by
  unfold xorSwapFirstCode
  lnir_wp

end LeanNative.Proofs
