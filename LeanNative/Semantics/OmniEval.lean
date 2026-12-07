import LeanNative.Semantics.HeapAndPrim

/-!
# Clean-Room Big-Step `OmniEval` Omni-Semantics (`LeanNative.Semantics.OmniEval`)

Single ~125-LOC Charguéraud big-step omni-semantics relation `OmniEval prog env jps h code Q`:
starting from `(env, jps, h)`, executing `code` encounters zero undefined behavior, terminates, and
every reachable outcome `(val, h')` satisfies postcondition `Q val h'`.
`Code.unreachable` intentionally has zero introduction constructors (`OmniEval ... .unreachable Q ↔ False`).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

structure ProgEnv where
  decls   : List Decl := []
  extCall : String → List Val → Heap → (Val → Heap → Prop) → Prop := fun _ _ _ _ => False

/-- Big-step omni-semantics of `LNIR0`. -/
inductive OmniEval (prog : ProgEnv) : VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop where
  | ret {env jps h x v Q} :
      env.lookup? x = some v →
      valWellFormed h v = true →
      Q v h →
      OmniEval prog env jps h (.ret x) Q
  | letLit {env jps h dst ty lit k Q} :
      OmniEval prog (env.bind dst (evalLit lit)) jps h k Q →
      OmniEval prog env jps h (.letLit dst ty lit k) Q
  | letOp {env jps h dst ty op args argVals v k Q} :
      args.mapM env.lookup? = some argVals →
      evalPrimOp op argVals h = some v →
      OmniEval prog (env.bind dst v) jps h k Q →
      OmniEval prog env jps h (.letOp dst ty op args k) Q
  | alloc {env jps h h' dst tag objs scalars objVals scPairs v k Q} :
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapAlloc h tag objVals scPairs = some (v, h') →
      OmniEval prog (env.bind dst v) jps h' k Q →
      OmniEval prog env jps h (.alloc dst tag objs scalars k) Q
  | reuse {env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q} :
      env.lookup? slot = some slotVal →
      objs.mapM env.lookup? = some objVals →
      scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
      heapReuse h slotVal tag objVals scPairs = some (v, h') →
      OmniEval prog (env.bind dst v) jps h' k Q →
      OmniEval prog env jps h (.reuse dst slot tag objs scalars k) Q
  | rcInc {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcInc h v n = some h' →
      OmniEval prog env jps h' k Q →
      OmniEval prog env jps h (.rcInc src n k) Q
  | rcDec {env jps h h' src v n k Q} :
      env.lookup? src = some v →
      heapRcDec h v n = some h' →
      OmniEval prog env jps h' k Q →
      OmniEval prog env jps h (.rcDec src n k) Q
  | callInternal {env jps h dst ty fn args argVals d calleeEnv k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      prog.decls.find? (·.name == fn) = some d →
      bindParamList d.params argVals [] = some calleeEnv →
      OmniEval prog calleeEnv [] h d.body Qmid →
      (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) jps hMid k Q) →
      OmniEval prog env jps h (.call dst ty fn args k) Q
  | callExtern {env jps h dst ty fn args argVals k Q Qmid} :
      args.mapM env.lookup? = some argVals →
      prog.decls.find? (·.name == fn) = none →
      prog.extCall fn argVals h Qmid →
      (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) jps hMid k Q) →
      OmniEval prog env jps h (.call dst ty fn args k) Q
  | cases {env jps h scrut scrutVal alts default? env' branch Q} :
      env.lookup? scrut = some scrutVal →
      matchCases scrutVal h env alts default? = some (env', branch) →
      OmniEval prog env' jps h branch Q →
      OmniEval prog env jps h (.cases scrut alts default?) Q
  | jp {env jps h id params body k Q} :
      OmniEval prog env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k Q →
      OmniEval prog env jps h (.jp id params body k) Q
  | jmp {env jps h id args argVals params capEnv capJps body env' Q} :
      args.mapM env.lookup? = some argVals →
      jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) →
      bindParamList params argVals capEnv = some env' →
      OmniEval prog env' (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q →
      OmniEval prog env jps h (.jmp id args) Q
  | guardTrue {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some true →
      OmniEval prog env jps h fast Q →
      OmniEval prog env jps h (.guard cond fast refFallback) Q
  | guardFalse {env jps h cond fast refFallback Q} :
      evalGuard cond env h = some false →
      OmniEval prog env jps h refFallback Q →
      OmniEval prog env jps h (.guard cond fast refFallback) Q

end LeanNative.Semantics
