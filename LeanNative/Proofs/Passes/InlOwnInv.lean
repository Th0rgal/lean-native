import LeanNative.Proofs.Passes.InlOwnRel

/-!
# The inlining simulation motive (`LeanNative.Proofs.Passes.InlOwnInv`)

Inlining copies call arguments (`dst := copy a`), and `copy` needs a well-formed value
(`InlineDanglingReject`). The simulation therefore runs under a reference-side invariant
`I F env jps h c` with frame postcondition `Po F`, closed under every `OmniEval` rule (`InvOK`)
and giving well-formed arguments at every call. `InlOwnOwn` instantiates it with the
ownership invariant.

`IMotive` is what the simulation proves for one reference evaluation: every related optimized
state evaluates `modeCode M (ic n decls nv nj vo jo c).1`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (EnvSub shiftPs)

/-- Scalar-field arguments, as `OmniEval.alloc` reads them. -/
def scalarVals (env : VarEnv) (ss : List (VarId × ScalarTy)) : Option (List (ScalarTy × BitVec 64)) :=
  ss.mapM (fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none)

variable {Fr : Type}

/-- **The reference invariant is closed under evaluation**, and calls get well-formed arguments. -/
def InvOK (prog : ProgEnv) (I : Fr → VarEnv → JPEnv → Heap → Code → Prop) (Po : Fr → Val → Heap → Prop) :
    Prop :=
  (∀ F env jps h x v, I F env jps h (.ret x) → env.lookup? x = some v → Po F v h) ∧
  (∀ F env jps h d t l k, I F env jps h (.letLit d t l k) → I F (env.bind d (evalLit l)) jps h k) ∧
  (∀ F env jps h d t op as k vs v, I F env jps h (.letOp d t op as k) → as.mapM env.lookup? = some vs →
    evalPrimOp op vs h = some v → I F (env.bind d v) jps h k) ∧
  (∀ F env jps h h' d tag os ss k ovs sps v, I F env jps h (.alloc d tag os ss k) →
    os.mapM env.lookup? = some ovs → scalarVals env ss = some sps → heapAlloc h tag ovs sps = some (v, h') →
    I F (env.bind d v) jps h' k) ∧
  (∀ F env jps h h' d sl slv tag os ss k ovs sps v, I F env jps h (.reuse d sl tag os ss k) →
    env.lookup? sl = some slv → os.mapM env.lookup? = some ovs → scalarVals env ss = some sps →
    heapReuse h slv tag ovs sps = some (v, h') → I F (env.bind d v) jps h' k) ∧
  (∀ F env jps h h' s m k v, I F env jps h (.rcInc s m k) → env.lookup? s = some v →
    heapRcInc h v m = some h' → I F env jps h' k) ∧
  (∀ F env jps h h' s m k v, I F env jps h (.rcDec s m k) → env.lookup? s = some v →
    heapRcDec h v m = some h' → I F env jps h' k) ∧
  (∀ F env jps h d t fn as k vs, I F env jps h (.call d t fn as k) → as.mapM env.lookup? = some vs →
    ∀ v ∈ vs, valWellFormed h v = true) ∧
  (∀ F env jps h d t fn as k vs dd ce, I F env jps h (.call d t fn as k) → as.mapM env.lookup? = some vs →
    prog.decls.find? (·.name == fn) = some dd → bindParamList dd.params vs [] = some ce →
    ∃ F', I F' ce [] h dd.body ∧ ∀ v h', Po F' v h' → I F (env.bind d v) jps h' k) ∧
  (∀ F env jps h d t fn as k vs Qx, I F env jps h (.call d t fn as k) → as.mapM env.lookup? = some vs →
    prog.decls.find? (·.name == fn) = none → prog.extCall fn vs h Qx →
    ∃ Qy, prog.extCall fn vs h Qy ∧ ∀ v h', Qy v h' → Qx v h' ∧ I F (env.bind d v) jps h' k) ∧
  (∀ F env jps h s alts df sv env' br, I F env jps h (.cases s alts df) → env.lookup? s = some sv →
    matchCases sv h env alts df = some (env', br) → I F env' jps h br) ∧
  (∀ F env jps h i ps b k, I F env jps h (.jp i ps b k) →
    I F env (.mk i ps env jps b :: jps.filter (·.id != i)) h k) ∧
  (∀ F env jps h i as vs ps ce cj b env', I F env jps h (.jmp i as) → as.mapM env.lookup? = some vs →
    jps.find? (·.id == i) = some (.mk i ps ce cj b) → bindParamList ps vs ce = some env' →
    ∃ F', I F' env' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b ∧ ∀ v h', Po F' v h' → Po F v h') ∧
  (∀ F env jps h g f r, I F env jps h (.guard g f r) →
    (evalGuard g env h = some true → I F env jps h f) ∧ (evalGuard g env h = some false → I F env jps h r))

/-- **The inlining simulation motive** for one reference evaluation of `c` from `(envR, jpsR, h)`. -/
def IMotive (progR progO : ProgEnv) (I : Fr → VarEnv → JPEnv → Heap → Code → Prop)
    (Po : Fr → Val → Heap → Prop) (envR : VarEnv) (jpsR : JPEnv) (h : Heap) (c : Code)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ (F : Fr) (n : Nat) (decls : List Decl) (nv nj vo jo JB L : Nat) (M : Mode) (envO : VarEnv)
    (jpsO : JPEnv) (envS : VarEnv) (jpsS : JPEnv) (Qo : Val → Heap → Prop) (c' : Code),
    I F envR jpsR h c → Canon progR decls → EnvSub vo envR envO → DomLt vo nv envR →
    c.maxVar + vo < nv → c.maxJp + jo < JB → JB ≤ nj → L ≤ vo → L ≤ nv →
    (∀ e ∈ jpsO, e.id < nj ∨ (ic n decls nv nj vo jo c).2.2 ≤ e.id) →
    JsR progR vo jo JB M L envS jpsS jpsR jpsO → ModeAt M L envS jpsS envO jpsO →
    JFresh M (ic n decls nv nj vo jo c).2.2 →
    Resume progO M L envS jpsS (fun v h => Q v h ∧ Po F v h) Qo →
    modeCode M (ic n decls nv nj vo jo c).1 = some c' → OmniEval progO envO jpsO h c' Qo

end LeanNative.Proofs.Passes.InlOwn
