import LeanNative.Driver.Census
import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.OwnClosure2
import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Lowering.PipeLowerDecl

open Lean LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform
open LeanNative.Transform.PerceusReuse LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.Own

/-- Mirror of okCode returning the first failure (for diagnostics only). -/
partial def why (sig : Sig) (rt : Bool) (S : OSt) : Code → Option String
  | .letLit dst _ lit k => match fresh S dst (litInfo lit) with
    | some S' => why sig rt S' k
    | none => some s!"notfresh x{dst}"
  | .letOp dst _ op args k =>
    if !args.all (varU S) then some s!"letOp arg unusable {args.filter (!varU S ·)}" else
    (match (match op, args with
      | .copy, [x] => alias S dst x
      | .projObj _, [x] => (match lk S.1 x with
        | some c => fresh S dst (0, 3, c)
        | none => none)
      | .box _, _ | .fnAddr _, _ => fresh S dst (0, 4, 0)
      | _, _ => fresh S dst (0, 1, 0)) with
    | some S' => why sig rt S' k
    | none => some s!"letOp bind x{dst}")
  | .alloc dst _ objs scs k =>
    if !scs.all (fun e => varU S e.1) then some "alloc scalar unusable" else
    (match takeAll S objs with
    | some S1 => match fresh S1 dst (1, 0, 0) with
      | some S2 => why sig rt S2 k
      | none => some "alloc bind"
    | none => some s!"alloc field token {objs}")
  | .reuse _ _ _ _ _ _ => some "reuse"
  | .rcInc src n k =>
    if !varU S src then some s!"inc unusable x{src}" else (match give S src n with
    | some S' => why sig rt S' k
    | none => some "inc")
  | .rcDec src n k =>
    if !varU S src then some s!"dec unusable x{src}" else (match take S src n with
    | some S' => why sig rt S' k
    | none => some s!"dec token x{src}")
  | .call dst _ fn args k =>
    let sg := sig fn args.length
    if !args.all (varU S) then some s!"call {fn} arg unusable {args.filter (!varU S ·)}" else
    if sg.1.length != args.length then some s!"call arity {fn}" else
    (match payArgs S sg.1 args with
    | some S1 => if !argsBorrowOK S1 sg.1 args then some s!"call {fn} borrowed arg dies" else
      (match fresh S1 dst (if sg.2 then (0, 1, 0) else (1, 0, 0)) with
      | some S2 => why sig rt S2 k
      | none => some "call bind")
    | none => some s!"call {fn} pay {args} {sg.1.map (fun p => (p.ty == .obj, p.borrow))} np={args.map (varNonPtr S)}")
  | .cases sc alts d =>
    if !varU S sc then some s!"cases unusable x{sc}" else
    let r := alts.filterMap (fun a => match a with
      | .ctorAlt _ ob sb body =>
        match lk S.1 sc with
        | none => some "cases scrut"
        | some c => match bindFields S c ob with
          | none => some "cases bind"
          | some S1 => match bindScalars S1 sb with
            | none => some "cases bind"
            | some S2 => why sig rt S2 body
      | .litAlt _ body => why sig rt S body)
    match r with
    | e :: _ => some e
    | [] => match d with | some c => why sig rt S c | none => none
  | .jp id ps body k =>
    let rel := relevant S body
    let J' := (id, needOf S rel, ps, rel) :: S.2.2.filter (·.1 != id)
    match bindParams (S.1, restrict S rel, J') ps with
    | some Sb => match why sig rt Sb body with
      | some e => some s!"[in j{id}] {e}"
      | none => why sig rt (S.1, S.2.1, J') k
    | none => some "jp bind"
  | .jmp id args =>
    if !args.all (varU S) then some s!"jmp arg unusable" else
    (match S.2.2.find? (·.1 == id) with
    | some (_, need, ps, rel) => if ps.length != args.length then some "jmp arity" else
      (match payArgs S ps args with
      | some S1 => if !argsBorrowJmp S1 rel ps args then some s!"jmp j{id} borrowed arg not stable" else
        if need.all (fun e => decide (e.2 ≤ tokOf S1 e.1)) then none else some s!"jmp j{id} need {need} have {need.map (tokOf S1 ·.1)}"
      | none => some s!"jmp j{id} pay")
    | none => some "jmp unknown")
  | .guard cond f r =>
    if !cond.readVars.all (varU S) then some "guard" else
    match why sig rt S f with | some e => some e | none => why sig rt S r
  | .ret x => if !varU S x then some "ret unusable" else
    if (if rt then varNonPtr S x else (take S x 1).isSome) then none else some s!"ret x{x} rt={rt}"
  | .unreachable => none

partial def sites (ov : List VarId) : Code → Nat
  | .letLit d ty _ k => sites (setVarType ov d ty) k
  | .letOp d ty _ _ k => sites (setVarType ov d ty) k
  | .alloc d _ _ _ k | .reuse d _ _ _ _ k => sites (setVarType ov d .obj) k
  | .rcInc _ _ k => sites ov k
  | .rcDec s c k => (if fuses ov s c (perceusCode ov k) then 1 else 0) + sites ov k
  | .call d ty _ _ k => sites (setVarType ov d ty) k
  | .cases _ alts d => (alts.map (fun alt => match alt with
      | .ctorAlt _ ob sb b => sites ((sb.foldl (fun acc (v, s) => setVarType acc v (.scalar s)) (ob.foldl (fun acc v => setVarType acc v .obj) ov))) b
      | .litAlt _ b => sites ov b)).sum + (match d with | some c => sites ov c | none => 0)
  | .jp _ ps b k => sites (ps.foldl (fun acc p => setVarType acc p.id p.ty) ov) b + sites ov k
  | .guard _ f r => sites ov f + sites ov r
  | _ => 0

partial def varTys : Code → List (VarId × LNIRType)
  | .letLit d ty _ k | .letOp d ty _ _ k | .call d ty _ _ k => (d, ty) :: varTys k
  | .alloc d _ _ _ k | .reuse d _ _ _ _ k => (d, LNIRType.obj) :: varTys k
  | .rcInc _ _ k | .rcDec _ _ k => varTys k
  | .cases _ alts d => alts.flatMap (fun a => match a with
      | .ctorAlt _ ob sb b => ob.map (·, LNIRType.obj) ++ sb.map (fun (v, s) => (v, LNIRType.scalar s)) ++ varTys b
      | .litAlt _ b => varTys b) ++ (match d with | some c => varTys c | none => [])
  | .jp _ ps b k => ps.map (fun p => (p.id, p.ty)) ++ varTys b ++ varTys k
  | .guard _ f r => varTys f ++ varTys r
  | _ => []

partial def extCalls (m : LNIR0.Module) (tys : List (VarId × LNIRType)) : Code → List (String × Nat × Bool × List LNIRType)
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => extCalls m tys k
  | .call _ ty fn args k =>
    (if (m.decls.find? (·.name == fn)).isNone then
      [(fn, args.length, ty != .obj, args.map (fun a => ((tys.find? (·.1 == a)).map (·.2)).getD LNIRType.obj))] else []) ++ extCalls m tys k
  | .cases _ alts d => alts.flatMap (fun a => match a with | .ctorAlt _ _ _ b => extCalls m tys b | .litAlt _ b => extCalls m tys b) ++ (match d with | some c => extCalls m tys c | none => [])
  | .jp _ _ b k => extCalls m tys b ++ extCalls m tys k
  | .guard _ f r => extCalls m tys f ++ extCalls m tys r
  | _ => []

partial def extCallsAll : Code → List String
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => extCallsAll k
  | .call _ _ fn _ k => fn :: extCallsAll k
  | .cases _ alts d => alts.flatMap (fun a => match a with | .ctorAlt _ _ _ b => extCallsAll b | .litAlt _ b => extCallsAll b) ++ (match d with | some c => extCallsAll c | none => [])
  | .jp _ _ b k => extCallsAll b ++ extCallsAll k
  | .guard _ f r => extCallsAll f ++ extCallsAll r
  | _ => []


/-- At each fused site (in an accepted decl): are all in-scope join points' relevant classes still
    usable after the slot's token is spent? -/
partial def fsafe (sig : Sig) (S : OSt) (ov : List VarId) : Code → List Bool
  | .letLit dst ty lit k => match fresh S dst (litInfo lit) with
    | some S' => fsafe sig S' (setVarType ov dst ty) k
    | none => []
  | .letOp dst ty op args k =>
    (match (match op, args with
      | .copy, [x] => alias S dst x
      | .projObj _, [x] => (match lk S.1 x with
        | some c => fresh S dst (0, 3, c)
        | none => none)
      | .box _, _ | .fnAddr _, _ => fresh S dst (0, 4, 0)
      | _, _ => fresh S dst (0, 1, 0)) with
    | some S' => fsafe sig S' (setVarType ov dst ty) k
    | none => [])
  | .alloc dst _ objs _ k =>
    (match takeAll S objs with
    | some S1 => match fresh S1 dst (1, 0, 0) with
      | some S2 => fsafe sig S2 (setVarType ov dst .obj) k
      | none => []
    | none => [])
  | .reuse _ _ _ _ _ _ => []
  | .rcInc src n k => (match give S src n with
    | some S' => fsafe sig S' ov k
    | none => [])
  | .rcDec src n k => (match take S src n with
    | some S' =>
      let here := if fuses ov src n (perceusCode ov k) then
        [S'.2.2.all (fun e => e.2.2.2.all (usableL S'.2.1))] else []
      here ++ fsafe sig S' ov k
    | none => [])
  | .call dst ty fn args k =>
    let sg := sig fn args.length
    (match payArgs S sg.1 args with
    | some S1 => (match fresh S1 dst (if sg.2 then (0, 1, 0) else (1, 0, 0)) with
      | some S2 => fsafe sig S2 (setVarType ov dst ty) k
      | none => [])
    | none => [])
  | .cases sc alts d =>
    alts.flatMap (fun a => match a with
      | .ctorAlt _ ob sb body =>
        let ov1 := ob.foldl (fun acc v => setVarType acc v .obj) ov
        let ov2 := sb.foldl (fun acc (v, s) => setVarType acc v (.scalar s)) ov1
        match lk S.1 sc with
        | none => []
        | some c => match bindFields S c ob with
          | none => []
          | some S1 => match bindScalars S1 sb with
            | none => []
            | some S2 => fsafe sig S2 ov2 body
      | .litAlt _ body => fsafe sig S ov body) ++
    (match d with | some c => fsafe sig S ov c | none => [])
  | .jp id ps body k =>
    let rel := relevant S body
    let J' := (id, needOf S rel, ps, rel) :: S.2.2.filter (·.1 != id)
    (match bindParams (S.1, restrict S rel, J') ps with
    | some Sb => fsafe sig Sb (ps.foldl (fun acc p => setVarType acc p.id p.ty) ov) body
    | none => []) ++ fsafe sig (S.1, S.2.1, J') ov k
  | .guard _ f r => fsafe sig S ov f ++ fsafe sig S ov r
  | _ => []

partial def jpIds : Code → List JoinPointId
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => jpIds k
  | .cases _ alts d => alts.flatMap (fun a => match a with | .ctorAlt _ _ _ b => jpIds b | .litAlt _ b => jpIds b) ++ (match d with | some c => jpIds c | none => [])
  | .jp id _ b k => id :: jpIds b ++ jpIds k
  | .guard _ f r => jpIds f ++ jpIds r
  | _ => []

def mkExtSig (applyOwned : Bool) (m : LNIR0.Module) : Sig :=
  let calls := m.decls.flatMap (fun d => extCalls m (d.params.map (fun p => (p.id, p.ty)) ++ varTys d.body) d.body)
  fun fn n =>
    let (np, tys) := match calls.find? (·.1 == fn) with
      | some (_, _, b, t) => (b, t) | none => (false, List.replicate n LNIRType.obj)
    let owned := applyOwned && (fn.startsWith "lean_native_rt_apply")
    ((List.range n).map (fun i => ({ id := 0, ty := tys.getD i LNIRType.obj, borrow := !owned } : Param)), np)

/-- Calls in `c` that the first inlining round of `InlineCases` would inline (eligible callee found). -/
partial def isites (elig : List Decl) : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => isites elig k
  | .call _ ty fn args k =>
    (if (elig.find? (fun d => d.name == fn && !d.recursive && d.params.length == args.length && d.retTy == ty)).isSome
      then 1 else 0) + isites elig k
  | .cases _ alts d =>
    alts.foldl (fun acc a => acc + match a with | .ctorAlt _ _ _ b => isites elig b | .litAlt _ b => isites elig b) 0
      + (match d with | some c => isites elig c | none => 0)
  | .jp _ _ b k => isites elig b + isites elig k
  | .guard _ f r => isites elig f + isites elig r
  | _ => 0

partial def reuses : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => reuses k
  | .reuse _ _ _ _ _ k => 1 + reuses k
  | .cases _ alts d => alts.foldl (fun a alt => a + match alt with | .ctorAlt _ _ _ b => reuses b | .litAlt _ b => reuses b) 0 + (match d with | some c => reuses c | none => 0)
  | .jp _ _ b k => reuses b + reuses k
  | .guard _ f r => reuses f + reuses r
  | _ => 0

partial def calleesD : Code → List String
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => calleesD k
  | .call _ _ f _ k => f :: calleesD k
  | .cases _ alts d => alts.foldl (fun a alt => a ++ match alt with | .ctorAlt _ _ _ b => calleesD b | .litAlt _ b => calleesD b) [] ++ (match d with | some c => calleesD c | none => [])
  | .jp _ _ b k => calleesD b ++ calleesD k
  | .guard _ f r => calleesD f ++ calleesD r
  | _ => []

open LeanNative.Proofs.Lowering.LowerSim in
def report (name : String) (raw : LNIR0.Module) (_verbose : Bool) : IO Unit := do
  let m := raw
  let m2 := UnboxScalarTuple.runModule (InlineCases.runModule m)
  let mo := (optimizeModule m).1
  for ao in [false] do
    let ext0 := mkExtSig ao m
    let sig := sigOf ext0 m
    let sig2 := sigOf ext0 m2
    let ok2 (fn : String) : Bool := match m2.decls.find? (·.name == fn) with
      | some d2 => okDecl sig2 d2 && decOK d2.body
      | none => false
    let frag1 := m.decls.filter (fun d => okDecl sig d && decOK d.body)
    let frag := frag1.filter (fun d => ok2 d.name)
    let mut cS : List String := frag.map (·.name)
    for _ in [0:m.decls.length + 1] do
      cS := cS.filter (fun fn => (match m.decls.find? (·.name == fn) with
        | some d => callsIn (inOrExt m cS) d.body
        | none => false) && (match m2.decls.find? (·.name == fn) with
        | some d => callsIn (inOrExt m2 cS) d.body
        | none => false))
    let okA := LeanNative.Proofs.Passes.InlOwn.pipeOwnOK ext0 m cS
    let aS := if okA then cS else []
    -- whole-module chain (the theorem as stated)
    let whole := pipeLowerOK ext0 m aS
    -- Track B side on the optimized module, per declaration (callee-closed submodule methodology)
    let lfOK (d : LNIR0.Decl) : Bool := lfCode d.body && d.retTy != .obj && d.params.all (·.ty != .obj)
    let bOK := mo.decls.filter fun d => lfOK d && tCode (fun _ => true) (fun _ => true) d.body
    let mut T := bOK.map (·.name)
    for _ in [0:mo.decls.length + 1] do
      T := T.filter fun n => match mo.decls.find? (·.name == n) with
        | some d => (calleesD d.body).all (T.contains ·)
        | none => false
    let sub : LNIR0.Module := { mo with decls := mo.decls.filter (T.contains ·.name), externSigs := [] }
    let subOK := callModOK sub && (lowerModuleFrag sub).isSome
    let bNames := if subOK then T else []
    let chain := aS.filter (bNames.contains ·)
    -- per-declaration theorem (#165): pipeLowerFnOK, components shared, then re-checked directly
    let perFn := m.decls.filter fun d =>
      let T := closeOver d.name mo
      let sub := subOf mo T
      aS.contains d.name && T.contains d.name && okA && closedB T mo && callModOK sub && (lowerModuleFrag sub).isSome
    let direct := perFn.filter fun d => pipeLowerFnOK ext0 m aS d.name
    IO.println s!"{name}: decls={m.decls.length} trackA_S={aS.length} wholeModule_pipeLowerOK={whole} chain(A∩B, old method)={chain.length} pipeLowerFnOK={perFn.length} (direct recheck {direct.length}) names={perFn.map (·.name)}"

def runOne (file modStr : String) (v : Bool) : IO Unit := do
  let modName := LeanNative.Driver.Census.parseModuleName modStr
  try
    let raw ← LeanNative.Driver.BuildExe.withElaboratedFile file modName do
      let (rawMod, _) ← LeanNative.IR.LCNFIngest.ingestLocalImpureModule modName.toString ""
      return rawMod
    report modStr raw v
  catch e => IO.println s!"{modStr}: ERROR {e}"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  match args with
  | [f, m] => runOne f m false
  | [f, m, _] => runOne f m true
  | _ => IO.println "usage: cov file mod"
