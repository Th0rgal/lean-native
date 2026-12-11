import LeanNative.Driver.Census
import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.OwnClosure2
import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Lowering.PipeLowerDecl
import LeanNative.Proofs.Lowering.ObjPipe
import LeanNative.Proofs.Lowering.ObjMemFrame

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
mutual
partial def tX (dflt jpok : Bool) (cl : String → Bool) (tp : LNIRType → Bool) : Code → Bool
  | .ret _ => true
  | .letLit _ ty (.word _ _) k => tp ty && tX dflt jpok cl tp k
  | .letLit _ ty .unit k => tp ty && tX dflt jpok cl tp k
  | .letOp _ ty op args k => opOK op args && tp ty && tX dflt jpok cl tp k
  | .guard g f r => gSimple g && tX dflt jpok cl tp f && tX dflt jpok cl tp r
  | .cases _ alts none => !alts.isEmpty && tAX dflt jpok cl tp alts
  | .cases _ alts (some d) => dflt && !alts.isEmpty && tAX dflt jpok cl tp alts && tX dflt jpok cl tp d
  | .call _ ty f _ k => cl f && tp ty && ty != .unit && !f.startsWith "lean_native_rt_" && tX dflt jpok cl tp k
  | .jp _ ps b k => jpok && ps.all (fun p => tp p.ty) && tX dflt jpok cl tp b && tX dflt jpok cl tp k
  | .jmp _ _ => jpok
  | _ => false
partial def tAX (dflt jpok : Bool) (cl : String → Bool) (tp : LNIRType → Bool) : List (Alt Code) → Bool
  | [] => true
  | .litAlt (.word _ _) b :: r => tX dflt jpok cl tp b && tAX dflt jpok cl tp r
  | _ :: _ => false
end

mutual
partial def rX (jpok : Bool) (P : String → Bool) : Code → Bool
  | .ret _ => true
  | .unreachable => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => rX jpok P k
  | .call _ _ f _ k => P f && rX jpok P k
  | .cases _ alts none => rAX jpok P alts
  | .cases _ alts (some c) => rAX jpok P alts && rX jpok P c
  | .guard _ f r => rX jpok P f && rX jpok P r
  | .jp _ _ b k => jpok && rX jpok P b && rX jpok P k
  | .jmp .. => jpok
partial def rAX (jpok : Bool) (P : String → Bool) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: r => rX jpok P b && rAX jpok P r
  | .litAlt _ b :: r => rX jpok P b && rAX jpok P r
end

open LeanNative.Proofs.Lowering.LowerSim in
def callModOKX (dflt jpok : Bool) (m : LNIR0.Module) : Bool :=
  lfModule m && tyInj (modTys m) && m.decls.all fun d =>
    tX dflt jpok (before (topo m) d.name) (fun t => decide (t ∈ modTys m)) d.body &&
    d.params.all (fun p => decide (p.ty ∈ modTys m)) && decide (d.retTy ∈ modTys m) &&
    decide ((topo m).idxOf d.name < (topo m).length) && !d.name.startsWith "llvm."

open LeanNative.Proofs.Lowering.LowerSim in
def closedBX (jpok : Bool) (P : String → Bool) (m : LNIR0.Module) (T : List String) : Bool :=
  T.all fun n => match m.decls.find? (·.name == n) with
    | some d => rX jpok P d.body
    | none => true



open LeanNative.Proofs.Lowering.LowerSim in
partial def feats : Code → List String
  | .letLit _ _ (.word _ _) k => feats k
  | .letLit _ _ .unit k => feats k
  | .letLit _ _ (.imm _) k => "imm" :: feats k
  | .letOp _ _ op args k =>
    (if lfOp op then (if opOK op args then [] else ["scalarop-shape"]) else
      [((repr op).pretty.takeWhile (· != ' ')).toString]) ++ feats k
  | .alloc _ _ objs scs k =>
    (if objs.isEmpty && scs.isEmpty then ["alloc0"] else []) ++ (if objs.isEmpty then [] else ["allocObjs"]) ++
      (if scs.isEmpty then [] else ["allocScalars"]) ++ feats k
  | .reuse _ _ _ _ _ k => "reuse" :: feats k
  | .rcInc _ _ k | .rcDec _ _ k => "rc" :: feats k
  | .call _ ty f _ k => (if f.startsWith "lean_native_rt_" then ["rt:" ++ f] else []) ++
      (if ty == .unit then ["call-unit"] else []) ++ feats k
  | .cases _ alts d =>
    (if alts.isEmpty then ["cases-empty"] else []) ++
    alts.flatMap (fun a => match a with
      | .litAlt (.word _ _) b => feats b
      | .litAlt _ b => "casesLit" :: feats b
      | .ctorAlt _ _ _ b => "casesCtor" :: feats b) ++
    (match d with | some c => "default" :: feats c | none => [])
  | .jp _ _ b k => "jp" :: feats b ++ feats k
  | .jmp .. => ["jp"]
  | .guard g f r => (if gSimple g then [] else ["guard-nonsimple"]) ++ feats f ++ feats r
  | .ret _ => []
  | .unreachable => ["unreachable"]

/-- call ordering / type membership only (instruction kinds ignored). -/
partial def tZ (cl : String → Bool) (tp : LNIRType → Bool) : Code → Bool
  | .letLit _ ty _ k | .letOp _ ty _ _ k => tp ty && tZ cl tp k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => tZ cl tp k
  | .call _ ty f _ k => (f.startsWith "lean_native_rt_" || cl f) && tp ty && tZ cl tp k
  | .cases _ alts d => alts.all (fun a => match a with | .litAlt _ b => tZ cl tp b | .ctorAlt _ _ _ b => tZ cl tp b) &&
      (match d with | some c => tZ cl tp c | none => true)
  | .jp _ _ b k => tZ cl tp b && tZ cl tp k
  | .guard _ f r => tZ cl tp f && tZ cl tp r
  | _ => true

def topoX (m : LNIR0.Module) : List String :=
  (List.range (m.decls.length + 1)).foldl (fun acc _ =>
    acc ++ ((m.decls.filter fun d => !acc.contains d.name &&
      ((extCallsAll d.body).filter (!·.startsWith "lean_native_rt_")).all (acc.contains ·)).map (·.name)).eraseDups) []

open LeanNative.Proofs.Lowering.LowerSim in
def modTysX (m : LNIR0.Module) : List LNIRType :=
  m.decls.flatMap fun d => d.retTy :: d.params.map (·.ty) ++ (varTys d.body).map (·.2)

open LeanNative.Proofs.Lowering.LowerSim in
def structOK (m : LNIR0.Module) : Bool :=
  m.decls.all fun d =>
    tZ (before (topoX m) d.name) (fun t => decide (t ∈ modTysX m)) d.body &&
    decide ((topoX m).idxOf d.name < (topoX m).length) && !d.name.startsWith "llvm."

partial def shp : Code → String
  | .ret x => s!"ret x{x}"
  | .letLit d ty l k => s!"lit x{d}:{repr ty}={repr l}; " ++ shp k
  | .letOp d ty op args k => s!"op x{d}:{repr ty}={repr op}{args}; " ++ shp k
  | .alloc d t objs scs k => s!"alloc x{d} tag{t} {objs} {scs.map (fun p => (p.1, repr p.2))}; " ++ shp k
  | .rcDec x n k => s!"dec x{x} {n}; " ++ shp k
  | .rcInc x n k => s!"inc x{x} {n}; " ++ shp k
  | .call d ty f args k => s!"call x{d}:{repr ty}={f}{args}; " ++ shp k
  | _ => "OTHER"


open LeanNative.Proofs.Lowering.ObjRel in
partial def whyO : Code → String
  | .ret _ => "ok"
  | .letLit _ _ (.word _ _) k => whyO k
  | .letLit _ _ .unit k => whyO k
  | .letLit _ _ (.imm _) k => whyO k
  | .letOp _ _ op args k => if oOK op args then whyO k else s!"op:{((repr op).pretty.splitOn " ").head!}"
  | .rcDec _ _ k => whyO k
  | .rcInc _ _ _ => "inc"
  | .call _ _ f _ _ => if f.startsWith "lean_native_rt_" then s!"rtcall:{f}" else "call"
  | .alloc _ _ objs scs k => if decide (objs.length * 8 + 8 * scs.length < 2 ^ 31) then (if pCodeO k then "ok" else "alloc-tail") else "alloc-big"
  | .reuse .. => "reuse"
  | .cases .. => "cases"
  | .jp .. => "jp"
  | .jmp .. => "jmp"
  | .guard .. => "guard"
  | .unreachable => "unreachable"

open LeanNative.Proofs.Lowering.LowerSim in
def report (name : String) (raw : LNIR0.Module) (_verbose : Bool) : IO Unit := do
  let m := raw
  let m2 := UnboxScalarTuple.runModule (InlineCases.runModule m)
  let mo := (optimizeModule m).1
  let ext0 := mkExtSig false m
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
  for d in mo.decls do
    let T := closeOver d.name mo
    let sub := subOf mo T
    let llo := LeanNative.Backend.LLVMLower.lowerModuleChecked sub
    let okf : String → Bool := fun f => f != d.name && (match mo.decls.find? (·.name == f), llo with
      | some g, some ll => g.retTy != .obj && g.params.all (·.ty != .obj) &&
          (match ll.fns.find? (·.name == f) with
           | some fn => LeanNative.Proofs.Lowering.ObjRel.memFreeFn (fun h => (mo.decls.find? (·.name == h)).isSome) fn
           | none => false)
      | _, _ => false)
    if !LeanNative.Proofs.Lowering.ObjRel.sCodeO (fun _ => false) d.body && LeanNative.Proofs.Lowering.ObjRel.sCodeO okf d.body then
      IO.println s!"CALLOBJ|{name}|{d.name}|inSrc={(m.decls.find? (·.name == d.name)).isSome}|low={llo.isSome}"
    IO.println s!"WHY|{name}|{d.name}|{whyO d.body}"
    if LeanNative.Proofs.Lowering.ObjRel.sCodeO (fun _ => false) d.body then
      let ok := LeanNative.Proofs.Lowering.ObjRel.pipeLowerFnObjOK ext0 m cS d.name
      IO.println s!"OBJ|{name}|{d.name}|inSrc={(m.decls.find? (·.name == d.name)).isSome}|ok={ok}"
  for d in m.decls do
    let T := closeOver d.name mo
    let sub := subOf mo T
    let fs := (sub.decls.flatMap (fun x => feats x.body ++
      (if x.retTy == .obj || x.params.any (·.ty == .obj) then ["objsig"] else []))).eraseDups
    let fsSelf := match mo.decls.find? (·.name == d.name) with
      | some x => (feats x.body).eraseDups | none => ["missing"]
    let a := aS.contains d.name
    let gate := T.contains d.name && closedBX true (fun f => T.contains f || f.startsWith "lean_native_rt_") mo T && structOK sub
    let low := (LeanNative.Backend.LLVMLower.lowerModuleChecked sub).isSome
    let cb := closedBX true (fun f => T.contains f || f.startsWith "lean_native_rt_") mo T
    let tyi := tyInj (modTysX sub)
    let ext := (sub.decls.flatMap (fun x => extCallsAll x.body)).filter (fun f => !T.contains f && !f.startsWith "lean_native_rt_")
    IO.println s!"ROW|{name}|{d.name}|A={a}|gate={gate}|low={low}|cb={cb}|tyi={tyi}|st={structOK sub}|ext={ext.eraseDups}|feats={fs}|self={fsSelf}"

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
