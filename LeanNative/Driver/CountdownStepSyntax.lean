import LeanNative.Driver.CountdownAttributes

/-! Conservative source syntax for local countdown helpers. A fresh, bounded
source observation must precede inspection. Standard instances are matched
syntactically in the externally pinned environment. -/
namespace LeanNative.Countdown.StepSyntax
open Lean

abbrev Helpers := List (Name × Nat)

private def wordTy := mkConst ``UInt64

private def arity : Expr → Option Nat
  | .forallE _ ty rest .default => do
    guard (Expr.equal ty wordTy)
    return (← arity rest) + 1
  | ty => if Expr.equal ty wordTy then some 0 else none

private def operators : List (Name × Name × Name) := [
  (``HAdd.hAdd, ``instHAdd, ``instAddUInt64),
  (``HSub.hSub, ``instHSub, ``instSubUInt64),
  (``HMul.hMul, ``instHMul, ``instMulUInt64),
  (``HXor.hXor, ``instHXorOfXorOp, ``instXorOpUInt64),
  (``HShiftLeft.hShiftLeft, ``instHShiftLeftOfShiftLeft, ``instShiftLeftUInt64)]

private def standard (op : Name) (inst : Expr) : Bool :=
  operators.any fun (name, outer, inner) =>
    name == op && Expr.equal inst (mkApp2 (mkConst outer [.zero]) wordTy (mkConst inner))

/-- The optional predecessor is available only through Nat.toUInt64.
The Boolean context admits word variables exclusively. -/
private def word (helpers : Helpers) : Nat → List Bool → Option Nat → Expr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, pred, e =>
    let visit := word helpers fuel ctx pred
    let bind := fun (ty value body : Expr) =>
      Expr.equal ty wordTy && visit value &&
      word helpers fuel (true :: ctx) (pred.map Nat.succ) body
    match e with
    | .mdata _ b => visit b
    | .bvar i => ctx[i]? == some true
    | .letE _ ty v b _ => bind ty v b
    | .app (.lam _ ty b .default) v => bind ty v b
    | .app (.const ``Nat.toUInt64 []) (.bvar i) => pred == some i
    | _ =>
      match e.getAppFn, e.getAppArgs.toList with
      | .const ``OfNat.ofNat [.zero], [ty, .lit (.natVal n), inst] =>
        Expr.equal ty wordTy && Expr.equal inst (mkApp (mkConst ``UInt64.instOfNat) (mkRawNatLit n))
      | .const op [.zero, .zero, .zero], [a, b, c, inst, x, y] =>
        [a,b,c].all (Expr.equal wordTy) && standard op inst && visit x && visit y
      | .const n [], args => helpers.lookup n == some args.length && args.all visit
      | _, _ => false

private def bodyOK (helpers : Helpers) : Nat → List Bool → Expr → Bool
  | 0, ctx, body => word helpers Source.maxDepth ctx none body
  | k+1, ctx, .lam _ ty body .default =>
    Expr.equal ty wordTy && bodyOK helpers k (true :: ctx) body
  | _, _, _ => false

/-- Validate a closed subset of local helpers. Checking the outer recursion
and identifying its direct calls are separate obligations. -/
private def check (env : Environment) (names : List Name) : Option Helpers := do
  guard (names.length ≤ Source.maxDeps && names.eraseDups == names)
  let mut helpers := []
  for n in names do
    let some (.defnInfo d) := env.find? n | none
    guard d.levelParams.isEmpty
    let k ← arity d.type
    guard (k > 0)
    helpers := (n,k) :: helpers
  for (n,k) in helpers do
    let some (.defnInfo d) := env.find? n | none
    guard (bodyOK helpers k [] d.value)
  return helpers

private def lam := mkLambda .anonymous .default
private def arr := mkForall .anonymous .default
private def natTy := mkConst ``Nat
private def natZero := mkApp3 (mkConst ``OfNat.ofNat [.zero]) natTy (mkRawNatLit 0)
  (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0))
private def succVar := mkApp (mkConst ``Nat.succ) (.bvar 1)
private def motive := lam natTy (arr wordTy wordTy)
private def belowAt := mkApp (mkConst ``Nat.below [.succ .zero]) motive

/-- Exact Nat case splitter up to binder names and annotations, with both branches forwarding the seed. -/
private def splitter (u : Level) : Expr :=
  let motiveTy := arr natTy (arr wordTy (.sort u))
  let zeroTy := arr wordTy (mkApp2 (.bvar 3) natZero (.bvar 0))
  let succTy := arr natTy (arr wordTy (mkApp2 (.bvar 5) succVar (.bvar 0)))
  let cases := mkApp4 (mkConst ``Nat.casesOn [u])
    (lam natTy (mkApp2 (.bvar 5) (.bvar 0) (.bvar 3))) (.bvar 3)
    (mkApp (.bvar 1) (.bvar 2)) (lam natTy (mkApp2 (.bvar 1) (.bvar 0) (.bvar 3)))
  lam motiveTy (lam natTy (lam wordTy (lam zeroTy (lam succTy cases))))

private def loopBody (split : Name) (body : Expr) : Expr :=
  let goal := lam natTy (lam wordTy (arr (mkApp belowAt (.bvar 1)) wordTy))
  let zero := lam wordTy (lam (mkApp belowAt natZero) (.bvar 1))
  let succ := lam natTy (lam wordTy (lam (mkApp belowAt succVar) body))
  let call := mkApp6 (mkConst split [.succ .zero]) goal (.bvar 2) (.bvar 0) zero succ (.bvar 1)
  lam natTy (lam (mkApp belowAt (.bvar 0)) (lam wordTy call))

/-- The successor context starts with the recursion table, accumulator and predecessor.
Only a final projection of that table can invoke the recursive continuation. -/
private def tailOK (helpers : Helpers) : Nat → Nat → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, k, e =>
    let step := word helpers fuel (List.replicate k true ++ [false,true,false]) (some (k+2))
    match e with
    | .letE _ ty value body _ =>
      Expr.equal ty wordTy && step value && tailOK helpers fuel (k+1) body
    | .app (.proj ``PProd 0 (.bvar i)) value => i == k && step value
    | _ => false

/-- Recognize the pinned elaborator's two-equation Nat recursion. Discover both
local auxiliaries by position. Names and literals are not fixture selectors. -/
def recognize (env : Environment) (s : Source.Snapshot) : Option Helpers := do
  let .ok names := Attributes.check env s | none
  let .lam _ _ (.lam _ _ root _) _ := s.elaboratedBody | none
  let #[_, _, .const aux [], _] := root.getAppArgs | none
  guard (names.contains aux)
  let entry := mkApp4 (mkConst ``Nat.brecOn [.succ .zero]) motive (.bvar 1) (mkConst aux) (.bvar 0)
  guard (s.elaboratedBody.eqv (lam natTy (lam wordTy entry)))
  let some (.defnInfo d) := env.find? aux | none
  let .lam _ _ (.lam _ _ (.lam _ _ app _) _) _ := d.value | none
  let .const split _ := app.getAppFn | none
  guard (names.contains split && split != aux)
  let #[_, _, _, _, .lam _ _ (.lam _ _ (.lam _ _ body _) _) _, _] := app.getAppArgs | none
  guard (d.value.eqv (loopBody split body))
  let some (.defnInfo m) := env.find? split | none
  let [u] := m.levelParams | none
  guard (m.value.eqv (splitter (.param u)))
  let helpers ← check env (names.toList.filter fun n => n != aux && n != split)
  guard (tailOK helpers Source.maxDepth 0 body)
  return helpers

end LeanNative.Countdown.StepSyntax
