import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Pass 3: Perceus RC Borrow Cancellation & `rc == 1` Reuse (`LeanNative.Transform.PerceusReuse`)

Deterministic verified default pass #3:
1. **Zero-count RC elision**: `rcInc x 0 k → k`, `rcDec x 0 k → k`, and adjacent merging
   `rcInc x m (rcInc x n k) → rcInc x (m + n) k`.
2. **RC Borrow Pair Cancellation**:
   `rcInc x n k` where `k` performs pure read-only operations (`letLit`, `letOp` not shadowing `x`
   nor mutating heap cells) followed immediately by `rcDec x n kRest` cancels both `rcInc` and `rcDec`
   (borrowing `x` across the read-only region!).
3. **Perceus `rc == 1` Reuse Fusion**:
   `rcDec slot 1 (.alloc dst tag objs scalars k)` (where `!objs.contains slot`, i.e., any retained
   child fields were already incremented prior to dropping `slot`) fuses into
   `.reuse dst slot tag objs scalars k`.
-/

namespace LeanNative.Transform.PerceusReuse

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Strip a matching `rcDec x n` at the end of a pure read-only `letLit`/`letOp` prefix where `x`
    is never overwritten (`dst != x`) and zero heap mutations/calls occur. -/
def cancelReadOnlyBorrow? (x : VarId) (n : Nat) : Code → Option Code
  | .rcDec src m kRest =>
    if src == x then
      if m == n then some kRest
      else if n < m then some (.rcDec x (m - n) kRest)
      else none
    else none
  | .letLit dst ty lit k =>
    if dst == x then none
    else (cancelReadOnlyBorrow? x n k).map (.letLit dst ty lit)
  | .letOp dst ty op args k =>
    if dst == x || op == .isShared then none
    else (cancelReadOnlyBorrow? x n k).map (.letOp dst ty op args)
  | _ => none

mutual

def perceusAlt : Alt Code → Alt Code
  | .ctorAlt tag ob sb body => .ctorAlt tag ob sb (perceusCode body)
  | .litAlt l body => .litAlt l (perceusCode body)

def perceusAltList : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => perceusAlt a :: perceusAltList rest

def perceusOpt : Option Code → Option Code
  | none => none
  | some d => some (perceusCode d)

/-- Total bottom-up Perceus RC borrow & `rc == 1` reuse pass over `LNIR0.Code`. -/
def perceusCode : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (perceusCode k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (perceusCode k)
  | .alloc dst tag objs scalars k =>
    .alloc dst tag objs scalars (perceusCode k)
  | .reuse dst slot tag objs scalars k =>
    .reuse dst slot tag objs scalars (perceusCode k)
  | .rcInc src n k =>
    let k' := perceusCode k
    if n == 0 then k'
    else
      match k' with
      | .rcInc src2 m k2 =>
        if src == src2 then
          match cancelReadOnlyBorrow? src (n + m) k2 with
          | some kBorrowed => kBorrowed
          | none => .rcInc src (n + m) k2
        else
          match cancelReadOnlyBorrow? src n k' with
          | some kBorrowed => kBorrowed
          | none => .rcInc src n k'
      | _ =>
        match cancelReadOnlyBorrow? src n k' with
        | some kBorrowed => kBorrowed
        | none => .rcInc src n k'
  | .rcDec slot n k =>
    let k' := perceusCode k
    if n == 0 then k'
    else
      match k' with
      | .alloc dst tag objs scalars kRest =>
        if n == 1 && !objs.contains slot then
          .reuse dst slot tag objs scalars kRest
        else
          .rcDec slot n k'
      | _ => .rcDec slot n k'
  | .call dst ty fn args k =>
    .call dst ty fn args (perceusCode k)
  | .cases scrut alts default? =>
    .cases scrut (perceusAltList alts) (perceusOpt default?)
  | .jp id params body k =>
    .jp id params (perceusCode body) (perceusCode k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast ref =>
    .guard cond (perceusCode fast) (perceusCode ref)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

def runDecl (d : Decl) : Decl :=
  { d with body := perceusCode d.body }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.PerceusReuse
