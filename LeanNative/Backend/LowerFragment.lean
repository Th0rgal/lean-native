import LeanNative.IR.LNIR0

/-!
# Checked scalar lowering fragment (Spec Brief #149, Change 1)

The `Bool` fragment test used by `LLVMLower.lowerModuleVerified`, the fail-closed lowering entry.
Moved verbatim from `Proofs/Lowering/LowerSim.lean` and `Proofs/Lowering/LowerReject.lean`. It keeps
the `LeanNative.Proofs.Lowering.LowerSim` namespace so that every existing theorem statement still
names the same constants.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0

/-! ## The scalar fragment -/

/-- Scalar `PrimOp`s of the fragment (no boxing, projections, tags, sharing tests or `fnAddr`). -/
def lfOp : PrimOp → Bool
  | .copy | .add _ | .sub _ | .mul _ | .udiv _ | .urem _ | .sdiv _ | .srem _ | .band _ | .bor _
  | .bxor _ | .shl _ | .lshr _ | .ashr _ | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _
  | .not _ | .neg _ | .zext .. | .sext .. | .trunc .. | .select _ => true
  | _ => false

/-- Guards that lower to `icmp`/`and` only (no `lean_native_rt_*` call). -/
def lfGuard : GuardCond → Bool
  | .constBool _ | .varTrue _ | .wordEq .. | .wordUlt .. | .nonZero .. => true
  | .conj g1 g2 => lfGuard g1 && lfGuard g2
  | .hasTag .. | .isUniqueObj _ | .ptrDisjoint .. => false

mutual
/-- Word-literal alternatives only. -/
def lfAlts : List (Alt Code) → Bool
  | [] => true
  | a :: r => lfAlt a && lfAlts r

def lfAlt : Alt Code → Bool
  | .litAlt (.word _ _) b => lfCode b
  | .litAlt _ _ => false
  | .ctorAlt .. => false

def lfOpt : Option Code → Bool
  | none => true
  | some c => lfCode c

/-- The checked scalar fragment of `LNIR0` code. -/
def lfCode : Code → Bool
  | .letLit _ _ (.word _ _) k => lfCode k
  | .letLit _ _ .unit k => lfCode k
  | .letLit _ _ (.imm _) _ => false
  | .letOp _ _ op _ k => lfOp op && lfCode k
  | .alloc .. => false
  | .reuse .. => false
  | .rcInc .. => false
  | .rcDec .. => false
  | .call _ _ callee _ k => !callee.startsWith "lean_native_rt_" && lfCode k
  | .cases _ alts d => !alts.isEmpty && lfAlts alts && lfOpt d
  | .jp _ _ b k => lfCode b && lfCode k
  | .jmp .. => true
  | .guard c f r => lfGuard c && lfCode f && lfCode r
  | .ret _ => true
  | .unreachable => true
end

/-- Checked module fragment: no extern signatures, scalar or unit signatures, and `lfCode` bodies. -/
def lfModule (m : Module) : Bool :=
  m.externSigs.isEmpty && m.decls.all fun d =>
    lfCode d.body && d.retTy != .obj && d.params.all (·.ty != .obj)

end LeanNative.Proofs.Lowering.LowerSim
