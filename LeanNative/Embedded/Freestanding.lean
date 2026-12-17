import LeanNative.Embedded.Targets
import LeanNative.Backend.LLVMAst

namespace LeanNative.Embedded

open LeanNative.Backend.LLVMAst

/-- Freestanding admission check for an `LLVMModule`: forbids hosted runtime heap allocators,
    dynamic initializers, and non-freestanding external symbols. -/
def isFreestandingModule (arch : EmbeddedArch) (m : LLVMModule) : Bool :=
  m.triple == arch.triple &&
  m.dataLayout == arch.dataLayout &&
  m.externs.isEmpty &&
  m.fns.all fun fn =>
    fn.blocks.all fun blk =>
      blk.body.all fun ins =>
        match ins with
        | .call _ _ callee _ _ _ _ =>
          m.fns.any (·.name == callee)
        | .alloca .. => false
        | .add .. | .sub .. | .mul .. | .udiv .. | .sdiv .. | .urem .. | .srem ..
        | .shl .. | .lshr .. | .ashr .. | .and_ .. | .or_ .. | .xor ..
        | .fadd .. | .fsub .. | .fmul .. | .fdiv ..
        | .icmp .. | .fcmp .. | .select ..
        | .trunc .. | .zext .. | .sext ..
        | .bitcast .. | .ptrtoint .. | .inttoptr ..
        | .load .. | .store .. | .getelementptr .. | .atomicrmw ..
        | .insertelement .. | .extractelement .. | .shufflevector ..
        | .insertvalue .. | .extractvalue .. | .vbin .. => true

theorem isFreestandingModule_triple {arch : EmbeddedArch} {m : LLVMModule}
    (h : isFreestandingModule arch m = true) :
    m.triple = arch.triple := by
  unfold isFreestandingModule at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

end LeanNative.Embedded
