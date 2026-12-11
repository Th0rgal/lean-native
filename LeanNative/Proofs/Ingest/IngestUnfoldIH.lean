import LeanNative.Proofs.Ingest.IngestUnfoldJp
import LeanNative.Proofs.Ingest.IngestSimHeapShared

/-!
# Track C (stream C4): the shared induction-hypothesis interface `SimIHP`

Case lemmas (C2 `IngestSimPrim*`/`IngestSimCall*`, C3 `IngestSimHeap*`) conclude the step of the main
simulation from an induction hypothesis for the continuation. The main induction (`sim_cf` and its
successors) carries invariants beyond `CtxWF`/`VarAgree` (world-freedom `NoUnit`, the join-point relation
`JPOK`, later typing/conformity), so case lemmas take the hypothesis *parametrized* by a context
predicate `P` and the closure facts `PClosed P` they need:

```
SimIHP P progN jpsN S ρ h k Q :=
  ∀ n ctx c ctx' env, lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → P ctx →
    VarAgreeEx ctx S ρ env → OmniEval progN env jpsN h c Q
```

* `PClosed P`: `P` survives `allocTemp`, `BumpOf` (counter bumps, e.g. `resolveArgs`), `recordReset`, and
  `allocVar` at a non-`unit` type.
* `simIHP_true`: with `P := fun _ => True` and `S := []` this is C3's `SimIH` (so existing lemmas are the
  special case); `pCF` is C4's instance `NoUnit c ∧ JPOK kk c jps jpsN`, `pCF_closed` its closure.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- Parametrized continuation hypothesis (shared interface for case lemmas). -/
def SimIHP (P : IngestCtx → Prop) (progN : ProgEnv) (jpsN : JPEnv) (S : List FVarId) (ρ : LEnv) (h : Heap)
    (k : Lean.Compiler.LCNF.Code .impure) (Q : Val → Heap → Prop) : Prop :=
  ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
    lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → P ctx → VarAgreeEx ctx S ρ env →
    OmniEval progN env jpsN h c Q

/-- Closure facts a case lemma may use about `P`. -/
def PClosed (P : IngestCtx → Prop) : Prop :=
  (∀ c, P c → P c.allocTemp.2) ∧
  (∀ c c', BumpOf c c' → P c → P c') ∧
  (∀ c fv vid, P c → P (c.recordReset fv vid)) ∧
  (∀ c fv ty, ty ≠ .unit → P c → P (c.allocVar fv ty).2)

theorem PClosed.temp {P : IngestCtx → Prop} (hP : PClosed P) {c : IngestCtx} (h : P c) : P c.allocTemp.2 :=
  hP.1 c h
theorem PClosed.bump {P : IngestCtx → Prop} (hP : PClosed P) {c c' : IngestCtx} (hb : BumpOf c c') (h : P c) :
    P c' := hP.2.1 c c' hb h
theorem PClosed.reset {P : IngestCtx → Prop} (hP : PClosed P) {c : IngestCtx} (fv : FVarId) (vid : VarId)
    (h : P c) : P (c.recordReset fv vid) := hP.2.2.1 c fv vid h
theorem PClosed.alloc {P : IngestCtx → Prop} (hP : PClosed P) {c : IngestCtx} (fv : FVarId) {ty : LNIRType}
    (hty : ty ≠ .unit) (h : P c) : P (c.allocVar fv ty).2 := hP.2.2.2 c fv ty hty h

theorem pClosed_true : PClosed (fun _ => True) := ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
  fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- C3's `SimIH` is the `P := True`, `S := []` instance. -/
theorem simIHP_true {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} :
    SimIHP (fun _ => True) progN jpsN [] ρ h k Q ↔ SimIH progN jpsN ρ h k Q :=
  ⟨fun H n ctx c ctx' env hl hw hA => H n ctx c ctx' env hl hw trivial (varAgreeEx_nil.2 hA),
   fun H n ctx c ctx' env hl hw _ hA => H n ctx c ctx' env hl hw (varAgreeEx_nil.1 hA)⟩

/-- C3's `SimIHEx` is the `P := True` instance. -/
theorem simIHP_true_ex {progN : ProgEnv} {jpsN : JPEnv} {S : List FVarId} {ρ : LEnv} {h : Heap}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} :
    SimIHP (fun _ => True) progN jpsN S ρ h k Q ↔ SimIHEx progN jpsN S ρ h k Q :=
  ⟨fun H n ctx c ctx' env hl hw hA => H n ctx c ctx' env hl hw trivial hA,
   fun H n ctx c ctx' env hl hw _ hA => H n ctx c ctx' env hl hw hA⟩

/-! ## C4's instance -/

/-- `sim_cf`'s context invariants. -/
def pCF (kk : Nat) (jps : List LJPEntry) (jpsN : JPEnv) (c : IngestCtx) : Prop :=
  NoUnit c ∧ JPOK kk c jps jpsN

theorem pCF_closed (kk : Nat) (jps : List LJPEntry) (jpsN : JPEnv) : PClosed (pCF kk jps jpsN) := by
  refine ⟨fun c h => ⟨h.1.of_vars rfl, JPOK_ctx (c1 := c) rfl h.2⟩, fun c c' hb h => ?_,
    fun c fv vid h => ⟨h.1.of_vars rfl, JPOK_ctx (c1 := c) rfl h.2⟩,
    fun c fv ty hty h => ⟨h.1.alloc hty fv, JPOK_ctx (c1 := c) rfl h.2⟩⟩
  rw [hb.1]
  exact ⟨h.1.of_vars rfl, JPOK_ctx (c1 := c) rfl h.2⟩

/-- `sim_cf`'s induction hypothesis for a continuation yields `SimIHP (pCF …)` (with `S := []`). -/
theorem simIHP_of_cf {progN : ProgEnv} {jpsN : JPEnv} {jps : List LJPEntry} {ρ : LEnv} {h : Heap}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (kk : Nat)
    (ih : ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv) (kk : Nat),
      CF k = true → lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → NoUnit ctx →
      VarAgree ctx ρ env → JPOK kk ctx jps jpsN → OmniEval progN env jpsN h c Q)
    (hk : CF k = true) : SimIHP (pCF kk jps jpsN) progN jpsN [] ρ h k Q :=
  fun n ctx c ctx' env hl hw hP hA => ih n ctx c ctx' env jpsN kk hk hl hw hP.1 (varAgreeEx_nil.1 hA) hP.2

end LeanNative.Proofs.Ingest
