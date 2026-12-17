import LeanNative.Proofs.Lowering.ObjMono
import LeanNative.Proofs.Lowering.LowerTree

/-!
# Track B (object lowering 13/n): the whole `emitCtorInitSeq` output

`emitCtorInitSeq_shape` reads off the instructions `emitCtorInitSeq` (no reuse slot) emits:
- `alloc_ctor(tag, |objs|, scBytes)`;
- the `ctor_set` calls (`csetInstrs`);
- the scalar sets (`scEmit`, starting at byte `|objs|*8`).

It also returns the resolved operands. `csetInstrs_sim` is the `execInstrsBy` lift of the `ctor_set` loop.
`ctorInit_instrs_sim` is one statement that covers the whole emitted sequence: it executes it and
re-establishes `HeapMemS` for `heapAlloc h tag objs scs`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- A `for` loop in `Option` whose body always yields `step x s` computes a left fold. -/
theorem forIn_opt_yield {α β : Type} (step : α → β → β) (body : α → β → Option (ForInStep β))
    (hb : ∀ x s r, body x s = some r → r = .yield (step x s)) :
    ∀ (l : List α) (b r : β), forIn l b body = some r → r = l.foldl (fun s x => step x s) b := by
  intro l
  induction l with
  | nil => intro b r h; simp only [List.forIn_nil] at h; cases h; rfl
  | cons x l ih =>
    intro b r h
    simp only [List.forIn_cons] at h
    cases hx : body x b with
    | none => simp [hx] at h
    | some y =>
      rw [hb x b y hx] at hx
      simp only [hx, bind, Option.bind] at h
      exact ih _ _ h

/-- `ctor_set(dst, i, op)` for each `(op, i)`. -/
def csetInstr (d : RegName) (x : Operand × Nat) : LLVMInstr :=
  .call none .void "lean_native_rt_ctor_set"
    [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 x.2)), (.ptr 0, x.1)]

/-- Scalar sets with a running byte cursor. -/
def scEmit (d : RegName) : Nat → List (Operand × ScalarTy × String × IntWidth) → List LLVMInstr
  | _, [] => []
  | c, (op, s, sym, w) :: rest =>
    .call none .void sym [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 c)), (.int w, op)] ::
      scEmit d (c + s.byteSize) rest

theorem foldl_cset (d : RegName) : ∀ (l : List (Operand × Nat)) (b : LowerState × List LLVMInstr),
    (l.foldl (fun s x => ((s.1.needExtern "lean_native_rt_ctor_set"), s.2 ++ [csetInstr d x])) b).2 =
      b.2 ++ l.map (csetInstr d)
  | [], b => by simp
  | x :: l, b => by simp only [List.foldl_cons, List.map_cons]; rw [foldl_cset d l]; simp

theorem foldl_sc (d : RegName) : ∀ (l : List (Operand × ScalarTy × String × IntWidth))
    (b : LowerState × List LLVMInstr × Nat),
    (l.foldl (fun s x => (s.1.needExtern x.2.2.1,
        s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
          (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) b).2.1 = b.2.1 ++ scEmit d b.2.2 l
  | [], b => by simp [scEmit]
  | (op, s, sym, w) :: l, b => by
    simp only [List.foldl_cons]; rw [foldl_sc d l]; simp [scEmit]

theorem mapM_opt_spec {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β), l.mapM f = some r →
    r.length = l.length ∧ ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, r[i]? = some y ∧ f x = some y
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun i x hx => by simp at hx⟩
  | x :: l, r, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx] at h
      cases hl : l.mapM f with
      | none => simp [hl] at h
      | some ys =>
        simp only [hl, pure, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hall⟩ := mapM_opt_spec f l ys hl
        refine ⟨by simp [hlen], fun i z hz => ?_⟩
        cases i with
        | zero => simp at hz; subst hz; exact ⟨y, rfl, hx⟩
        | succ i => simp only [List.getElem?_cons_succ] at hz ⊢; exact hall i z hz

/-- The `alloc_ctor` call of `emitCtorInitSeq`. -/
def allocInstr (d : RegName) (tag k sz : Nat) : LLVMInstr :=
  .call (some d) (.ptr 0) "lean_native_rt_alloc_ctor"
    [ (.int .i32, .constInt .i32 (BitVec.ofNat 32 tag)), (.int .i32, .constInt .i32 (BitVec.ofNat 32 k))
    , (.int .i32, .constInt .i32 (BitVec.ofNat 32 sz)) ]

theorem lnir_beq : ∀ {a b : LNIRType}, (a == b) = true → a = b
  | .scalar s, .scalar t, h => by revert h; cases s <;> cases t <;> decide
  | .scalar s, .obj, h => by revert h; cases s <;> decide
  | .scalar s, .unit, h => by revert h; cases s <;> decide
  | .obj, .scalar s, h => by revert h; cases s <;> decide
  | .unit, .scalar s, h => by revert h; cases s <;> decide
  | .obj, .obj, _ => rfl
  | .unit, .unit, _ => rfl
  | .obj, .unit, h => by revert h; decide
  | .unit, .obj, h => by revert h; decide

/-- **Output shape of `emitCtorInitSeq`** (no reuse slot). -/
theorem emitCtorInitSeq_shape {st : LowerState} {d : RegName} {tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {ins : List LLVMInstr} {st' : LowerState}
    (h : emitCtorInitSeq st none d tag objs scs = some (ins, st')) :
    tag < 245 ∧ objs.length < 256 ∧
    ∃ (objOps : List Operand) (scR : List (Operand × ScalarTy × String × IntWidth)),
      (objOps.length = objs.length ∧ ∀ (i : Nat) (v : VarId), objs[i]? = some v →
        ∃ op, objOps[i]? = some op ∧ st.lookupVar? v = some (.obj, op)) ∧
      (scR.length = scs.length ∧ ∀ (i : Nat) (v : VarId) (s : ScalarTy), scs[i]? = some (v, s) →
        ∃ op sym w, scR[i]? = some (op, s, sym, w) ∧ st.lookupVar? v = some (.scalar s, op) ∧
          ctorSetScalarShim? s = some (sym, w)) ∧
      ins = allocInstr d tag objs.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0) ::
        (objOps.zipIdx.map (csetInstr d) ++ scEmit d (objs.length * 8) scR) := by
  by_cases ht : tag ≥ 245
  · simp [emitCtorInitSeq, ht] at h
  by_cases hlen : objs.length ≥ 256
  · simp [emitCtorInitSeq, ht, hlen] at h
  simp only [emitCtorInitSeq, ht, hlen, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨objOps, hobj, scR, hsc, ⟨ai, st1⟩, hai, r1, hr1, r2, hr2, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨hl1, ho1⟩ := mapM_opt_spec _ _ _ hobj
  obtain ⟨hl2, ho2⟩ := mapM_opt_spec _ _ _ hsc
  have e1 := forIn_opt_yield (fun x s => (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) _
    (fun x s r hb => by
      simp only [emitRtCall] at hb
      split at hb
      · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
      · cases hb) _ _ _ hr1
  have e2 := forIn_opt_yield (fun x (s : LowerState × List LLVMInstr × Nat) => (s.1.needExtern x.2.2.1,
        s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
          (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) _
    (fun x s r hb => by
      simp only [emitRtCall] at hb
      split at hb
      · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
      · cases hb) _ _ _ hr2
  have hins1 : r1.2 = ai :: objOps.zipIdx.map (csetInstr d) := by
    rw [e1, foldl_cset]; rfl
  have hai' : ai = allocInstr d tag objOps.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0) := by
    simp only [emitRtCall] at hai
    split at hai
    · simp only [Option.some.injEq, Prod.mk.injEq] at hai; exact hai.1.symm
    · cases hai
  refine ⟨by omega, by omega, objOps, scR, ⟨hl1, fun i v hv => ?_⟩, ⟨hl2, fun i v s hv => ?_⟩, ?_⟩
  · obtain ⟨op, hop, hf⟩ := ho1 i v hv
    refine ⟨op, hop, ?_⟩
    simp only [Option.bind_eq_some_iff] at hf
    obtain ⟨⟨ty, op'⟩, hl, hif⟩ := hf
    split at hif
    · rename_i hty
      simp only [Option.some.injEq] at hif; subst hif
      have : ty = .obj := lnir_beq hty
      subst this; exact hl
    · cases hif
  · obtain ⟨y, hy, hf⟩ := ho2 i (v, s) hv
    simp only [Option.bind_eq_some_iff] at hf
    obtain ⟨⟨ty, op⟩, hl, ⟨sym, w⟩, hsh, hif⟩ := hf
    split at hif
    · rename_i hty
      simp only [Option.some.injEq] at hif; subst hif
      have : ty = .scalar s := lnir_beq hty
      subst this
      exact ⟨op, sym, w, hy, hl, hsh⟩
    · cases hif
  · rw [e2, foldl_sc]
    simp only [hins1, hai', hl1, List.cons_append]

/-- **`ctor_set` loop at the instruction level.** -/
theorem csetInstrs_sim {oracle : Oracle} (hC : ShimCSet oracle) (mod_ : LLVMModule) (k : Nat) (d : RegName)
    (p : BitVec 64) (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_ctor_set") = none) :
    ∀ (ops : List Operand) (qs : List (BitVec 64)) (i : Nat) (st : ExecState),
      (∀ s' : ExecState, s'.regs = st.regs → s'.globals = st.globals → evalTypedOperand s' (.ptr 0) (.reg d) = .ptr p) →
      qs.length = ops.length →
      (∀ (j : Nat) op q, ops[j]? = some op → qs[j]? = some q → ∀ s' : ExecState, s'.regs = st.regs →
        s'.globals = st.globals → evalTypedOperand s' (.ptr 0) op = .ptr q) →
      i + ops.length ≤ 2 ^ 31 →
      ∃ σ', execInstrsBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
          ((ops.zipIdx i).map (csetInstr d)) = .inr { st with mem := σ' } ∧ CSetsRun oracle p i qs st.mem σ'
  | [], qs, _, st, _, hl, _, _ => by
    cases qs with
    | nil => exact ⟨st.mem, rfl, rfl⟩
    | cons _ _ => simp at hl
  | op :: ops, qs, i, st, hd, hl, hv, hb => by
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hb
      obtain ⟨σ1, horc, -, -, -⟩ := hC st.mem p q i (by omega)
      have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 i)) =
          .bits .i32 (BitVec.ofNat 32 i) := rfl
      have hstep : stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
          (csetInstr d (op, i)) = .inr { st with mem := σ1 } := by
        simp only [csetInstr, stepInstrBy, List.map, hd st rfl rfl, hv 0 op q rfl rfl st rfl rfl, hc]
        simp [runCallWith, intrinsicResult, hnf, horc]
      obtain ⟨σ', hx, hr⟩ := csetInstrs_sim hC mod_ k d p hnf ops qs (i + 1) { st with mem := σ1 }
        (fun s' h1 h2 => hd s' h1 h2) hl
        (fun j op' q' h1 h2 s' h3 h4 => hv (j + 1) op' q' h1 h2 s' h3 h4) (by omega)
      refine ⟨σ', ?_, ⟨σ1, horc, hr⟩⟩
      simp only [List.zipIdx_cons, List.map_cons, execInstrsBy, hstep]
      exact hx

/-- **Scalar-set loop at the instruction level** (the `scEmit` form `emitCtorInitSeq` produces). -/
theorem scEmit_sim {oracle : Oracle} (hS : ShimSSet oracle) (mod_ : LLVMModule) (k : Nat) (d : RegName)
    (p : BitVec 64)
    (hnf : ∀ s sym w, ctorSetScalarShim? s = some (sym, w) → mod_.fns.find? (fun f => f.name == sym) = none) :
    ∀ (scR : List (Operand × ScalarTy × String × IntWidth)) (bvs : List (BitVec 64)) (c : Nat) (st : ExecState),
      (∀ s' : ExecState, s'.regs = st.regs → s'.globals = st.globals → evalTypedOperand s' (.ptr 0) (.reg d) = .ptr p) →
      bvs.length = scR.length →
      (∀ (j : Nat) op s sym w bv, scR[j]? = some (op, s, sym, w) → bvs[j]? = some bv →
        ctorSetScalarShim? s = some (sym, w) ∧ ∀ s' : ExecState, s'.regs = st.regs → s'.globals = st.globals →
          evalTypedOperand s' (.int w) op = .bits w (BitVec.ofNat w.bits bv.toNat)) →
      c + scBytes (List.zipWith (fun x bv => (x.2.1, bv)) scR bvs) ≤ 2 ^ 31 →
      ∃ σ', execInstrsBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
          (scEmit d c scR) = .inr { st with mem := σ' } ∧
        SetsRun oracle p c (List.zipWith (fun x bv => (x.2.1, bv)) scR bvs) st.mem σ'
  | [], bvs, _, st, _, hl, _, _ => by
    cases bvs with
    | nil => exact ⟨st.mem, rfl, rfl⟩
    | cons _ _ => simp at hl
  | (op, s, sym, w) :: rest, bvs, c, st, hd, hl, hv, hb => by
    cases bvs with
    | nil => simp at hl
    | cons bv bvs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zipWith_cons_cons, scBytes] at hb
      obtain ⟨hsh, hev⟩ := hv 0 op s sym w bv rfl rfl
      have hbs : 0 < s.byteSize := by cases s <;> decide
      obtain ⟨-, -, hsym, hint⟩ := set_info hsh
      obtain ⟨σ1, horc, -, -, -⟩ := hS st.mem p c s sym w (BitVec.ofNat w.bits bv.toNat) hsh (by omega)
      have hc : evalTypedOperand st (.int .i32) (.constInt .i32 (BitVec.ofNat 32 c)) =
          .bits .i32 (BitVec.ofNat 32 c) := rfl
      have hstep : stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st
          (.call none .void sym [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 c)), (.int w, op)]) =
          .inr { st with mem := σ1 } := by
        simp only [stepInstrBy, List.map, hd st rfl rfl, hev st rfl rfl, hc]
        simp only [BitVec.ofNat_toNat] at horc
        simp [runCallWith, hsym, hint, hnf s sym w hsh, horc]
      obtain ⟨σ', hx, hr⟩ := scEmit_sim hS mod_ k d p hnf rest bvs (c + s.byteSize) { st with mem := σ1 }
        (fun s' h1 h2 => hd s' h1 h2) hl
        (fun j op' s'' sym' w' bv' h1 h2 => by
          obtain ⟨a1, a2⟩ := hv (j + 1) op' s'' sym' w' bv' h1 h2
          exact ⟨a1, fun s' h3 h4 => a2 s' h3 h4⟩) (by omega)
      refine ⟨σ', ?_, ⟨sym, w, σ1, hsh, horc, hr⟩⟩
      simp only [scEmit, execInstrsBy, hstep]
      exact hx

theorem foldl_bytes : ∀ (scs : List (VarId × ScalarTy)) (bvs : List (BitVec 64)) (n : Nat), bvs.length = scs.length →
    scs.foldl (fun acc x => acc + x.2.byteSize) n = n + scBytes (List.zipWith (fun x bv => (x.2, bv)) scs bvs)
  | [], [], _, _ => by simp [scBytes]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: scs, bv :: bvs, n, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.foldl_cons, List.zipWith_cons_cons, scBytes]
    rw [foldl_bytes scs bvs _ h]; omega

theorem zip_sc_eq : ∀ (scR : List (Operand × ScalarTy × String × IntWidth)) (scs : List (VarId × ScalarTy))
    (bvs : List (BitVec 64)), scR.length = scs.length →
    (∀ (i : Nat) x y, scR[i]? = some x → scs[i]? = some y → x.2.1 = y.2) →
    List.zipWith (fun x bv => (x.2.1, bv)) scR bvs = List.zipWith (fun x bv => (x.2, bv)) scs bvs
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _ => by simp
  | x :: scR, y :: scs, bv :: bvs, h, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons]
    rw [hi 0 x y rfl rfl, zip_sc_eq scR scs bvs h (fun i a b h1 h2 => hi (i + 1) a b h1 h2)]

theorem shim_w {s : ScalarTy} {sym : String} {w : IntWidth} (h : ctorSetScalarShim? s = some (sym, w)) :
    w = intWidthOfScalar s := by
  cases s <;> simp [ctorSetScalarShim?] at h <;> rw [← h.2] <;> rfl

/-- **The whole `emitCtorInitSeq` output (no reuse slot), executed.** Given:
- the lowering output `ins`;
- each object-field variable's operand evaluating to a pointer word `qs[i]` with `ValBits φ objVals[i] qs[i]`;
- each scalar-field operand evaluating to its lowered scalar `bvs[i]`;
- `HeapMemS` and `PtrsBelow`.

Under `ShimAllocS`, `ShimCSet` and `ShimSSet`, `ins` executes to a state that binds `d` to `lv`. The new
memory relates `heapAlloc h tag objVals scs'` under an extension `φ'` of `φ`, with `HeapMemS` and
`PtrsBelow` re-established and `ValRel φ' v lv`. -/
theorem ctorInit_instrs_sim {oracle : Oracle} (hA : ShimAllocS oracle) (hC : ShimCSet oracle) (hS : ShimSSet oracle)
    (mod_ : LLVMModule) (k : Nat)
    (hnfA : mod_.fns.find? (fun f => f.name == "lean_native_rt_alloc_ctor") = none)
    (hnfC : mod_.fns.find? (fun f => f.name == "lean_native_rt_ctor_set") = none)
    (hnfS : ∀ s sym w, ctorSetScalarShim? s = some (sym, w) → mod_.fns.find? (fun f => f.name == sym) = none)
    {lst : LowerState} {d : RegName} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    {ins : List LLVMInstr} {lst' : LowerState}
    (he : emitCtorInitSeq lst none d tag objs scs = some (ins, lst'))
    {φ : AddrMap} {h h' : Heap} {v : Val} (es : ExecState) (objVals : List Val) (qs bvs : List (BitVec 64))
    (hlo : objVals.length = objs.length) (hlq : qs.length = objs.length) (hlb : bvs.length = scs.length)
    (hobj : ∀ (i : Nat) x op q w, objs[i]? = some x → lst.lookupVar? x = some (.obj, op) → qs[i]? = some q →
      objVals[i]? = some w → ValBits φ w q ∧ ∀ (s' : ExecState) (y : LLVMVal), s'.regs = (d, y) :: es.regs →
        s'.globals = es.globals → evalTypedOperand s' (.ptr 0) op = .ptr q)
    (hsc : ∀ (i : Nat) x s op bv, scs[i]? = some (x, s) → lst.lookupVar? x = some (.scalar s, op) → bvs[i]? = some bv →
      ∀ (s' : ExecState) (y : LLVMVal), s'.regs = (d, y) :: es.regs → s'.globals = es.globals →
        evalTypedOperand s' (.int (intWidthOfScalar s)) op =
          .bits (intWidthOfScalar s) (BitVec.ofNat (intWidthOfScalar s).bits bv.toNat))
    (HS : HeapMemS φ h es.mem) (hP : PtrsBelow h)
    (hroom : es.mem.nextAlloc + 16 + 8 * objs.length + scBytes (List.zipWith (fun x bv => (x.2, bv)) scs bvs) < 2 ^ 63)
    (hsz : objs.length * 8 + scBytes (List.zipWith (fun x bv => (x.2, bv)) scs bvs) < 2 ^ 31)
    (hal : heapAlloc h tag objVals (List.zipWith (fun x bv => (x.2, bv)) scs bvs) = some (v, h')) :
    ∃ es' lv φ', execInstrsBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) es ins = .inr es' ∧
      es'.regs = (d, lv) :: es.regs ∧ es'.globals = es.globals ∧
      HeapMemS φ' h' es'.mem ∧ PtrsBelow h' ∧ ValRel φ' v lv ∧ (∀ b, b < h.nextAddr → φ' b = φ b) := by
  obtain ⟨htag8, hlen, objOps, scR, ⟨hl1, ho1⟩, ⟨hl2, ho2⟩, rfl⟩ := emitCtorInitSeq_shape he
  have htot := foldl_bytes scs bvs 0 hlb
  rw [Nat.zero_add] at htot
  have hkt : (BitVec.ofNat 32 objs.length).toNat = objs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨σ1, a, ho, -⟩ := hA φ h es.mem (BitVec.ofNat 32 tag) (BitVec.ofNat 32 objs.length)
    (BitVec.ofNat 32 (scBytes (List.zipWith (fun x bv => (x.2, bv)) scs bvs))) HS (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by
      rw [hkt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  let es1 : ExecState := bindReg { es with mem := σ1 } d (.ptr (BitVec.ofNat 64 a))
  have hstep : stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) es
      (allocInstr d tag objs.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0)) = .inr es1 := by
    rw [htot]
    simp only [allocInstr, stepInstrBy, List.map]
    simp [runCallWith, intrinsicResult, hnfA, ho, es1, evalTypedOperand, evalOperand]
  have hd : ∀ s' : ExecState, s'.regs = es1.regs → s'.globals = es1.globals →
      evalTypedOperand s' (.ptr 0) (.reg d) = .ptr (BitVec.ofNat 64 a) := by
    intro s' h1 _
    simp [evalTypedOperand, evalOperand, lookupReg, h1, es1, bindReg]
  obtain ⟨σ2, hx2, hr2⟩ := csetInstrs_sim hC mod_ k d (BitVec.ofNat 64 a) hnfC objOps qs 0 es1 hd (by omega)
    (fun j op q h1 h2 s' h3 h4 => by
      have hj : j < objs.length := by
        have := (List.getElem?_eq_some_iff.1 h1).1; omega
      obtain ⟨x, hx⟩ : ∃ x, objs[j]? = some x := ⟨objs[j], List.getElem?_eq_getElem hj⟩
      obtain ⟨w, hw⟩ : ∃ w, objVals[j]? = some w := ⟨objVals[j], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨op', hop', hlv⟩ := ho1 j x hx
      rw [h1] at hop'; cases hop'
      exact (hobj j x op q w hx hlv h2 hw).2 s' (.ptr (BitVec.ofNat 64 a)) h3 h4) (by omega)
  obtain ⟨σ3, hx3, hr3⟩ := scEmit_sim hS mod_ k d (BitVec.ofNat 64 a) hnfS scR bvs (objs.length * 8)
    { es1 with mem := σ2 } (fun s' h1 h2 => hd s' h1 h2) (by omega)
    (fun j op s sym w bv h1 h2 => by
      have hj : j < scs.length := by
        have := (List.getElem?_eq_some_iff.1 h1).1; omega
      obtain ⟨⟨x, s0⟩, hx⟩ : ∃ y, scs[j]? = some y := ⟨scs[j], List.getElem?_eq_getElem hj⟩
      obtain ⟨op', sym', w', hy, hlv, hsh⟩ := ho2 j x s0 hx
      rw [h1] at hy; cases hy
      refine ⟨hsh, fun s' h3 h4 => ?_⟩
      have hw := shim_w hsh; subst hw
      exact hsc j x s op bv hx hlv h2 s' (.ptr (BitVec.ofNat 64 a)) h3 h4)
    (by
      rw [zip_sc_eq scR scs bvs hl2 (fun i x y h1 h2 => by
        obtain ⟨x', s0⟩ := y
        obtain ⟨op', sym', w', hy, -, -⟩ := ho2 i x' s0 h2
        rw [h1] at hy; cases hy; rfl)]
      omega)
  rw [zip_sc_eq scR scs bvs hl2 (fun i x y h1 h2 => by
    obtain ⟨x', s0⟩ := y
    obtain ⟨op', sym', w', hy, -, -⟩ := ho2 i x' s0 h2
    rw [h1] at hy; cases hy; rfl)] at hr3
  obtain ⟨φ', HS', hP', hrel, hag⟩ := allocInit_sim (qs := qs) hA hC hS (BitVec.ofNat 32 tag) HS hP
    (by omega) (by omega) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by omega) (by omega)
    ⟨by omega, fun j w hw => by
      have hj : j < objs.length := by have := (List.getElem?_eq_some_iff.1 hw).1; omega
      obtain ⟨x, hx⟩ : ∃ x, objs[j]? = some x := ⟨objs[j], List.getElem?_eq_getElem hj⟩
      obtain ⟨q, hq⟩ : ∃ q, qs[j]? = some q := ⟨qs[j], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨op, -, hlv⟩ := ho1 j x hx
      exact ⟨q, hq, (hobj j x op q w hx hlv hq hw).1⟩⟩
    (by rw [hlo]; exact ho) (fun p hp => by cases hp; exact hr2)
    (fun p hp => by cases hp; rw [hlo]; exact hr3) hal
  refine ⟨{ es1 with mem := σ3 }, _, φ', ?_, rfl, rfl, HS', hP', hrel, hag⟩
  simp only [execInstrsBy, hstep]
  rw [execInstrsBy_append, hx2]
  simp only
  exact hx3

end LeanNative.Proofs.Lowering.ObjRel
