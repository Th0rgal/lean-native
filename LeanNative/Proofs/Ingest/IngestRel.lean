import LeanNative.IR.LCNFIngest
import LeanNative.Semantics.Wave1Specs
import LeanNative.Proofs.Passes.AiPccJoinProofs
import LeanNative.Semantics.LCNFEval

/-!
# Track C: variable, world-token and oracle correspondence for `ingest_sound` (`IngestRel`)

Brief `docs/proof-plans/C-ingest-spec-brief.md` §3. Ingest threads its own symbol table
`IngestCtx.vars : List (FVarId × VarId × LNIRType)`; `VarRel` relates an LCNF environment
`ρ : List (FVarId × Val)` to the `LNIR0` environment through exactly that table, so the induction
in `ingest_sound` can reuse ingest's own context. World tokens (`lcVoid`, typed `.unit`) are bound in
LCNF and erased in `LNIR0` (`eraseWorld`, matching `Wave1Specs.eraseWorldParams`). `OracleAgree`
states what the non-local callees must satisfy on both sides (brief §3 (a)–(c)).

The LCNF side uses `LCNFEval`'s own environment: `lenvLookup` is `LEnv.lookup?` and bindings go
through `LEnv.bind`.
-/

namespace LeanNative.Proofs.Ingest

open Lean
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Semantics

/-! ## Environments -/

theorem irel_fvarId_eq_of_beq : ∀ {a b : FVarId}, (a == b) = true → a = b
  | ⟨n⟩, ⟨m⟩, h => by
    have : (n == m) = true := h
    rw [eq_of_beq this]

theorem irel_fvarId_beq_self : ∀ (a : FVarId), (a == a) = true
  | ⟨n⟩ => show (n == n) = true from beq_self_eq_true n

/-- `FVarId`'s derived `BEq` is lawful (it compares the underlying `Name`). -/
local instance : ReflBEq FVarId := ⟨irel_fvarId_beq_self _⟩

local instance : LawfulBEq FVarId := { eq_of_beq := irel_fvarId_eq_of_beq }

/-- Lookup in an LCNF environment (most recent binding first). -/
abbrev lenvLookup (ρ : LCNFImpure.LEnv) (fv : FVarId) : Option Val :=
  LCNFImpure.LEnv.lookup? ρ fv

/-- Lookup in ingest's variable table, exactly as `IngestCtx.lookupVar?`. -/
def varsLookup (vars : List (FVarId × VarId × LNIRType)) (fv : FVarId) : Option (VarId × LNIRType) :=
  match vars.find? (fun (k, _, _) => k == fv) with
  | some (_, id, ty) => some (id, ty)
  | none => none

theorem varsLookup_ctx (ctx : IngestCtx) (fv : FVarId) :
    varsLookup ctx.vars fv = ctx.lookupVar? fv := rfl

/-- Every non-world LCNF variable that ingest maps to `vid` has the same value in `env`. -/
def VarRel (vars : List (FVarId × VarId × LNIRType)) (ρ : LCNFImpure.LEnv) (env : VarEnv) : Prop :=
  ∀ fv vid ty, varsLookup vars fv = some (vid, ty) → ty ≠ .unit → lenvLookup ρ fv = env.lookup? vid

/-- `vid` is not used by any entry of the table (ingest's `nextVar` is above every entry). -/
def VarFresh (vars : List (FVarId × VarId × LNIRType)) (vid : VarId) : Prop :=
  ∀ e ∈ vars, e.2.1 ≠ vid

theorem varFresh_of_lt {vars : List (FVarId × VarId × LNIRType)} {n : VarId}
    (h : ∀ e ∈ vars, e.2.1 < n) : VarFresh vars n :=
  fun e he => Nat.ne_of_lt (h e he)

theorem varFresh_cons {vars : List (FVarId × VarId × LNIRType)} {fv : FVarId} {vid n : VarId}
    {ty : LNIRType} (h : ∀ e ∈ vars, e.2.1 < n) (hv : vid < n + 1) :
    ∀ e ∈ (fv, vid, ty) :: vars, e.2.1 < n + 1 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hv
  · exact Nat.lt_succ_of_lt (h e he)

theorem varsLookup_mem {vars : List (FVarId × VarId × LNIRType)} {fv : FVarId} {vid : VarId}
    {ty : LNIRType} (h : varsLookup vars fv = some (vid, ty)) : ∃ k, (k, vid, ty) ∈ vars := by
  unfold varsLookup at h
  split at h
  · rename_i k id t hf
    cases h
    exact ⟨k, List.mem_of_find?_eq_some hf⟩
  · cases h

theorem lookup_bind_self (env : VarEnv) (x : VarId) (v : Val) : (env.bind x v).lookup? x = some v := by
  rw [LeanNative.Proofs.Passes.AiPccJoinProofs.lookup_bind]; simp

theorem lookup_bind_ne (env : VarEnv) {x y : VarId} (v : Val) (h : y ≠ x) :
    (env.bind x v).lookup? y = env.lookup? y := by
  rw [LeanNative.Proofs.Passes.AiPccJoinProofs.lookup_bind]; simp [h]

theorem varsLookup_cons (vars : List (FVarId × VarId × LNIRType)) (fv fv' : FVarId) (vid : VarId)
    (ty : LNIRType) :
    varsLookup ((fv, vid, ty) :: vars) fv' = if fv == fv' then some (vid, ty) else varsLookup vars fv' := by
  unfold varsLookup
  by_cases h : fv == fv' <;> simp [h]

theorem lenvLookup_bind (ρ : LCNFImpure.LEnv) (fv fv' : FVarId) (v : Val) :
    lenvLookup (LCNFImpure.LEnv.bind ρ fv v) fv' = if fv == fv' then some v else lenvLookup ρ fv' := by
  simp only [lenvLookup, LCNFImpure.LEnv.lookup?, LCNFImpure.LEnv.bind, List.find?_cons]
  by_cases h : fv = fv'
  · subst h; simp
  · have hb : (fv == fv') = false := by simpa using h
    simp only [hb, Bool.false_eq_true, ite_false]
    congr 1
    induction ρ with
    | nil => rfl
    | cons p ps ih =>
      by_cases hp : p.1 = fv
      · simp [hp, ih, hb]
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, hp, not_false_eq_true, ite_true,
          List.find?_cons, ih]

/-- Binding a fresh `LNIR0` variable for a new LCNF variable (`allocVar` + `letLit`/`letOp`/…). -/
theorem varRel_bind {vars : List (FVarId × VarId × LNIRType)} {ρ : LCNFImpure.LEnv}
    {env : VarEnv} (hR : VarRel vars ρ env) {fv : FVarId} {vid : VarId} {ty : LNIRType}
    (hfresh : VarFresh vars vid) (v : Val) :
    VarRel ((fv, vid, ty) :: vars) (LCNFImpure.LEnv.bind ρ fv v) (env.bind vid v) := by
  intro fv' vid' ty' hl hty
  rw [varsLookup_cons] at hl
  rw [lenvLookup_bind]
  by_cases h : fv == fv'
  · simp only [h, ite_true, Option.some.injEq, Prod.mk.injEq] at hl ⊢
    obtain ⟨rfl, rfl⟩ := hl
    rw [lookup_bind_self]
  · simp only [h, Bool.false_eq_true, ite_false] at hl ⊢
    obtain ⟨k, hk⟩ := varsLookup_mem hl
    rw [lookup_bind_ne env v (hfresh _ hk)]
    exact hR fv' vid' ty' hl hty

/-- A world token (`.unit`) is bound in LCNF only: ingest's `letLit vid .unit .unit` may or may
    not be executed, the relation ignores it. -/
theorem varRel_bind_unit {vars : List (FVarId × VarId × LNIRType)} {ρ : LCNFImpure.LEnv}
    {env : VarEnv} (hR : VarRel vars ρ env) {fv : FVarId} {vid : VarId} (v : Val) :
    VarRel ((fv, vid, .unit) :: vars) (LCNFImpure.LEnv.bind ρ fv v) env := by
  intro fv' vid' ty' hl hty
  rw [varsLookup_cons] at hl
  rw [lenvLookup_bind]
  by_cases h : fv == fv'
  · simp only [h, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
    exact absurd hl.2.symm hty
  · simp only [h, Bool.false_eq_true, ite_false] at hl ⊢
    exact hR fv' vid' ty' hl hty

/-- Frame: binding an `LNIR0` temporary that no table entry names (`allocTemp`). -/
theorem varRel_frame {vars : List (FVarId × VarId × LNIRType)} {ρ : LCNFImpure.LEnv}
    {env : VarEnv} (hR : VarRel vars ρ env) {vid : VarId} (hfresh : VarFresh vars vid) (v : Val) :
    VarRel vars ρ (env.bind vid v) := by
  intro fv' vid' ty' hl hty
  obtain ⟨k, hk⟩ := varsLookup_mem hl
  rw [lookup_bind_ne env v (hfresh _ hk)]
  exact hR fv' vid' ty' hl hty

/-- Reading a related variable. -/
theorem varRel_lookup {vars : List (FVarId × VarId × LNIRType)} {ρ : LCNFImpure.LEnv}
    {env : VarEnv} (hR : VarRel vars ρ env) {fv : FVarId} {vid : VarId} {ty : LNIRType}
    (hl : varsLookup vars fv = some (vid, ty)) (hty : ty ≠ .unit) {v : Val}
    (hv : lenvLookup ρ fv = some v) : env.lookup? vid = some v :=
  (hR fv vid ty hl hty).symm.trans hv

/-! ## World-token erasure -/

/-- `true` iff the LCNF parameter is a world token (`lcVoid`, classified `.unit`). -/
def isWorldParam (p : Lean.Compiler.LCNF.Param .impure) : Bool :=
  match classifyImpureType? p.type with
  | .ok .unit => true
  | _ => false

/-- Drop the arguments bound to world-token parameters (`EmitC` drops `lcVoid`). -/
def eraseWorld : List (Lean.Compiler.LCNF.Param .impure) → List Val → List Val
  | p :: ps, v :: vs => if isWorldParam p then eraseWorld ps vs else v :: eraseWorld ps vs
  | _, _ => []

/-- `LNIR0`-level erasure: keep the values whose parameter is not `.unit`. -/
def eraseWorldArgs : List Param → List Val → List Val
  | p :: ps, v :: vs => if p.ty != .unit then v :: eraseWorldArgs ps vs else eraseWorldArgs ps vs
  | _, _ => []

/-- After erasure, `LNIR0` binds exactly the `eraseWorldParams` parameters to the kept values, and
    the result agrees with the full binding on every name `good` that no world parameter uses.
    Stated from any start environment `envB` that agrees with `envA` on `good`. -/
theorem bindParamList_eraseWorld_gen (good : VarId → Prop) : ∀ (ps : List Param) (vs : List Val)
    (envA envB env' : VarEnv),
    (∀ p ∈ ps, p.ty = .unit → ∀ x, good x → p.id ≠ x) →
    (∀ x, good x → envB.lookup? x = envA.lookup? x) →
    bindParamList ps vs envA = some env' →
    ∃ envE, bindParamList (Wave1Specs.eraseWorldParams ps) (eraseWorldArgs ps vs) envB = some envE ∧
      ∀ x, good x → envE.lookup? x = env'.lookup? x
  | [], [], envA, envB, env', _, hAB, h => by
    simp only [bindParamList, Option.some.injEq] at h
    subst h
    exact ⟨envB, by simp [Wave1Specs.eraseWorldParams, eraseWorldArgs, bindParamList], hAB⟩
  | p :: ps, v :: vs, envA, envB, env', hW, hAB, h => by
    simp only [bindParamList] at h
    have hW' : ∀ q ∈ ps, q.ty = .unit → ∀ x, good x → q.id ≠ x :=
      fun q hq => hW q (List.mem_cons_of_mem _ hq)
    by_cases hp : p.ty = .unit
    · have hpe : (p.ty != .unit) = false := by rw [hp]; rfl
      have hAB' : ∀ x, good x → envB.lookup? x = (envA.bind p.id v).lookup? x := fun x hx => by
        rw [lookup_bind_ne _ _ (Ne.symm (hW p (List.mem_cons_self ..) hp x hx))]; exact hAB x hx
      obtain ⟨envE, hE, hEq⟩ := bindParamList_eraseWorld_gen good ps vs _ envB env' hW' hAB' h
      refine ⟨envE, ?_, hEq⟩
      simpa only [Wave1Specs.eraseWorldParams, List.filter_cons, hpe, Bool.false_eq_true, ite_false,
        eraseWorldArgs] using hE
    · have hpe : (p.ty != .unit) = true := by
        revert hp; cases p.ty <;> intro hp <;> first | rfl | exact absurd rfl hp
      have hAB' : ∀ x, good x → (envB.bind p.id v).lookup? x = (envA.bind p.id v).lookup? x :=
        fun x hx => by
          simp only [LeanNative.Proofs.Passes.AiPccJoinProofs.lookup_bind]
          split
          · rfl
          · exact hAB x hx
      obtain ⟨envE, hE, hEq⟩ := bindParamList_eraseWorld_gen good ps vs _ _ env' hW' hAB' h
      refine ⟨envE, ?_, hEq⟩
      simpa only [Wave1Specs.eraseWorldParams, List.filter_cons, hpe, ite_true, eraseWorldArgs,
        bindParamList] using hE
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [bindParamList] at h

/-- Callee entry: binding the full parameter list (world tokens included) and binding the erased
    list agree on every name that no world parameter uses. -/
theorem bindParamList_eraseWorld (ps : List Param) (vs : List Val) (env' : VarEnv)
    (h : bindParamList ps vs [] = some env') :
    ∃ envE, bindParamList (Wave1Specs.eraseWorldParams ps) (eraseWorldArgs ps vs) [] = some envE ∧
      ∀ x, (∀ p ∈ ps, p.ty = .unit → p.id ≠ x) → envE.lookup? x = env'.lookup? x :=
  bindParamList_eraseWorld_gen (fun x => ∀ p ∈ ps, p.ty = .unit → p.id ≠ x) ps vs [] [] env'
    (fun p hp hu _ hx => hx p hp hu) (fun _ _ => rfl) h

/-! ## Oracle agreement (brief §3 (a)–(c)) -/

/-- `keepArgs` on values. -/
def keepVals : List Bool → List Val → List Val
  | true :: ks, v :: vs => v :: keepVals ks vs
  | false :: ks, _ :: vs => keepVals ks vs
  | _, _ => []

/-- Slot index of the scalar stored at byte `off` of a cell's scalar area. -/
def scalarSlotAtByte? : Nat → List (ScalarTy × BitVec 64) → Option Nat
  | _, [] => none
  | 0, _ :: _ => some 0
  | off, (s, _) :: rest =>
    if off < s.byteSize then none else (scalarSlotAtByte? (off - s.byteSize) rest).map (· + 1)

/-- `lean_ctor_set_*` at byte offset `byteOff` from the first object field (`EmitC` offsets). -/
def heapScalarSetAtByte (h : Heap) (a : Addr) (byteOff : Nat) (ty : ScalarTy) (bv : BitVec 64) :
    Option Heap := do
  let o ← h.lookup? a
  let objBytes := o.objs.length * 8
  if byteOff < objBytes then none
  else
    let slot ← scalarSlotAtByte? (byteOff - objBytes) o.scalars
    Wave1Specs.heapScalarSet h a slot ty bv

/-- The symbol ingest calls for a non-nullary callee. -/
def calleeCallSym (info : CalleeInfo) : String :=
  if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym

/-- Successful Lean-side step `(v, h')` is accepted by the `LNIR0` oracle with the same outcome. -/
def ExtAccepts (extN : String → List Val → Heap → (Val → Heap → Prop) → Prop) (sym : String)
    (args : List Val) (h : Heap) (out : Option (Val × Heap)) : Prop :=
  ∀ Q, (∃ v h', out = some (v, h') ∧ Q v h') → extN sym args h Q

/-- `OracleAgree callees extL extN` (brief §3):
    (a) every tabled non-nullary callee `f` behaves on the `LNIR0` side, at `calleeCallSym`, on the
        kept arguments, as `extL f` on the LCNF side; nullary non-extern constants are read through
        `__lnir_const_<sym>` with no arguments;
    (b) the `lean_native_rt_ctor_set*` shims implement the exclusive writes of `Wave1Specs`
        (`heapObjSet`, `heapScalarSet` at the `EmitC` byte offset, `heapTagSet`), returning `.unit`;
    (c) is the nullary case of (a). -/
def OracleAgree (callees : List (Lean.Name × CalleeInfo))
    (extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop)
    (extN : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  (∀ f info, (callees.find? (·.1 == f)).map (·.2) = some info →
    ∀ args h Q, extL f args h Q →
      (if info.arity == 0 && !info.isExtern then extN (constReadSym info.sym) [] h Q
       else extN (calleeCallSym info) (keepVals info.keep args) h Q)) ∧
  (∀ h a (i : Nat) y, ExtAccepts extN "lean_native_rt_ctor_set"
      [.ptr a, .word .i32 (BitVec.ofNat 64 i), y] h
      ((Wave1Specs.heapObjSet h a i y).map (Val.unit, ·))) ∧
  (∀ h a (i : Nat) bv, ExtAccepts extN "lean_native_rt_ctor_set_usize"
      [.ptr a, .word .i32 (BitVec.ofNat 64 i), .word .usize bv] h
      ((heapScalarSetAtByte h a (8 * i) .usize bv).map (Val.unit, ·))) ∧
  (∀ h a (off : Nat) (s : ScalarTy) bv,
      (s = .i8 ∨ s = .i16 ∨ s = .i32 ∨ s = .i64) →
      ExtAccepts extN ("lean_native_rt_ctor_set_uint" ++ toString (s.byteSize * 8))
        [.ptr a, .word .i32 (BitVec.ofNat 64 off), .word s bv] h
        ((heapScalarSetAtByte h a off s bv).map (Val.unit, ·))) ∧
  (∀ h a (tag : Nat), ExtAccepts extN "lean_native_rt_ctor_set_tag"
      [.ptr a, .word .i8 (BitVec.ofNat 64 tag)] h
      ((Wave1Specs.heapTagSet h a tag).map (Val.unit, ·)))

end LeanNative.Proofs.Ingest
