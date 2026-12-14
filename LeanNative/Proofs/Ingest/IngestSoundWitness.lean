import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.LCNFEvalWit
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Unfold


/-!
# Non-vacuity witness for `ingest_sound_final` (`LeanNative.Proofs.Ingest.IngestSoundWitness`)

A real three-declaration `.impure` LCNF program: C1's `inc64` (`sampleImpureAddOneLCNF`), `callInc` (local
call of `inc64`) and `callExt` (call of the tabled extern `extAdd2`, C symbol `wit_ext_add2`).

- Checked clauses, closed by `decide` / `rfl`: `ProgInFragment`, `progSimFrag`, `ingestDecls = .ok`,
  `lowerImpureDecl = .ok` (each declaration). `MangleInjective` is `decide` after the three mangled names are
  computed: `Lean.Name.mangle` is defined through private well-founded helpers (`String.mangleAux`,
  `checkDisambiguation`) that neither `decide` nor the kernel reduces, so `mangle_decl` unfolds their
  equation lemmas character by character (`mangling_priv%` names the private constants).
- Environment hypotheses, satisfied by a concrete oracle pair: `extL` (`extAdd2 w = w + 2`), `extN`
  (`wit_ext_add2 w = w + 2`, plus `shimN`: the field writes `OracleAgree` (b)–(e) and `ShimAgree` require).
  `ExtResultsConform`, `OracleAgree`, `ShimAgree` hold; `InputsConform` holds for every `x : UInt64` on `{}`.
  `extN_not_vacuous`: the oracle does not accept `False` as postcondition of the extern.
- `wit_sound_inc64` / `wit_sound_callInc` / `wit_sound_callExt`: `ingest_sound_final` instantiated, giving
  `OmniEval progN envN [] {} body (· = x + 1 / x + 2 ∧ heap unchanged)` on the ingested module.
-/

open Lean Elab Term in
/-- The private helpers of `Lean.Compiler.NameMangling` by name (their bodies are well-founded, so neither
    `decide` nor the kernel evaluates `Name.mangle`; we unfold their equation lemmas instead). -/
elab "mangling_priv% " s:ident : term => do
  return mkConst (Name.num (`_private ++ `Lean.Compiler.NameMangling) 0 ++ s.getId.eraseMacroScopes)

/-- Evaluate `String.Internal.mangle` on a literal by unfolding `String.mangleAux` one character at a time. -/
macro "mangle_str" : tactic => `(tactic| (
  unfold String.Internal.mangle
  repeat (first
    | rw [mangling_priv% String.mangleAux.eq_def, dite_eq_left (by decide)]
    | (rw [mangling_priv% String.mangleAux.eq_def, dite_eq_right (by decide)]
       simp (config := {decide := true}) only [ite_true, ite_false]))
  decide))

open Lean Elab Tactic in
/-- Unfold a private `Lean.Compiler.NameMangling` definition in the goal (structural `Name.mangleAux`). -/
elab "unfold_mangling " s:ident : tactic => do
  let n := Name.num (`_private ++ `Lean.Compiler.NameMangling) 0 ++ s.getId.eraseMacroScopes
  liftMetaTactic1 fun g => Meta.unfoldTarget g n

/-- `checkDisambiguation m m.startPos = false` for a literal `m` whose first character is a letter other than
    `x`, `u`, `U` (one unfolding: the first character decides). -/
macro "check_disamb" : tactic => `(tactic| (
  rw [mangling_priv% Lean.checkDisambiguation.eq_def, dite_eq_left (by decide)]
  decide))

theorem cd_of {m s : String} (h : m = s)
    (hs : (mangling_priv% Lean.checkDisambiguation) s s.startPos = false) :
    (mangling_priv% Lean.checkDisambiguation) m m.startPos = false := by
  subst h; exact hs

/-- `mangleDeclName "" n = "l_" ++ s` for a one-component name `n = .str .anonymous s` of letters and digits. -/
macro "mangle_decl " h:term : tactic => `(tactic| (
  unfold LeanNative.IR.LCNFIngest.mangleDeclName
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  unfold Lean.Name.mangle
  unfold_mangling Lean.Name.mangleAux
  simp only []
  rw [ite_eq_right (by rw [cd_of $h (by check_disamb)]; decide), $h:term]
  decide))

namespace LeanNative.Proofs.Ingest.IngestSoundWitness
open Lean.Compiler.LCNF (Code LetDecl Arg Decl)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest LeanNative.Semantics.Wave1Specs

theorem m_inc64 : String.Internal.mangle "inc64" = "inc64" := by mangle_str
theorem m_callInc : String.Internal.mangle "callInc" = "callInc" := by mangle_str
theorem m_callExt : String.Internal.mangle "callExt" = "callExt" := by mangle_str


theorem mangle_inc64 : mangleDeclName "" `inc64 = "l_inc64" := by mangle_decl m_inc64
theorem mangle_callInc : mangleDeclName "" `callInc = "l_callInc" := by mangle_decl m_callInc
theorem mangle_callExt : mangleDeclName "" `callExt = "l_callExt" := by mangle_decl m_callExt

/-! ## The program: `inc64` (C1's witness), a local call, an extern call -/

def u64 : Lean.Expr := Lean.mkConst `UInt64
def fvA : Lean.FVarId := { name := `a0 }
def fvR : Lean.FVarId := { name := `r1 }

/-- `def n (a : UInt64) : UInt64 := callee a`. -/
def wrapDecl (n callee : Lean.Name) : Decl .impure :=
  { name := n, levelParams := [], type := .forallE `a u64 u64 .default,
    params := #[{ fvarId := fvA, binderName := `a, type := u64, borrow := false }], safe := true,
    value := .code (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap callee #[.fvar fvA] }
      (.return fvR)),
    recursive := false, inlineAttr? := none }

def callLocalDecl : Decl .impure := wrapDecl `callInc `inc64
def callExtDecl : Decl .impure := wrapDecl `callExt `extAdd2

/-- The extern `extAdd2 : UInt64 → UInt64` (C symbol `wit_ext_add2`, a project FFI symbol). -/
def extInfo : CalleeInfo :=
  { sym := "wit_ext_add2", keep := [true], params := [.scalar .i64], retTy := .scalar .i64, arity := 1,
    isExtern := false }

def callees : List (Lean.Name × CalleeInfo) := [(`extAdd2, extInfo)]

/-- LCNF-side oracle: `extAdd2 w = w + 2`, heap unchanged. -/
def extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop := fun fn args h Q =>
  fn = `extAdd2 ∧ ∃ w, args = [.word .i64 w] ∧ Q (.word .i64 (w + 2#64)) h

def lp : LProg := { decls := [sampleImpureAddOneLCNF, callLocalDecl, callExtDecl], extCall := extL }

/-! ## Checked clauses, by `decide` / `rfl` -/

theorem wit_inFrag : ProgInFragment lp callees = true := by decide
theorem wit_simFrag : progSimFrag lp callees = true := by decide

theorem wit_names : lp.decls.map (fun d => mangleDeclName "" d.name) = ["l_inc64", "l_callInc", "l_callExt"] := by
  simp only [lp, List.map, sampleImpureAddOneLCNF, callLocalDecl, callExtDecl, wrapDecl,
    mangle_inc64, mangle_callInc, mangle_callExt]

theorem wit_mangle : MangleInjective "" (lp.decls.map (·.name)) callees = true := by
  unfold MangleInjective
  simp only [List.map_map, Function.comp_def]
  rw [wit_names]
  decide

def witDecls : List LNIR0.Decl :=
  match ingestDecls "" callees lp.decls with
  | .ok ds => ds
  | .error _ => []

theorem wit_ingest : ingestDecls "" callees lp.decls = .ok witDecls := rfl

def lowered (d : Decl .impure) : LNIR0.Decl :=
  match lowerImpureDecl d "" 16384 callees with
  | .ok dN => dN
  | .error _ => default

theorem wit_lower_inc64 : lowerImpureDecl sampleImpureAddOneLCNF "" 16384 callees = .ok (lowered sampleImpureAddOneLCNF) := rfl
theorem wit_lower_callInc : lowerImpureDecl callLocalDecl "" 16384 callees = .ok (lowered callLocalDecl) := rfl
theorem wit_lower_callExt : lowerImpureDecl callExtDecl "" 16384 callees = .ok (lowered callExtDecl) := rfl

/-! ## Environment hypotheses: a concrete LNIR0 oracle satisfying them -/

/-- Outcomes of the `lean_native_rt_ctor_set*` shims: exactly the field writes that `OracleAgree` (b)–(e)
    and `ShimAgree` require (their union; the two contracts agree on in-range indices). -/
def shimN (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (∃ (a : Addr) (i : Nat) (y : Val) (h' : Heap), sym = "lean_native_rt_ctor_set" ∧ args = [.ptr a, .word .i32 (BitVec.ofNat 64 i), y] ∧
      heapObjSet h a i y = some h' ∧ Q .unit h') ∨
  (∃ (a : Addr) (i : Nat) (bv : BitVec 64) (h' : Heap), sym = "lean_native_rt_ctor_set_usize" ∧
      args = [.ptr a, .word .i32 (BitVec.ofNat 64 i), .word .usize bv] ∧
      heapScalarSetAtByte h a (8 * i) .usize bv = some h' ∧ Q .unit h') ∨
  (∃ (a : Addr) (off : Nat) (s : ScalarTy) (bv : BitVec 64) (h' : Heap), (s = .i8 ∨ s = .i16 ∨ s = .i32 ∨ s = .i64) ∧
      sym = "lean_native_rt_ctor_set_uint" ++ toString (s.byteSize * 8) ∧
      args = [.ptr a, .word .i32 (BitVec.ofNat 64 off), .word s bv] ∧
      heapScalarSetAtByte h a off s bv = some h' ∧ Q .unit h') ∨
  (∃ (a : Addr) (tag : Nat) (h' : Heap), sym = "lean_native_rt_ctor_set_tag" ∧ args = [.ptr a, .word .i8 (BitVec.ofNat 64 tag)] ∧
      heapTagSet h a tag = some h' ∧ Q .unit h') ∨
  (∃ (a : Addr) (i : Nat) (v : Val) (h' : Heap), sym = "lean_native_rt_ctor_set" ∧
      args = [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), v] ∧
      heapObjSet h a i v = some h' ∧ Q .unit h') ∨
  (∃ (a : Addr) (o : HeapObj) (i j : Nat) (b : BitVec 64) (h' : Heap), sym = "lean_native_rt_ctor_set_usize" ∧
      args = [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)), .word .usize b] ∧
      h.lookup? a = some o ∧ fieldSlot? o (i * 8) .usize = some j ∧ heapScalarSet h a j .usize b = some h' ∧
      Q .unit h') ∨
  (∃ (ty : Lean.Expr) (sw s : ScalarTy) (a : Addr) (o : HeapObj) (i off j : Nat) (b : BitVec 64) (h' : Heap), ssetShim? ty = .ok (sym, sw) ∧ scalarOfType? ty = some s ∧
      args = [.ptr a, .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 (8 * i + off))), .word s b] ∧
      h.lookup? a = some o ∧ fieldSlot? o (i * 8 + off) s = some j ∧ heapScalarSet h a j s b = some h' ∧
      Q .unit h') ∨
  (∃ (a : Addr) (c : Nat) (h' : Heap), sym = "lean_native_rt_ctor_set_tag" ∧
      args = [.ptr a, .word .i8 (ScalarTy.i8.clamp (BitVec.ofNat 64 c))] ∧ heapTagSet h a c = some h' ∧
      Q .unit h')

/-- LNIR0-side oracle: `wit_ext_add2 w = w + 2` (heap unchanged), plus the runtime shims. -/
def extN (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (sym = "wit_ext_add2" ∧ ∃ w, args = [.word .i64 w] ∧ Q (.word .i64 (w + 2#64)) h) ∨ shimN sym args h Q

def progN : ProgEnv := { decls := witDecls, extCall := extN }

theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem wit_extConf : ExtResultsConform callees lp.extCall := by
  intro fn info ht args h Q hh hE
  obtain ⟨rfl, w, rfl, hQ⟩ := hE
  have hi : info = extInfo := by
    have : tabled callees `extAdd2 = some extInfo := rfl
    rw [this] at ht; exact (Option.some.inj ht).symm
  subst hi
  refine ⟨rfl, w, rfl, hQ, ?_, hh⟩
  show valClsB (.word .i64 (w + 2#64)) (.word .i64) = true
  simp [valClsB, clamp_i64]

theorem wit_oracle : OracleAgree callees lp.extCall progN.extCall := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f info hf args h Q hE
    obtain ⟨rfl, w, rfl, hQ⟩ := hE
    have hi : info = extInfo := by
      have : (callees.find? (·.1 == `extAdd2)).map (·.2) = some extInfo := rfl
      rw [this] at hf; exact (Option.some.inj hf).symm
    subst hi
    exact Or.inl ⟨rfl, w, rfl, hQ⟩
  · intro h a i y Q ⟨v, h', ho, hQ⟩
    cases hs : heapObjSet h a i y <;> simp [hs] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact Or.inr (Or.inl ⟨a, i, y, _, rfl, rfl, hs, hQ⟩)
  · intro h a i bv Q ⟨v, h', ho, hQ⟩
    cases hs : heapScalarSetAtByte h a (8 * i) .usize bv <;> simp [hs] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact Or.inr (Or.inr (Or.inl ⟨a, i, bv, _, rfl, rfl, hs, hQ⟩))
  · intro h a off s bv hs4 Q ⟨v, h', ho, hQ⟩
    cases hs : heapScalarSetAtByte h a off s bv <;> simp [hs] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, off, s, bv, _, hs4, rfl, rfl, hs, hQ⟩)))
  · intro h a tag Q ⟨v, h', ho, hQ⟩
    cases hs : heapTagSet h a tag <;> simp [hs] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, tag, _, rfl, rfl, hs, hQ⟩))))

theorem witDecls_names : witDecls.map (·.name) = ["l_inc64", "l_callInc", "l_callExt"] := by
  rw [← wit_names]; rfl

theorem sset_sym {ty : Lean.Expr} {s : String} {sw : ScalarTy} (h : ssetShim? ty = .ok (s, sw)) :
    s = "lean_native_rt_ctor_set_uint8" ∨ s = "lean_native_rt_ctor_set_uint16" ∨
      s = "lean_native_rt_ctor_set_uint32" ∨ s = "lean_native_rt_ctor_set_uint64" := by
  unfold ssetShim? at h
  cases hc : classifyImpureType? ty with
  | error e => simp [hc, bind, Except.bind] at h
  | ok t =>
    simp only [hc, bind, Except.bind] at h
    split at h <;> simp_all

theorem wit_shim : ShimAgree progN where
  ext := by
    intro s hs
    rw [List.find?_eq_none]
    intro d hd
    have hn : d.name ∈ witDecls.map (·.name) := List.mem_map_of_mem hd
    rw [witDecls_names] at hn
    have : s ≠ d.name := by
      rcases hs with rfl | rfl | rfl | ⟨ty, sw, hsw⟩
      all_goals first
        | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
           rcases hn with h | h | h <;> rw [h] <;> decide)
        | (rcases sset_sym hsw with rfl | rfl | rfl | rfl <;>
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;>
           rcases hn with h | h | h <;> rw [h] <;> decide)
    intro hb; exact this (beq_iff_eq.1 hb).symm
  oset := fun _ h' a i v _ hs hQ =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, v, h', rfl, rfl, hs, hQ⟩)))))
  uset := fun _ h' a o i j b _ hl hf hs hQ =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, o, i, j, b, h', rfl, rfl, hl, hf, hs, hQ⟩))))))
  sset := fun ty _ sw s _ h' a o i off j b _ hsh hsc hl hf hs hQ =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨ty, sw, s, a, o, i, off, j, b, h', hsh, hsc, rfl, hl, hf, hs, hQ⟩)))))))
  setTag := fun _ h' a c _ hs hQ =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, c, h', rfl, rfl, hs, hQ⟩)))))))

/-! ## Inputs and LCNF runs -/

theorem args_u64 (p : Lean.Compiler.LCNF.Param .impure) (hp : p.type = u64) (x : BitVec 64) :
    argsConformB [p] [.word .i64 x] = true := by
  unfold argsConformB; rw [hp]
  show (valClsB (.word .i64 x) (.word .i64) && argsConformB [] []) = true
  simp [valClsB, clamp_i64, argsConformB]

theorem wit_inputs_inc64 (x : BitVec 64) : InputsConform sampleImpureAddOneLCNF [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩
theorem wit_inputs_callInc (x : BitVec 64) : InputsConform callLocalDecl [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩
theorem wit_inputs_callExt (x : BitVec 64) : InputsConform callExtDecl [.word .i64 x] {} :=
  ⟨args_u64 _ rfl x, heapConformB_empty⟩

theorem hnp_inc64 : ∀ ws, lcnfScalarFap `inc64 ws = none := fun _ => rfl
theorem hnp_ext : ∀ ws, lcnfScalarFap `extAdd2 ws = none := fun _ => rfl

theorem ev_inc64 (x : BitVec 64) :
    LCNFEval lp [(⟨`x0⟩, .word .i64 x)] [] {} (LCNFEvalWit.inc64BodyWith ``UInt64.add)
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  LCNFEvalWit.inc64_lcnfEval lp x {}

theorem ev_callInc (x : BitVec 64) :
    LCNFEval lp [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `inc64 #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  .fapLocal rfl rfl hnp_inc64 rfl LCNFEvalWit.inc64_value (LCNFEvalWit.inc64_bind x) (ev_inc64 x)
    (fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩)

theorem ev_callExt (x : BitVec 64) :
    LCNFEval lp [(fvA, .word .i64 x)] [] {}
      (.let { fvarId := fvR, binderName := `r, type := u64, value := .fap `extAdd2 #[.fvar fvA] } (.return fvR))
      (fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) :=
  .fapExt (Qmid := fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) rfl rfl hnp_ext rfl ⟨rfl, x, rfl, rfl, rfl⟩
    (fun _ _ ⟨hv, hh⟩ => .ret rfl (by subst hv; rfl) ⟨by subst hv; rfl, hh⟩)

/-! ## `ingest_sound_final`, instantiated: concrete `OmniEval` conclusions on the ingested module -/

/-- `inc64 x` (C1's witness): the lowered body returns `x + 1` with the heap unchanged. -/
theorem wit_sound_inc64 (x : BitVec 64) :
    ∃ envN, bindParamList (lowered sampleImpureAddOneLCNF).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered sampleImpureAddOneLCNF).body
        (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf wit_oracle wit_shim wit_ingest
    wit_mangle (d := sampleImpureAddOneLCNF) (by simp [lp]) wit_lower_inc64 LCNFEvalWit.inc64_value
    (wit_inputs_inc64 x) (LCNFEvalWit.inc64_bind x) (ev_inc64 x)
  ⟨envN, hb, hO⟩

/-- Local call `callInc x = inc64 x`: through `callInternal` into the lowered `inc64`. -/
theorem wit_sound_callInc (x : BitVec 64) :
    ∃ envN, bindParamList (lowered callLocalDecl).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered callLocalDecl).body
        (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf wit_oracle wit_shim wit_ingest
    wit_mangle (d := callLocalDecl) (by simp [lp]) wit_lower_callInc rfl (wit_inputs_callInc x) rfl (ev_callInc x)
  ⟨envN, hb, hO⟩

/-- Extern call `callExt x = extAdd2 x`: through `callExtern` to `wit_ext_add2`. -/
theorem wit_sound_callExt (x : BitVec 64) :
    ∃ envN, bindParamList (lowered callExtDecl).params [.word .i64 x] [] = some envN ∧
      OmniEval progN envN [] {} (lowered callExtDecl).body
        (fun v h' => v = .word .i64 (x + 2#64) ∧ h' = {}) :=
  let ⟨envN, hb, hO, _⟩ := ingest_sound_final wit_inFrag wit_simFrag wit_extConf wit_oracle wit_shim wit_ingest
    wit_mangle (d := callExtDecl) (by simp [lp]) wit_lower_callExt rfl (wit_inputs_callExt x) rfl (ev_callExt x)
  ⟨envN, hb, hO⟩

/-- The LNIR0 oracle is not degenerate: it does not accept the empty postcondition on the extern
    (so `wit_sound_callExt` is not obtained from an oracle that "returns into `False`"). -/
theorem extN_not_vacuous (w : BitVec 64) (h : Heap) : ¬ extN "wit_ext_add2" [.word .i64 w] h (fun _ _ => False) := by
  rintro (⟨_, _, _, hQ⟩ | hS)
  · exact hQ
  · rcases hS with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, hs4, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rcases hs4 with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rcases sset_sym h1 with h | h | h | h <;> exact absurd h (by decide)
    · exact absurd h1 (by decide)

end LeanNative.Proofs.Ingest.IngestSoundWitness
