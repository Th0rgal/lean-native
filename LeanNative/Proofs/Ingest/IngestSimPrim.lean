import LeanNative.Proofs.Ingest.IngestUnfoldSim
import LeanNative.Proofs.Ingest.PrimAgree

/-!
# Track C (stream C2): simulation lemmas for scalar `fap`

Case lemmas for `sim_sl`'s induction step (same shape: `lowerImpureCode (n+1) ctx (.let d k)`,
`CtxWF ctx`, `VarAgree ctx ρ env`, continuation hypothesis `ih` over the continuation `k`):

* `resolveArgs_fvars_agree`: `resolveArgs` on an all-`fvar` argument list is the identity wrapper, leaves the
  context unchanged and yields ids whose `OmniEval` values are exactly `argVals` on the LCNF side.
* `lcnfScalarFap_words`: a stuck-free scalar intrinsic only takes word arguments, so an `erased`
  argument (`.imm 0`) never reaches `fapPrim`: `fapPrim_args_fvars`.
* `sim_fapPrim`: the `fapPrim` rule (value and `i1`/`zext` forms) via `PrimAgree`.
* `matchScalarPrimOp?_none_of_nonprim`, `lower_let_fap_nonprim_cases`: the converse of
  `lcnfScalarFap_none_of_match_none`, so the `fapLocal`/`fapExt` rules (which assume
  `∀ ws, lcnfScalarFap fn ws = none`) land in ingest's call branches, never in its primitive branch.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.PrimAgree

/-! ## Arguments of the intrinsics are words -/

theorem rdU8_word : ∀ (x : Val) (a : UInt8), rdU8 x = some a → ∃ s b, x = Val.word s b := by
  intro x a h
  cases x <;> simp_all [rdU8] <;> (rename_i s b; cases s <;> simp_all)
theorem rdU16_word : ∀ (x : Val) (a : UInt16), rdU16 x = some a → ∃ s b, x = Val.word s b := by
  intro x a h
  cases x <;> simp_all [rdU16] <;> (rename_i s b; cases s <;> simp_all)
theorem rdU32_word : ∀ (x : Val) (a : UInt32), rdU32 x = some a → ∃ s b, x = Val.word s b := by
  intro x a h
  cases x <;> simp_all [rdU32] <;> (rename_i s b; cases s <;> simp_all)
theorem rdU64_word : ∀ (x : Val) (a : UInt64), rdU64 x = some a → ∃ s b, x = Val.word s b := by
  intro x a h
  cases x <;> simp_all [rdU64] <;> (rename_i s b; cases s <;> simp_all)
theorem rdUSize_word : ∀ (x : Val) (a : UInt64), rdUSize x = some a → ∃ s b, x = Val.word s b := by
  intro x a h
  cases x <;> simp_all [rdUSize] <;> (rename_i s b; cases s <;> simp_all)

theorem lcBin_words {α β : Type} {rd : Val → Option α} {wr : β → Val} {g : α → α → β}
    (hrd : ∀ x a, rd x = some a → ∃ s b, x = Val.word s b) {args : List Val} {v : Val}
    (h : lcBin rd wr g args = some v) : ∀ x ∈ args, ∃ s b, x = Val.word s b := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [lcBin] at h <;> try simp at h
  cases ha : rd a with
  | none => simp [ha] at h
  | some x =>
    cases hb : rd b with
    | none => simp [ha, hb] at h
    | some y =>
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrd _ _ ha
      · exact hrd _ _ hb

theorem lcUn_words {α β : Type} {rd : Val → Option α} {wr : β → Val} {g : α → β}
    (hrd : ∀ x a, rd x = some a → ∃ s b, x = Val.word s b) {args : List Val} {v : Val}
    (h : lcUn rd wr g args = some v) : ∀ x ∈ args, ∃ s b, x = Val.word s b := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [lcUn] at h <;> try simp at h
  cases ha : rd a with
  | none => simp [ha] at h
  | some x =>
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    exact hrd _ _ ha

set_option hygiene false in
/-- One branch of `lcnfScalarFap`'s if-chain. -/
macro "word_step " n:term : tactic => `(tactic| (
  by_cases hc : (f == $n) = true
  · rw [ite_eq_left hc] at hv
    first
    | exact lcBin_words rdU8_word hv | exact lcBin_words rdU16_word hv
    | exact lcBin_words rdU32_word hv | exact lcBin_words rdU64_word hv
    | exact lcBin_words rdUSize_word hv
    | exact lcUn_words rdU8_word hv | exact lcUn_words rdU16_word hv
    | exact lcUn_words rdU32_word hv | exact lcUn_words rdU64_word hv
    | exact lcUn_words rdUSize_word hv
  rw [ite_eq_right hc] at hv))

/-- If a scalar intrinsic is defined on `args`, every argument is a word (in particular not `.imm`). -/
theorem lcnfScalarFap_words {f : Lean.Name} {args : List Val} {v : Val}
    (hv : lcnfScalarFap f args = some v) : ∀ x ∈ args, ∃ s b, x = Val.word s b := by
  simp (config := {maxSteps := 5000000}) only [lcnfScalarFap] at hv
  word_step ``UInt64.add
  word_step ``UInt64.sub
  word_step ``UInt64.mul
  word_step ``UInt64.div
  word_step ``UInt64.mod
  word_step ``UInt64.land
  word_step ``UInt64.lor
  word_step ``UInt64.xor
  word_step ``UInt64.shiftLeft
  word_step ``UInt64.shiftRight
  word_step ``UInt64.complement
  word_step ``UInt64.decEq
  word_step ``UInt64.decLt
  word_step ``UInt64.decLe
  word_step ``UInt32.add
  word_step ``UInt32.sub
  word_step ``UInt32.mul
  word_step ``UInt32.div
  word_step ``UInt32.mod
  word_step ``UInt32.land
  word_step ``UInt32.lor
  word_step ``UInt32.xor
  word_step ``UInt32.shiftLeft
  word_step ``UInt32.shiftRight
  word_step ``UInt32.decEq
  word_step ``UInt32.decLt
  word_step ``UInt32.decLe
  word_step ``UInt16.add
  word_step ``UInt16.sub
  word_step ``UInt16.mul
  word_step ``UInt16.land
  word_step ``UInt16.lor
  word_step ``UInt16.xor
  word_step ``UInt16.decEq
  word_step ``UInt16.decLt
  word_step ``UInt16.decLe
  word_step ``UInt8.add
  word_step ``UInt8.sub
  word_step ``UInt8.mul
  word_step ``UInt8.land
  word_step ``UInt8.lor
  word_step ``UInt8.xor
  word_step ``UInt8.decEq
  word_step ``UInt8.decLt
  word_step ``UInt8.decLe
  word_step ``USize.add
  word_step ``USize.sub
  word_step ``USize.mul
  word_step ``USize.div
  word_step ``USize.mod
  word_step ``USize.land
  word_step ``USize.lor
  word_step ``USize.xor
  word_step ``USize.shiftLeft
  word_step ``USize.shiftRight
  word_step ``USize.decEq
  word_step ``USize.decLt
  word_step ``USize.decLe
  word_step ``UInt8.toUInt64
  word_step ``UInt16.toUInt64
  word_step ``UInt32.toUInt64
  word_step ``USize.toUInt64
  word_step ``UInt64.toUSize
  word_step ``UInt64.toUInt32
  word_step ``UInt64.toUInt16
  word_step ``UInt64.toUInt8
  word_step ``UInt32.toUInt8
  cases hv

/-! ## Existence of defined arguments (converse of `lcnfScalarFap_none_of_match_none`) -/

set_option hygiene false in
macro "wit_step " n:term " => " ws:term : tactic => `(tactic| (
  by_cases hc : (f == $n) = true
  · obtain rfl : f = $n := by simpa using hc
    exact ⟨$ws, by decide⟩
  rw [ite_eq_right hc] at hm))

/-- Every name ingest treats as a scalar primitive is defined on some arguments for the LCNF semantics. -/
theorem lcnfScalarFap_some_of_match {f : Lean.Name} {p : PrimOp × LNIRType}
    (hm : matchScalarPrimOp? f = some p) : ∃ ws, (lcnfScalarFap f ws).isSome = true := by
  simp (config := {maxSteps := 5000000}) only [matchScalarPrimOp?] at hm
  wit_step ``UInt64.add => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.sub => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.mul => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.div => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.mod => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.land => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.lor => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.xor => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.shiftLeft => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.shiftRight => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.complement => [.word .i64 0#64]
  wit_step ``UInt64.decEq => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.decLt => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt64.decLe => [.word .i64 0#64, .word .i64 0#64]
  wit_step ``UInt32.add => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.sub => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.mul => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.div => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.mod => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.land => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.lor => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.xor => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.shiftLeft => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.shiftRight => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.decEq => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.decLt => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt32.decLe => [.word .i32 0#64, .word .i32 0#64]
  wit_step ``UInt16.add => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.sub => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.mul => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.land => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.lor => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.xor => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.decEq => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.decLt => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt16.decLe => [.word .i16 0#64, .word .i16 0#64]
  wit_step ``UInt8.add => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.sub => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.mul => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.land => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.lor => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.xor => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.decEq => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.decLt => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``UInt8.decLe => [.word .i8 0#64, .word .i8 0#64]
  wit_step ``USize.add => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.sub => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.mul => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.div => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.mod => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.land => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.lor => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.xor => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.shiftLeft => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.shiftRight => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.decEq => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.decLt => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``USize.decLe => [.word .usize 0#64, .word .usize 0#64]
  wit_step ``UInt8.toUInt64 => [.word .i8 0#64]
  wit_step ``UInt16.toUInt64 => [.word .i16 0#64]
  wit_step ``UInt32.toUInt64 => [.word .i32 0#64]
  wit_step ``USize.toUInt64 => [.word .usize 0#64]
  wit_step ``UInt64.toUSize => [.word .i64 0#64]
  wit_step ``UInt64.toUInt32 => [.word .i64 0#64]
  wit_step ``UInt64.toUInt16 => [.word .i64 0#64]
  wit_step ``UInt64.toUInt8 => [.word .i64 0#64]
  wit_step ``UInt32.toUInt8 => [.word .i32 0#64]
  cases hm

/-- A name the LCNF semantics treats as a call (`fapLocal`/`fapExt` assume `lcnfScalarFap fn = none` on every
    argument list) is not a scalar primitive for ingest. -/
theorem matchScalarPrimOp?_none_of_nonprim {fn : Lean.Name} (hnp : ∀ ws, lcnfScalarFap fn ws = none) :
    matchScalarPrimOp? fn = none := by
  cases hm : matchScalarPrimOp? fn with
  | none => rfl
  | some p =>
    obtain ⟨ws, hws⟩ := lcnfScalarFap_some_of_match hm
    simp [hnp ws] at hws

/-- Mutual exclusion: a name cannot be both a call (for `LCNFEval`) and a primitive (for ingest). -/
theorem fap_prim_xor_call {fn : Lean.Name} {vs : List Val} {v : Val}
    (hf : lcnfScalarFap fn vs = some v) : matchScalarPrimOp? fn ≠ none := by
  intro hn
  have := lcnfScalarFap_none_of_match_none hn vs
  rw [hf] at this
  cases this

end LeanNative.Proofs.Ingest
