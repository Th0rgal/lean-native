import LeanNative.Proofs.Ingest.IngestSimHeapCtor
import LeanNative.Proofs.Ingest.IngestRelLCNF

/-!
# Track C (stream C3): `LCNFEval` facts about `releaseFields` (`IngestSimHeapReset`)

Bounds on `releaseFields` (`releaseFields_le`, `releaseFields_len`) and `reset_dec_lcnf` (a `reset`
followed by `dec t 1` frees the released cell). The simulation steps for the faithful `reset`/`reuse`
lowering are in `IngestSimReset`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- `releaseFields` only succeeds within the cell's object fields. -/
theorem releaseFields_le {h : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1) :
    ∀ (i : Nat) {h1 : Heap}, releaseFields h a i = some h1 → i ≤ o.objs.length
  | 0, _, _ => Nat.zero_le _
  | i + 1, h3, e => by
    simp only [releaseFields, Option.bind_eq_bind] at e
    cases e1 : releaseFields h a i with
    | none => rw [e1] at e; cases e
    | some h1 =>
      have hi := releaseFields_le hlook hrc i e1
      obtain ⟨hl1, -⟩ := releaseFields_erase hlook hrc i h1 hi e1
      rw [e1] at e
      simp only [Option.bind_some, hl1] at e
      refine Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi (fun heq => ?_))
      have : (releasedObj o i).objs[i]? = none := by
        simp [releasedObj, heq]
      rw [this] at e
      cases e

theorem releaseFields_len {h hL : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1)
    {n : Nat} (hrel : releaseFields h a n = some hL) :
    ∃ oL, hL.lookup? a = some oL ∧ oL.objs.length = o.objs.length := by
  have hle := releaseFields_le hlook hrc n hrel
  obtain ⟨hl, -⟩ := releaseFields_erase hlook hrc n hL hle hrel
  exact ⟨_, hl, by simp [releasedObj]; omega⟩

theorem argVals_length {ρ : LEnv} {args : Array (Lean.Compiler.LCNF.Arg .impure)} {vs : List Val}
    (h : argVals ρ args = some vs) : vs.length = args.size := by
  rw [mapM_length_of_some args.toList h]; simp

/-! ## The `dec t 1` consumer (`ResetDisciplined`'s second exit) -/

theorem decList_append (fuel : Nat) : ∀ (xs ys : List Val) (h : Heap),
    heapRcDecList fuel h (xs ++ ys) = (heapRcDecList fuel h xs).bind fun h' => heapRcDecList fuel h' ys
  | [], ys, h => by simp [heapRcDecList]
  | x :: xs, ys, h => by
    simp only [List.cons_append, heapRcDecList, Option.bind_eq_bind]
    cases heapRcDecAux fuel h x 1 with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact decList_append fuel xs ys h1

theorem decList_replicate_imm0 (fuel : Nat) (h : Heap) : ∀ (n : Nat),
    heapRcDecList fuel h (List.replicate n (Val.imm 0)) = some h
  | 0 => by simp [heapRcDecList]
  | n + 1 => by
    simp only [List.replicate_succ, heapRcDecList, Option.bind_eq_bind]
    cases fuel <;> simp only [heapRcDecAux, Option.bind_some, decList_replicate_imm0 _ h n]

/-- **`reset` then `dec t 1`** against `LCNFEval` (`releaseFields`, then freeing the released cell)
    is `LNIR0`'s single `heapRcDec` of the un-released cell (ingest lowers the `reset` to a copy). -/
theorem reset_dec_lcnf {h hL h2 : Heap} {a : Addr} {o : HeapObj} {n : Nat}
    (hlook : h.lookup? a = some o) (hrc : o.rc = 1) (hrel : releaseFields h a n = some hL)
    (hdec : heapRcDec hL (.ptr a) 1 = some h2) : heapRcDec h (.ptr a) 1 = some h2 := by
  have hle := releaseFields_le hlook hrc n hrel
  obtain ⟨hl, hd⟩ := releaseFields_erase hlook hrc n hL hle hrel
  -- the LCNF free of the released cell
  have hLpos := LeanNative.Proofs.Passes.HeapRename.eraseCell_length_lt hl
  simp only [heapRcDec] at hdec
  obtain ⟨L, hL1⟩ : ∃ L, hL.cells.length = L + 1 := ⟨hL.cells.length - 1, by omega⟩
  rw [hL1] at hdec
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, releasedObj,
    show (o.rc < 1) = False from by simp [hrc], show (1 < o.rc) = False from by simp [hrc],
    ite_false] at hdec
  rw [decList_append, decList_replicate_imm0, Option.bind_some] at hdec
  -- the LNIR0 free of the original cell
  have hpos := LeanNative.Proofs.Passes.HeapRename.eraseCell_length_lt hlook
  simp only [heapRcDec]
  obtain ⟨H, hH⟩ : ∃ H, h.cells.length = H + 1 := ⟨h.cells.length - 1, by omega⟩
  rw [hH]
  simp only [heapRcDecAux, hlook, Option.bind_eq_bind, Option.bind_some,
    show (o.rc < 1) = False from by simp [hrc], show (1 < o.rc) = False from by simp [hrc], ite_false]
  rw [← List.take_append_drop n o.objs, decList_append,
    LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel _ hd H (by omega), Option.bind_some]
  have hlenE : (hL.eraseCell a).cells.length ≤ H := by
    have := LeanNative.Proofs.Passes.HeapRename.heapRcDecList_length_le _ hd
    omega
  exact LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel _ hdec H hlenE

end LeanNative.Proofs.Ingest
