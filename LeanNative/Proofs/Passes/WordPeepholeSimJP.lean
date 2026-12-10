import LeanNative.Proofs.Passes.WordPeepholeSimEnv

/-!
# WordPeephole simulation: join points and `cases` (`LeanNative.Proofs.Passes.WordPeepholeSimJP`)

* `JPRel eR eO` / `JpsRel`: a reference join-point closure and its optimized counterpart.
  They have the same id and parameters, related captured join points, a captured environment
  that agrees below some `B`, carries sound facts `w` and is normalized, and the optimized
  body is `peepholeCode` of the reference body under `w` with the parameters erased;
  `jpsRel_filter`, `jpsRel_find` follow `OmniEval.jp`/`OmniEval.jmp`.
* `matchCases_sim`: `matchCases` on the rewritten alternatives selects the rewritten branch,
  in an environment that agrees below `B` and on which the branch's facts are sound.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordPeepholeRules
open LeanNative.Proofs.Passes.ValNorm (EnvNorm)

/-- Facts available in a join-point body: those of the definition site, minus the params. -/
def jpFacts (ps : List Param) (w : WordEnv) : WordEnv := ps.foldl (fun acc p => eraseFact acc p.id) w

theorem jpFacts_eq (ps : List Param) (w : WordEnv) :
    jpFacts ps w = (ps.map (·.id)).foldl eraseFact w := by
  simp only [jpFacts, List.foldl_map]

mutual
/-- Relation between a reference join-point closure and its optimized counterpart. -/
def JPRel : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bodyR, .mk i' ps' capO cjO bodyO =>
    i = i' ∧ ps = ps' ∧ JpsRel cjR cjO ∧
    ∃ (w : WordEnv) (B nv : Nat), B ≤ nv ∧ bodyR.maxVar < B ∧ Agree B capR capO ∧
      FactsSound w capO ∧ EnvNorm capO ∧ bodyO = (peepholeCode (jpFacts ps w) nv bodyR).1

/-- Pointwise `JPRel` on join-point environments. -/
def JpsRel : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => JPRel a b ∧ JpsRel r s
  | _, _ => False
end

theorem jpRel_id : ∀ {a b : JPEntry}, JPRel a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [JPRel] at h; simp [JPEntry.id, h.1]

theorem jpsRel_filter (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, JpsRel l1 l2 →
      JpsRel (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => by simp [JpsRel]
  | a :: r, b :: s, h => by
    simp only [JpsRel] at h
    have hid := jpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, jpsRel_filter id h.2⟩
    · exact jpsRel_filter id h.2
  | [], _ :: _, h => by simp [JpsRel] at h
  | _ :: _, [], h => by simp [JpsRel] at h

theorem jpsRel_find (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, JpsRel l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ JPRel e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    simp only [JpsRel] at hR
    have hid := jpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact jpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => by simp [JpsRel] at hR


/-- `matchCases` on the rewritten alternatives picks the rewritten branch. -/
theorem matchCases_sim {B : Nat} {scrut : Val} {h : Heap} {envR envO : VarEnv} {w : WordEnv}
    (hA : Agree B envR envO) (hF : FactsSound w envO) :
    ∀ (alts : List (Alt Code)) (d : Option Code) (nv : Nat) {envR' : VarEnv} {br : Code},
      B ≤ nv → Code.maxVarAltList alts < B → (∀ c, d = some c → c.maxVar < B) →
      matchCases scrut h envR alts d = some (envR', br) →
      ∃ envO' w' nv', matchCases scrut h envO (peepholeAltList w nv alts).1
          (peepholeOpt w (peepholeAltList w nv alts).2 d).1 = some (envO', (peepholeCode w' nv' br).1) ∧
        Agree B envR' envO' ∧ FactsSound w' envO' ∧ B ≤ nv' ∧ br.maxVar < B
  | [], d, nv, envR', br, hnv, _, hd, hM => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨envO, w, nv, by simp [peepholeAltList, peepholeOpt, matchCases], hA, hF, hnv, hd _ rfl⟩
  | .litAlt l body :: rest, d, nv, envR', br, hnv, hB, hd, hM => by
    simp only [Code.maxVarAltList, Code.maxVarAlt] at hB
    simp only [matchCases] at hM
    simp only [peepholeAltList, peepholeAlt, matchCases]
    split at hM
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
      simp only [hc, ite_true]
      exact ⟨envO, w, nv, rfl, hA, hF, hnv, by omega⟩
    · rename_i hc
      simp only [hc]
      exact matchCases_sim hA hF rest d _ (Nat.le_trans hnv (peepholeCode_mono _ _ _)) (by omega) hd hM
  | .ctorAlt tag ob sb body :: rest, d, nv, envR', br, hnv, hB, hd, hM => by
    simp only [Code.maxVarAltList, Code.maxVarAlt] at hB
    simp only [matchCases] at hM
    simp only [peepholeAltList, peepholeAlt, matchCases]
    have hmono := Nat.le_trans hnv (peepholeCode_mono ((ob ++ sb.map Prod.fst).foldl eraseFact w) nv body)
    have hW : FactsSound ((ob ++ sb.map Prod.fst).foldl eraseFact w) envO :=
      factsSound_foldl_erase_frame hF (fun _ _ => rfl)
    split at hM
    · rename_i t
      split at hM
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
        simp only [hc, ite_true]
        exact ⟨envO, _, nv, rfl, hA, hW, hnv, by omega⟩
      · rename_i hc
        simp only [hc]
        exact matchCases_sim hA hF rest d _ hmono (by omega) hd hM
    · rename_i a
      split at hM
      · cases hM
      · rename_i o ho
        split at hM
        · rename_i htag
          simp only [htag, ite_true]
          split at hM
          · rename_i hemp
            simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
            simp only [hemp, ite_true]
            exact ⟨envO, _, nv, rfl, hA, hW, hnv, by omega⟩
          · rename_i hemp
            simp only [hemp]
            split at hM
            · rename_i hlen
              simp only [hlen, ite_true]
              simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
              refine ⟨_, _, nv, rfl, agree_foldl_bind _ (agree_foldl_bind _ hA), ?_, hnv, by omega⟩
              refine factsSound_foldl_erase_frame hF (frame_trans
                (frame_mono ?_ (frame_foldl_bind _ envO)) (frame_mono ?_ (frame_foldl_bind _ _)))
              · intro x hx
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                exact List.mem_append_left _ (List.of_mem_zip hp).1
              · intro x hx
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                exact List.mem_append_right _ (List.of_mem_zip hp).1
            · cases hM
        · rename_i htag
          simp only [htag]
          exact matchCases_sim hA hF rest d _ hmono (by omega) hd hM
    · cases hM
end LeanNative.Proofs.Passes.WordPeepholeSim
