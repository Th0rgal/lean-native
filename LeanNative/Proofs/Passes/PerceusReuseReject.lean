import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.ValNormPost

/-!
# Perceus `rcDec`+`alloc` reuse fusion needs more than an address-insensitive oracle
(`LeanNative.Proofs.Passes.PerceusReuseReject`)

`PerceusReuse.perceusCode` rewrites `rcDec slot 1; alloc dst …` into `reuse dst slot …` when
`slot` has object type and is not a field of the new cell. With `rc = 1` the reference frees
the cell of `slot` and allocates a fresh one, while the optimized program writes the new cell in
place, at the address `slot` still holds. A later read of `slot` therefore sees a dangling
pointer in the reference and a live cell in the optimized program. Every primitive that reads a
dangling pointer is stuck, but an external oracle can test liveness.

`perceus_not_passSound_liveExt` turns this into a proven rejection. The oracle `liveExt`
reports whether its pointer argument is live. It is address-insensitive (`liveExt_extRename`:
it satisfies `ExtRename` for every `n₀` and module) and normalizing (`liveExt_extNorm`), and the
admission `strongAdm` requires a well-formed heap, bounded pointers and normalized words.
Still, `PerceusReuse.runModule` is **not** `PassSound`. So a `PassSound` theorem for Perceus
must restrict the fragment, for example to code whose continuation never reads `slot` after the
fused `rcDec`.

Smallest counterexample (`reuseModule`, one declaration `f (x0 : obj)`):

    dec x0; alloc x1 := ctor0 [] []; x2 := live(x0); ret x2

From `x0 ↦ ptr 0` and the one-cell heap `{0 ↦ ctor0, rc 1}`, the reference returns `imm 0`
(the cell was freed and the new one sits at address 1). The optimized code reuses address 0 and
returns `imm 1`.
-/

namespace LeanNative.Proofs.Passes.PerceusReuseReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ModRefines

/-- Body of the counterexample declaration. -/
def reuseCode : Code :=
  .rcDec 0 1 (.alloc 1 0 [] [] (.call 2 .obj "live" [0] (.ret 2)))

/-- The counterexample declaration `f (x0 : obj)`. -/
def reuseDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj, body := reuseCode }

/-- The counterexample module. -/
def reuseModule : Module := { moduleName := "reuse", decls := [reuseDecl] }

/-- An oracle that reports whether its single pointer argument is live (`imm 1`) or not (`imm 0`). -/
def liveExt : ExtOracle := fun _ args h Q =>
  ∃ a, args = [.ptr a] ∧ Q (.imm (if h.isLive a then 1 else 0)) h

/-- `liveExt` is address-insensitive: it commutes with every heap renaming. -/
theorem liveExt_extRename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf liveExt m) := by
  intro fn args args' hR hO ρ Q hx H hA
  obtain ⟨a, rfl, hq⟩ := hx
  cases args' with
  | nil => exact hA.elim
  | cons w ws =>
    obtain ⟨⟨b, hb, rfl⟩, hws⟩ := hA
    cases ws with
    | cons _ _ => exact hws.elim
    | nil =>
      refine ⟨b, rfl, ?_⟩
      rw [H.isLive_eq hb]
      exact ⟨ρ, aext_refl ρ, _, hR, hq, rfl, H⟩

/-- `liveExt` returns normalized results and leaves the heap unchanged. -/
theorem liveExt_extNorm (m : Module) : ExtNorm (progOf liveExt m) := by
  intro fn args h Q hx _ hH
  obtain ⟨a, ha, hq⟩ := hx
  exact ⟨a, ha, hq, trivial, hH⟩

/-- A strong admission: well-formed heap, pointers and roots below `nextAddr`, normalized words. -/
def strongAdm : DeclAdmitted := fun _ _ roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧
    (∀ r ∈ roots, r < h.nextAddr) ∧ EnvNorm env ∧ HeapNorm h

/-- The pass fuses `dec x0; alloc x1` into `reuse x1 x0`. -/
theorem perceus_reuse :
    (runDecl reuseDecl).body = .reuse 1 0 0 [] [] (.call 2 .obj "live" [0] (.ret 2)) := by
  rfl

/-- The one-cell input heap. -/
def heap0 : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }

/-- The postcondition "returns `imm 0`", which is `ObsClosed`. -/
def retZero : Val → Heap → Prop := fun v h => denote h v = some (.imm 0)

theorem retZero_obsClosed : ObsClosed [] retZero := by
  intro v1 h1 v2 h2 he hq
  have := congrArg Prod.fst he
  simp only [observe] at this
  unfold retZero at hq ⊢
  rw [← this]; exact hq

theorem strongAdm_heap0 : strongAdm "f" reuseDecl.params [] [(0, .ptr 0)] heap0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by simp, ?_, ?_⟩
  · intro c hc; simp [heap0] at hc; subst hc; decide
  · simp [KeysNodup, heap0]
  · intro a ha
    simp only [Heap.isLive, Heap.lookup?, heap0, List.find?_cons, List.find?_nil] at ha
    by_cases h : a = 0
    · subst h; decide
    · have h' : (0 == a) = false := by simpa using Ne.symm h
      simp [h'] at ha
  · intro a o ho b hb
    simp only [Heap.lookup?, heap0, List.find?_cons, List.find?_nil] at ho
    by_cases h : (0 == a) = true
    · simp [h] at ho; subst ho; simp at hb
    · simp [h] at ho
  · intro x a hx
    simp only [VarEnv.lookup?, List.find?_cons, List.find?_nil] at hx
    by_cases h : (0 == x) = true
    · simp [h] at hx; subst hx; decide
    · simp [h] at hx
  · intro p hp; simp at hp; subst hp; trivial
  · intro c hc; simp [heap0] at hc; subst hc; simp

/-- **Proven rejection.** Under the address-insensitive, normalizing oracle `liveExt`, Perceus reuse
    fusion makes `PerceusReuse.runModule` fail `PassSound`, even with the strong admission. -/
theorem perceus_not_passSound_liveExt :
    ¬ PassSound liveExt strongAdm (fun _ => True) LeanNative.Transform.PerceusReuse.runModule := by
  intro hP
  obtain ⟨-, hR⟩ := hP reuseModule trivial
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  have hd'eq : d' = runDecl reuseDecl := by
    have : (runModule reuseModule).decls.find? (·.name == "f") = some (runDecl reuseDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf liveExt reuseModule) [(0, .ptr 0)] [] heap0 reuseCode retZero := by
    refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0]) ?_
    refine .alloc rfl rfl rfl ?_
    refine .callExtern (Qmid := fun v _ => v = .imm 0) rfl rfl ⟨0, rfl, by decide⟩ ?_
    intro _ _ hv
    subst hv
    exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] _ heap0 retZero strongAdm_heap0 retZero_obsClosed hE
  rw [perceus_reuse] at hOpt
  cases hOpt with
  | reuse hsl hO hS hA hk =>
    cases hsl; cases hO; cases hS
    simp [heapReuse, heap0, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hk with
    | callInternal _ hF => cases hF
    | callExtern hargs _ hX hk2 =>
      cases hargs
      obtain ⟨a, ha, hq⟩ := hX
      cases ha
      have hret := hk2 _ _ hq
      cases hret with
      | ret hl _ hQ =>
        cases hl
        simp [retZero, denote, denoteAux, Heap.isLive, Heap.lookup?] at hQ
