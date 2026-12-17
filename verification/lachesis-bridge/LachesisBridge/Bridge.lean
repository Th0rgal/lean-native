import Proofs.Exist.Decoded
import Proofs.Kit.Finish
import Proofs.Kit.Annot
import LachesisBridge.MirroredModel

/-! One CTA, two lanes. The launch supplies %tid.x in register 0. Shared addresses
are relocated by sharedBase; global offsets index a separate zeroed allocation.
This is a hand translation, not a theorem about decoding or evaluator refinement. -/
namespace LachesisBridge
open Lachesis Lachesis.Front Lachesis.Exist Lachesis.Exec LeanNative.CUDA
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def launch : KLaunch where
  grid := (1,1,1)
  block := (2,1,1)
  dyn := 0
  args := []
  allocs := [⟨0,16,fun _ => some 0⟩]

def kernel (sync : Bool) : KDecoded where
  body := [(none, .alu (.mulLo 64) 1 [.reg 0, .imm 8]),
           (none, .alu (.xor 64) 2 [.reg 1, .imm 8]),
           (none, .st .weak (.sp .shared) 8 (.disp 1 64 1024) [.reg 0])] ++
          (if sync then [(none, .bar (.imm 0) (.imm 0) true)] else []) ++
          [(none, .ld .weak (.sp .shared) 8 [3] (.disp 2 64 1024)),
           (none, .st .weak (.sp .global) 8 (.reg 1) [.reg 3]), (none, .exit)]
  sregs := [.tid .x]
  V := ⟨[{name := "s", space := .shared, base := sharedBase, size := 16, align := 8}]⟩
  ext := none
  dirs := []
  cluster := (1,1,1)
  paired := false
  warned := {}

abbrev Th := Fin launch.nctas × Fin launch.nthreads
abbrev Exchange := launch.prog (kernel true)
abbrev DropBar := launch.prog (kernel false)
abbrev env (t : Th) := launch.env (kernel true) t.1 t.2
abbrev Rec := StepOut Loc
abbrev State := TState Reg

theorem exchange_bar_at (t : Th) : (env t).code[3]? = some (none, .bar (.imm 0) (.imm 0) true) := rfl
theorem exchange_no_cancel (t : Th) : (env t).NoCancel := by
  intro g a b c
  change (g, Instr.tryCancel a b c) ∉ (kernel true).body
  simp [kernel]

theorem geometry : Cluster.Frame launch (kernel true) := by
  refine ⟨⟨?_,?_⟩, by unfold Clusters.Tiles; decide, ?_, ?_, ?_⟩
  · simp [KDecoded.vars, kernel]
  · simp [KDecoded.vars, kernel, sharedBase]
  · intro h; cases h
  · simp [Realizable.Elements, launch]
  · simp [KDecoded.vars, kernel]

def Proper (r : Rec) : Prop := r.unit = [] ∧ ∀ a, Ev.acc a ∈ r.own.flatten →
  Uniform Exchange a.fp ∧ a.fp.Nodup

theorem footprint (t : Th) {w al k n fp} (h : (env t).bytes w al k n = some fp) :
    Uniform Exchange fp ∧ fp.Nodup := by
  obtain ⟨hn,_,hw⟩ := geometry.bytes (t := t.2) t.1.isLt h
  exact ⟨⟨_, fun l hl => (hw l hl).width (kernel true)⟩,hn⟩

theorem proper_step (t : Th) {s z r} (h : Valid (env t) s r z) : Proper r := by
  have pc : s.pc < 7 := by
    by_contra hn
    have he : (env t).code[s.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hn)
    simp [Valid, he] at h
  generalize hp : s.pc = p at pc
  interval_cases p
  · obtain ⟨rfl,_⟩ := valid_alu (o := .mulLo 64) (d := 1) (srcs := [.reg 0,.imm 8]) (by rw [hp]; rfl) h
    simp [Proper]
  · obtain ⟨rfl,_⟩ := valid_alu (o := .xor 64) (d := 2) (srcs := [.reg 1,.imm 8]) (by rw [hp]; rfl) h
    simp [Proper]
  · obtain ⟨l,rfl,hl,_⟩ := valid_st (sem := .weak) (sp := .sp .shared) (k := 8)
      (a := .disp 1 64 1024) (x := .reg 0) (by rw [hp]; rfl) h
    simpa [Proper] using footprint t hl
  · rcases barSync_step (by rw [hp]; rfl) rfl h with ⟨_,_,_,_,_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩
    · simp [Proper,barRec,Uniform]
    · simp [Proper,badRec]
  · obtain ⟨l,_,_,rfl,hl,_⟩ := valid_ld (sem := .weak) (sp := .sp .shared) (k := 8)
      (a := .disp 2 64 1024) (d := 3) (by rw [hp]; rfl) h
    simpa [Proper] using footprint t hl
  · obtain ⟨l,rfl,hl,_⟩ := valid_st (sem := .weak) (sp := .sp .global) (k := 8)
      (a := .reg 1) (x := .reg 3) (by rw [hp]; rfl) h
    simpa [Proper] using footprint t hl
  · obtain ⟨rfl,_⟩ := valid_exit (by rw [hp]; rfl) h
    simp [Proper]

theorem exchange_fit : Fit Exchange := by
  refine { launch := launch.prog_launch_of_tiles _ geometry.tiles
           fails := .inl ⟨0,rfl⟩
           places := fun _ _ h e => Prod.ext (Fin.ext h) (Fin.ext e)
           meets := ?_, fresh := fun _ _ => rfl, shared := ?_
           barriers := fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩
           counts := counts_of_immediate rfl
           words := ?_, locate := ?_, widths := ?_, nodup := ?_
           polls := ?_, aligned := ?_, allocators := ?_, cells := ?_, pairs := ?_ }
  · intro t u n m
    change Loc.meet t.1 (t.2.val/32) n = Loc.meet u.1 (u.2.val/32) m ↔
      n = m ∧ t.1.val = u.1.val ∧ t.2.val/32 = u.2.val/32
    rw [Loc.meet.injEq]; tauto
  · rintro ⟨c,t⟩ ⟨c',u⟩ _
    have : c = c' := Subsingleton.elim (α := Fin 1) c c'
    subst c'
    exact ⟨rfl,funext fun n => funext fun ins => Realizable.Layout.matrix_tid
      (ℓ := launch) (d := kernel true) (t := t) (u := u) n ins rfl,rfl,rfl⟩
  · refine ⟨fun _ _ => ⟨rfl,?_⟩,fun _ _ => ⟨rfl,?_⟩,?_⟩
    · rintro ⟨_,_,h⟩; cases h
    · rintro ⟨_,_,h⟩; cases h
    · rintro l (⟨t,a,ha,rfl | ⟨_,he,_⟩⟩ | ⟨_,_,rfl⟩)
      · obtain rfl : Loc.alloc t.1 = l := Option.some.inj ha; rfl
      · cases he
      · rfl
  · intro t w n l e
    have h := Realizable.Layout.locate (ℓ := launch) (d := kernel true) (c := t.1)
      (t := t.2) (w := w) (al := 1) (n := n) e
    unfold Realizable.Layout.Data at h
    split at h
    · obtain ⟨_,_,_,rfl⟩ := h; exact ⟨(by intro h; cases h),fun _ => rfl⟩
    · rename_i ne
      refine ⟨?_,fun h => absurd h ne⟩
      obtain ⟨p,h⟩ := h
      change (kernel true).V.spaceOf l ≠ .res
      cases l <;> simp only [Loc.ByteAt] at h
      case heap => simp [Vars.spaceOf]
      case byte v u b => cases u with
        | none => simp only [Vars.spaceOf]; split <;> simp
        | some q => obtain ⟨_,q⟩ := q; cases q <;> simp [Vars.spaceOf]
  · intro t s r z h
    obtain ⟨hu,ha⟩ := proper_step t h
    exact ⟨fun a he _ => (ha a he).1,by simp [hu]⟩
  · intro t s r z h
    obtain ⟨hu,ha⟩ := proper_step t h
    exact ⟨fun a he _ => (ha a he).2,by simp [hu]⟩
  · intro t g i h
    change (g,i) ∈ (kernel true).body at h
    simp [kernel] at h; rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> trivial
  · unfold PollLayout; simp [Exchange,KLaunch.prog,KLaunch.env,threadEnv,kernel]
  · rintro l ⟨t,a,ha,rfl | ⟨_,he,_⟩⟩
    · obtain rfl : Loc.alloc t.1 = l := Option.some.inj ha
      refine ⟨⟨_,rfl⟩,?_⟩; rintro ⟨_,_,h⟩; cases h
    · cases he
  · intro t a n g h
    change (g,Instr.alloc a n) ∈ (kernel true).body at h
    simp [kernel] at h
  · intro t p h; cases h

def peer (t : Th) : Th := (t.1, ⟨1 - t.2.val, by change _ < 2; omega⟩)
def shared (t : Th) := (List.range 8).map fun j => Loc.byte "s" (some (t.1,none)) (8*t.2.val+j)
def output (t : Th) := (List.range 8).map fun j => Loc.heap 0 (8*t.2.val+j)
def empty : Rec := ⟨[],[]⟩
def store (t : Th) : Rec := ⟨[[.acc ⟨shared t,.write .weak t.2.val⟩]],[]⟩
def load (t : Th) (v : Val) : Rec := ⟨[[.acc ⟨shared (peer t),.read .weak .ret v⟩]],[]⟩
def save (t : Th) (n : Nat) : Rec := ⟨[[.acc ⟨output t,.write .weak (n % 2^64)⟩]],[]⟩
def doneRec : Rec := ⟨[[.exit]],[]⟩
def pre (t : Th) := [empty,empty,store t]
def s1 (t : Th) := ((env t).start.set 1 (8*t.2.val)).adv
def s2 (t : Th) := ((s1 t).set 2 (8*(peer t).2.val)).adv
def parked (t : Th) := (s2 t).adv
def passed (t : Th) := { parked t with meets := 1 }.adv
def loaded (t : Th) (n : Nat) := ((passed t).set 3 n).adv
def site (_ : Nat) := 3
def offers : Offers := fun q => if q.val < 2 then some ⟨3,0⟩ else none

theorem lanes (t : Th) : t = (⟨0,by decide⟩,⟨0,by decide⟩) ∨ t = (⟨0,by decide⟩,⟨1,by decide⟩) := by
  obtain ⟨⟨c,hc⟩,⟨i,hi⟩⟩ := t
  change c < 1 at hc; change i < 2 at hi
  interval_cases c; interval_cases i <;> simp

theorem exchange_bar_step (t : Th) : Valid (env t) (parked t)
    (barRec (env t) 0 3 offers (.num 0) (.num 0) (.num 0) (.num 0)) (passed t) :=
  bar_valid (c := 3) (exchange_bar_at t) rfl rfl rfl (by decide) (by decide) _ _ _ _

inductive Trace (t : Th) : State → List Rec → Prop where
  | start : Trace t (env t).start []
  | mul : Trace t (s1 t) [empty]
  | xor : Trace t (s2 t) [empty,empty]
  | st : Trace t (parked t) (pre t)
  | bad (i : Offers) (h : (i.all (·.site == 3) && i.all (·.arg == 0)) = false) :
      Trace t { parked t with fault := true } (pre t ++ [badRec (env t) 0 3 i])
  | bar (i u v w z) : Trace t (passed t) (pre t ++ [barRec (env t) 0 3 i u v w z])
  | ld (i u v w z x n) : Trace t (loaded t n) (pre t ++ [barRec (env t) 0 3 i u v w z,load t x])
  | out (i u v w z x n) : Trace t (loaded t n).adv
      (pre t ++ [barRec (env t) 0 3 i u v w z,load t x,save t n])
  | exit (i u v w z x n) : Trace t (loaded t n).adv.adv
      (pre t ++ [barRec (env t) 0 3 i u v w z,load t x,save t n,doneRec])

theorem invariant (t : Th) : Inv (env t) (Trace t) := by
  refine ⟨.start,?_⟩
  intro s rs r z ht hv
  cases ht with
  | start =>
    obtain ⟨rfl,_,rfl⟩ := valid_alu (o := .mulLo 64) (d := 1) (srcs := [.reg 0,.imm 8]) rfl hv
    rcases lanes t with rfl|rfl <;> exact .mul
  | mul =>
    obtain ⟨rfl,_,rfl⟩ := valid_alu (o := .xor 64) (d := 2) (srcs := [.reg 1,.imm 8]) rfl hv
    rcases lanes t with rfl|rfl <;> exact .xor
  | xor =>
    obtain ⟨l,rfl,hl,rfl⟩ := valid_st (sem := .weak) (sp := .sp .shared) (k := 8)
      (a := .disp 1 64 1024) (x := .reg 0) rfl hv
    have : shared t = l := by rcases lanes t with rfl|rfl <;> exact Option.some.inj hl
    subst l; rcases lanes t with rfl|rfl <;> exact .st
  | st =>
    rcases barSync_step (exchange_bar_at t) (m := 0) rfl hv with
      ⟨i,u,v,w,z,_,rfl,rfl⟩ | ⟨i,h,rfl,rfl⟩
    · exact .bar i u v w z
    · exact .bad i h
  | bad => cases hv.fault
  | bar i u v w b =>
    obtain ⟨l,x,n,rfl,hl,_,rfl⟩ := valid_ld (sem := .weak) (sp := .sp .shared) (k := 8)
      (a := .disp 2 64 1024) (d := 3) rfl hv
    have : shared (peer t) = l := by rcases lanes t with rfl|rfl <;> exact Option.some.inj hl
    subst l; exact .ld i u v w b x n
  | ld i u v w b x n =>
    obtain ⟨l,rfl,hl,rfl⟩ := valid_st (sem := .weak) (sp := .sp .global) (k := 8)
      (a := .reg 1) (x := .reg 3) rfl hv
    have hb : (env t).bytes (.sp .global) 8 8 (8*t.2.val) = some (output t) := by
      rcases lanes t with rfl|rfl <;> rfl
    have : output t = l := Option.some.inj (hb.symm.trans hl)
    subst l; exact .out i u v w b x n
  | out i u v w b x n =>
    obtain ⟨rfl,rfl⟩ := valid_exit rfl hv
    exact .exit i u v w b x n
  | exit => cases hv

theorem exchange_prefix_run (t : Th) : Run (env t) (env t).start (pre t) (parked t) := by
  refine ⟨s1 t,?_,s2 t,?_,parked t,?_,rfl⟩
  · refine ⟨8*t.2.val,?_⟩; rcases lanes t with rfl|rfl <;> rfl
  · refine ⟨8*(peer t).2.val,?_⟩; rcases lanes t with rfl|rfl <;> rfl
  · rcases lanes t with rfl|rfl <;> exact ⟨(),rfl⟩

variable {t : Th} {s : State} {rs : List Rec}

theorem shared_data (t : Th) (v : Val) : (Ev.acc ⟨shared (peer t),.read .weak .ret v⟩).Data t.1 := by
  simp [Ev.Data, shared, peer]

theorem Trace.phases (h : Trace t s rs) :
    PhasedUpTo (env t) t.1 site rs ∧ (rs.filter StepOut.isBar).length ≤ 1 ∧
    (Exited (env t) s → Phased (env t) t.1 site 1 rs) := by
  have e : empty.Data t.1 := ⟨rfl,.inl rfl⟩
  have p : Phased (env t) t.1 site 0 (pre t) := by
    refine ((Phased.nil.data e).data e).data ?_
    simp [store,StepOut.Data,Ev.Data,shared]
  have b (i u v w z) := p.bar (ins := i) (u0 := u) (w0 := v) (u := w) (w := z)
  have l (x) : (load t x).Data t.1 := ⟨rfl,.inr ⟨_,rfl,shared_data t x⟩⟩
  have g (n) : (save t n).Data t.1 := by simp [save,StepOut.Data,Ev.Data,output,Loc.ByteAt]
  have d : doneRec.Data t.1 := ⟨rfl,.inr ⟨_,rfl,True.intro⟩⟩
  cases h with
  | start => exact ⟨.inl ⟨0,.nil⟩,by decide,fun h => by cases h⟩
  | mul => exact ⟨.inl ⟨0,.data .nil e⟩,by decide,fun h => by cases h⟩
  | xor => exact ⟨.inl ⟨0,.data (.data .nil e) e⟩,by decide,fun h => by cases h⟩
  | st => exact ⟨.inl ⟨0,p⟩,Nat.zero_le _,fun h => by cases h⟩
  | bad i _ => exact ⟨.inr ⟨0,_,i,p,rfl⟩,Nat.zero_le _,fun h => by cases h⟩
  | bar i u v w z => exact ⟨.inl ⟨1,b i u v w z⟩,le_rfl,fun _ => b i u v w z⟩
  | ld i u v w z x _ =>
    have a := (b i u v w z).data (l x)
    exact ⟨.inl ⟨1,a⟩,le_rfl,fun _ => a⟩
  | out i u v w z x n =>
    have a := ((b i u v w z).data (l x)).data (g n)
    exact ⟨.inl ⟨1,a⟩,le_rfl,fun _ => a⟩
  | exit i u v w z x n =>
    have a := (((b i u v w z).data (l x)).data (g n)).data d
    exact ⟨.inl ⟨1,a⟩,le_rfl,fun _ => a⟩

abbrev Runs := Th → List Rec
def Traces (runs : Runs) := ∀ t, ∃ s, Trace t s (runs t)
variable {runs : Runs}

theorem traces_of (hr : ∀ t, ∃ s, Run (env t) (env t).start (runs t) s) : Traces runs :=
  fun t => (hr t).imp fun _ h => (invariant t).run h

theorem Traces.phased (h : Traces runs) (t : Th) : PhasedUpTo (env t) t.1 site (runs t) :=
  let ⟨_,a⟩ := h t; a.phases.1

theorem exchange_defined : ¬Exchange.Undefined := by
  rintro ⟨runs,⟨hr,hm,_⟩,⟨t,s,g,hx,hs⟩,_⟩
  have h := (invariant t).run g
  generalize eq : runs t = rs at h
  obtain ⟨a,ha,b,hb,c,hc,_⟩ := exchange_prefix_run t
  cases h with
  | start => exact hs _ _ ha
  | mul =>
    refine hs empty (s2 t) ⟨8*(peer t).2.val,?_⟩
    rcases lanes t with rfl|rfl <;> rfl
  | xor =>
    refine hs (store t) (parked t) ⟨(),?_⟩
    rcases lanes t with rfl|rfl <;> rfl
  | st => exact hs _ _ (exchange_bar_step t)
  | bad i hi =>
    have ho : ownAt runs t 3 0 0 = some (.meet ((env t).meet 0) ⟨3,0⟩ i) := by
      unfold ownAt; rw [eq]; rfl
    have he := Lachesis.sites hm (traces_of hr).phased ho
    exact Bool.noConfusion (hi.symm.trans he)
  | bar =>
    refine hs (load t (.num 0)) (loaded t 0) ⟨[(.num 0,0)],?_⟩
    rcases lanes t with rfl|rfl <;> rfl
  | ld _ _ _ _ _ _ n =>
    refine hs (save t n) (loaded t n).adv ⟨(),?_⟩
    rcases lanes t with rfl|rfl <;> rfl
  | out _ _ _ _ _ _ n => exact hs doneRec (loaded t n).adv.adv ⟨(),rfl⟩
  | exit => exact hx rfl

theorem Trace.published (h : Trace t s rs) (hr : 0 < rnd rs rs.length) :
    rs[2]? = some (store t) ∧ rnd rs 2 = 0 := by
  cases h <;> first | exact ⟨rfl,rfl⟩ | exact False.elim ((Nat.lt_irrefl 0) hr)

def Shape (t : Th) (rs : List Rec) (i : Nat) (x : Ev Loc) : Prop :=
  (rnd rs i = 0 ∧ x = .acc ⟨shared t,.write .weak t.2.val⟩) ∨
  (rnd rs i = 1 ∧ ∃ v, x = .acc ⟨shared (peer t),.read .weak .ret v⟩) ∨
  (rnd rs i = 1 ∧ ∃ n, x = .acc ⟨output t,.write .weak n⟩) ∨
  x = .exit ∨ (∃ o a, x = .meet ((env t).meet 0) o a) ∨
  ∃ l a, x = .acc ⟨[l],a⟩ ∧ a.obj = true

theorem Trace.shape (h : Trace t s rs) {i k j x} (hp : (i,k,j,x) ∈ positions rs) : Shape t rs i x := by
  have complete : (∃ a b c d e v n, rs <+: pre t ++ [barRec (env t) 0 3 a b c d e,load t v,save t n,doneRec]) ∨
      ∃ a, rs = pre t ++ [badRec (env t) 0 3 a] := by
    cases h with
    | bad a _ => exact .inr ⟨a,rfl⟩
    | bar a b c d e => exact .inl ⟨a,b,c,d,e,.num 0,0,_,rfl⟩
    | ld a b c d e v n => exact .inl ⟨a,b,c,d,e,v,n,[save t n,doneRec],rfl⟩
    | out a b c d e v n => exact .inl ⟨a,b,c,d,e,v,n,[doneRec],rfl⟩
    | exit a b c d e v n => exact .inl ⟨a,b,c,d,e,v,n,[],rfl⟩
    | _ =>
      left; refine ⟨offers,.num 0,.num 0,.num 0,.num 0,.num 0,0,?_⟩
      simp [pre,List.prefix_iff_eq_take]
  rcases complete with ⟨a,b,c,d,e,v,n,hpre⟩ | ⟨a,rfl⟩
  · obtain ⟨hp',hi⟩ := positions_prefix hpre hp
    obtain ⟨tl,eq⟩ := hpre
    unfold Shape rnd
    rw [← List.take_append_of_le_length (Nat.le_of_lt hi) (l₂ := tl),eq]
    simp only [pre,empty,store,barRec,load,save,doneRec,List.cons_append,List.nil_append] at hp'
    simp [positions,posFrom,List.zipIdx] at hp'
    rcases hp' with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl⟩))))
    all_goals first | exact .inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,rfl⟩))))
                    | exact .inr (.inl ⟨rfl,_,rfl⟩)
                    | exact .inr (.inr (.inl ⟨rfl,_,rfl⟩))
                    | exact .inr (.inr (.inr (.inl rfl)))
  · simp [positions,posFrom,List.zipIdx,pre,empty,store,badRec] at hp
    rcases hp with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl⟩))))

variable {E : Type} {X : Exec (ids Th Nat Nat Loc) E}

theorem event_shape (ht : Traces runs) (hx : Exchange.Executes runs X)
    {a t r k x} (he : X.ev a = .own t r k x) : Shape t (runs t) r.2 x := by
  obtain ⟨name,_,_,hn,_⟩ := hx
  obtain ⟨i,j,rfl,_,ho⟩ := Prog.own_name hn he
  obtain ⟨_,h⟩ := ht t
  exact h.shape (ownAt_mem ho)

/-- A byte and its round uniquely determine the accessing lane. -/
theorem owner {i x l} (h : Shape t rs i x) (hd : x.Data t.1) (hl : l ∈ x.fp) :
    (∃ j < 8, l = .byte "s" (some (t.1,none)) (8*(if rnd rs i = 0 then t else peer t).2.val+j)) ∨
    (∃ j < 8, l = .heap 0 (8*t.2.val+j)) := by
  rcases h with ⟨hr,rfl⟩|⟨hr,_,rfl⟩|⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩|⟨_,a,rfl,ha⟩
  · left; simpa [Ev.fp,shared,hr,eq_comm] using hl
  · left; simpa [Ev.fp,shared,hr,eq_comm,peer] using hl
  · right; simpa [Ev.fp,output,eq_comm] using hl
  · cases hl
  · cases hd
  · obtain ⟨_,⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩⟩ := hd <;> cases ha

theorem exchange_drf (ht : Traces runs) (hx : Exchange.Executes runs X) (ha : X.Admitted) : ¬X.Race := by
  refine Lachesis.no_race ha hx ht.phased ?_
  rintro a b t u i j x y h1 h2 ne dx dy ⟨l,hx',hy'⟩ _
  refine .inr ⟨congrArg Fin.val (Subsingleton.elim (α := Fin 1) t.1 u.1),fun eq => ne ?_⟩
  have p := owner (event_shape ht hx h1) dx (l := l) (by simpa [Exec.In,Exec.fp,h1] using hx')
  have q := owner (event_shape ht hx h2) dy (l := l) (by simpa [Exec.In,Exec.fp,h2] using hy')
  change rnd (runs t) i = rnd (runs u) j at eq
  apply Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Fin.ext ?_)
  have h : t.2.val < 2 := t.2.isLt
  have g : u.2.val < 2 := u.2.isLt
  rcases p with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;> rcases q with ⟨m,hm,e⟩|⟨m,hm,e⟩ <;>
    simp [eq,peer] at e
  · by_cases hz : rnd (runs u) j = 0 <;> simp [hz] at e <;> omega
  · omega

/-- A load past the barrier cannot read an uninitialized shared byte: the
peer has reached the barrier and its overlapping store causes the load. -/
theorem exchange_initialized (ht : Traces runs) (hx : Exchange.Executes runs X)
    (ha : X.Admitted) (a : E) : ¬X.ReadsLeftover a := by
  rintro ⟨hr,hi,ho,w,l,hrf,hw⟩
  obtain ⟨hwr,_,hwl,hal⟩ := ha.wf.rf_wf w l a hrf
  rcases Phased.ev_cases hx ht.phased a with ⟨_,he⟩|⟨t,r,k,x,he⟩
  · exact hi ⟨_,_,he⟩
  obtain ⟨name,_,_,hn,_,hcta,_⟩ := id hx
  obtain ⟨i,_,rfl,_⟩ := Prog.own_name hn he
  rcases event_shape ht hx he with ⟨_,rfl⟩|⟨hrnd,v,rfl⟩|⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩|⟨_,_,rfl,hobj⟩
  all_goals try (simp [Exec.Reads,Exec.acc?,he,Op.reads] at hr; done)
  case inr.inr.inr.inr.inr => simp [Exec.obj,Exec.acc?,he,hobj] at ho
  have hl : l ∈ shared (peer t) := by simpa [Exec.In,Exec.fp,he,Ev.fp] using hal
  have init : X.IsInit w := by
    by_contra hnw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨n,hn⟩ := Phased.byte_num hx ht.phased hwr hnw hwl
    rw [hn] at hw; cases hw
  change rnd (runs t) i = 1 at hrnd
  have made := Finish.made hx ht.phased ha he (shared_data t v) (.inl hr)
    (m := 0) (by omega) (peer t) rfl
  obtain ⟨_,p⟩ := ht (peer t)
  obtain ⟨hs,hzero⟩ := p.published made
  have pos : ownAt runs (peer t) 2 0 0 = some (.acc ⟨shared (peer t),.write .weak (peer t).2.val⟩) := by
    simp [ownAt,hs,store]
  obtain ⟨st,hst⟩ := hx.own_event pos
  have wr : X.Writes st := by simp [Exec.Writes,Exec.acc?,hst,Op.writes]
  refine ha.no_read_init hrf (not_nc_acc he) init wr (by simpa [Exec.In,Exec.fp,hst,Ev.fp] using hl)
    (not_init_own hst) (fun e => by subst st; rw [hst] at he; simp at he) ?_
  exact (rounds hx ht.phased).cause ha hst he (.inr wr) (.inl hr)
    (fun _ h => by simp [Exec.In,Exec.fp,hst,Ev.fp,shared] at h)
    (fun _ h => by simp [Exec.In,Exec.fp,he,Ev.fp,shared] at h)
    (by rw [hcta]; rfl) (by simp [Lachesis.round,hst,he,hzero,hrnd])

theorem exchange_safe : Exchange.Safe := by
  refine ⟨exchange_defined,⟨7,?_⟩,Lachesis.not_hangs (M := 1) (site := site) exchange_no_cancel
    (fun t _ _ h => ((invariant t).run h).phases)⟩
  rintro runs ⟨hr,_⟩ E X hx ha
  have ht := traces_of hr
  obtain ⟨hl,hu,hi,hk⟩ := Lachesis.quiet ha hx ht.phased
  have nf : ¬X.Faulty := by
    refine not_faulty (exchange_drf ht hx ha) (exchange_initialized ht hx ha) hu hi ?_
      (hx.noRetryCancel exchange_no_cancel hr) hl hk
    rintro ⟨a,_,⟨t,r,k,fp,v,h⟩,_⟩
    have hs := event_shape ht hx h
    simp [Shape] at hs
    simp [Op.obj] at hs
  refine ⟨fun t => ?_,fun h => nf (.inl h),fun _ => nf⟩
  obtain ⟨s,h⟩ := ht t
  generalize runs t = rs at h ⊢
  cases h <;> simp [pre]

theorem exchange_realizable : Realizable Exchange :=
  Lachesis.Exist.realizable_of_safe exchange_fit exchange_safe

theorem exchange_serial : SerialRealizable Exchange :=
  Lachesis.Exist.serial_of_safe exchange_fit exchange_safe

/-! A barrier-free prefix. Lane zero publishes 0; lane one reads that store.
The serial witness orders the events but neither weak access causes the other. -/
def left : Th := (⟨0,by decide⟩,⟨0,by decide⟩)
def right : Th := (⟨0,by decide⟩,⟨1,by decide⟩)
def dropped (t : Th) := pre t ++ if t.2.val = 1 then [load t (.num 0)] else []
abbrev dropEnv (t : Th) := DropBar.env t
noncomputable abbrev DX := Real.X DropBar dropped (Finish.rank dropped)
def writer : Real.Node dropped := ⟨.own left 2 0 0,rfl⟩
def reader : Real.Node dropped := ⟨.own right 3 0 0,rfl⟩

theorem drop_runs (t : Th) : ∃ s, Run (dropEnv t) (dropEnv t).start (dropped t) s := by
  rcases lanes t with rfl|rfl
  · exact ⟨parked left,s1 left,⟨0,rfl⟩,s2 left,⟨8,rfl⟩,parked left,⟨(),rfl⟩,rfl⟩
  · exact ⟨((parked right).set 3 0).adv,s1 right,⟨8,rfl⟩,s2 right,⟨0,rfl⟩,parked right,⟨(),rfl⟩,
      _,⟨[(.num 0,0)],rfl⟩,rfl⟩

theorem drop_phased (t : Th) : Phased (dropEnv t) t.1 site 0 (dropped t) := by
  apply Phased.of_data
  simp [dropped,pre,empty,store,load,StepOut.Data,Ev.Data,shared,peer]

theorem drop_canon : Finish.Canon launch (kernel false) (fun _ _ => site) dropped := by
  intro t m c i u v w z h
  rcases lanes t with rfl|rfl <;> simp [dropped,pre,empty,store,load,barRec] at h

theorem drop_events (e : Real.Node dropped) : DX.IsInit e ∨ e = writer ∨ e = reader ∨
    e = (⟨.own right 2 0 0,rfl⟩ : Real.Node dropped) := by
  obtain ⟨n,h⟩ := e
  cases n with
  | init => exact .inl ⟨_,_,rfl⟩
  | unit => exact absurd h (Real.not_unit (Finish.units (M := fun _ => 0) drop_phased drop_canon))
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    have hp := ownAt_mem hx
    rcases lanes t with rfl|rfl <;>
      simp [positions,posFrom,List.zipIdx,dropped,pre,empty,store,load] at hp
    · obtain ⟨rfl,rfl,rfl,_⟩ := hp; exact .inr (.inl rfl)
    · rcases hp with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inr (.inl rfl))

theorem drop_admitted : DropBar.Met dropped ∧ DropBar.Executes dropped DX ∧ DX.Admitted := by
  refine Finish.realizable (M := fun _ => 0) (site := fun _ _ => site) drop_phased drop_canon ?_
  intro r hr hi _
  rcases drop_events r with h|rfl|rfl|rfl
  · exact absurd h hi
  · cases hr
  · change DX.Returns _ _ (.num 0)
    refine Finish.returns_last (w₀ := writer) (r := reader) (n := 0) ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_
    · rfl
    · exact not_init_own (show DX.ev writer = .own left (left,2) 0 (.acc ⟨shared left,.write .weak 0⟩) from rfl)
    · change (shared left).Nodup; decide
    · intro h; cases h
    · exact Nat.two_pow_pos _
    · apply (Finish.rank_lt dropped _ _ (x := .acc ⟨shared left,.write .weak 0⟩)
        (x' := .acc ⟨shared left,.read .weak .ret (.num 0)⟩) rfl rfl).mpr
      exact .inr ⟨rfl,.inr ⟨rfl,.inl (by decide)⟩⟩
    · intro w l hw hn hl hl' ne
      rcases drop_events w with h|rfl|rfl|rfl
      · exact absurd h hn
      · exact absurd rfl ne
      · cases hw
      · change l ∈ shared right at hl
        change l ∈ shared left at hl'
        simp [shared,right,left] at hl hl'; grind
  · cases hr

theorem drop_race : DX.Race := by
  have wr : DX.Writes writer := rfl
  refine Finish.race (M := fun _ => 0) (site := fun _ _ => site) drop_phased drop_canon ?_
    (show DX.ev writer = .own left (left,2) 0 (.acc ⟨shared left,.write .weak 0⟩) from rfl)
    (show DX.ev reader = .own right (right,3) 0 (.acc ⟨shared left,.read .weak .ret (.num 0)⟩) from rfl)
    ?_ (shared_data right (.num 0)) (by decide) (.inr rfl) (l := .byte "s" (some (0,none)) 0)
    ?_ ?_ (.inr wr) (.inl rfl) (.inl wr)
  · intro e _
    rcases drop_events e with ⟨_,_,h⟩|rfl|rfl|rfl
    · simp [Exec.strong,Exec.scope?,h,Exec.acc?]
    all_goals rfl
  · simp [Ev.Data,shared]
  all_goals exact List.Mem.head _

theorem drop_unsafe : ¬DropBar.Safe := by
  rintro ⟨_,⟨_,hs⟩,_⟩
  obtain ⟨hm,hx,ha⟩ := drop_admitted
  have hn : ∀ t, (dropEnv t).NoCancel := by
    intro t g a b c
    change (g,Instr.tryCancel a b c) ∉ (kernel false).body
    simp [kernel]
  exact (hs dropped (Prog.runs_of hn drop_runs hm) _ DX hx ha).2.1 (.inl drop_race)

/-! The concrete instruction correspondence. Register zero is reserved for
the launch's tid; r0, r1, r2 therefore occupy slots 1, 2, 3. -/
def translate : PTXStmt → Option (Guard Reg × Instr Reg)
  | .instr none (.mul .lo .u64 "r0" (.sreg .tidX) (.immU64 8)) =>
    some (none,.alu (.mulLo 64) 1 [.reg 0,.imm 8])
  | .instr none (.bitXor .b64 "r1" (.reg "r0") (.immU64 8)) =>
    some (none,.alu (.xor 64) 2 [.reg 1,.imm 8])
  | .instr none (.stShared .u64 (.regOffset "r0" 0) (.sreg .tidX)) =>
    some (none,.st .weak (.sp .shared) 8 (.disp 1 64 1024) [.reg 0])
  | .instr none (.barSync 0) => some (none,.bar (.imm 0) (.imm 0) true)
  | .instr none (.ldShared .u64 "r2" (.regOffset "r1" 0)) =>
    some (none,.ld .weak (.sp .shared) 8 [3] (.disp 2 64 1024))
  | .instr none (.stGlobal .u64 (.regOffset "r0" 0) (.reg "r2")) =>
    some (none,.st .weak (.sp .global) 8 (.reg 1) [.reg 3])
  | .instr none (.ldGlobal .u64 "r1" (.regOffset "r0" 0)) =>
    some (none,.ld .weak (.sp .global) 8 [2] (.reg 1))
  | .instr none (.add .none .u64 "r1" (.reg "r1") (.reg "r1")) =>
    some (none,.alu (.add 64) 2 [.reg 2,.reg 2])
  | .instr none (.stGlobal .u64 (.regOffset "r0" 0) (.reg "r1")) =>
    some (none,.st .weak (.sp .global) 8 (.reg 1) [.reg 2])
  | .instr none .ret => some (none,.exit)
  | _ => none

theorem exchange_body_order (t : Th) : barExchangeKernel.body.mapM translate = some (env t).code := rfl
theorem drop_body_order (t : Th) : dropBarExchangeKernel.body.mapM translate = some (dropEnv t).code := rfl
theorem drop_code_differs (t : Th) : (dropEnv t).code = (env t).code.eraseIdx 3 := rfl

def doubleCode : List (Guard Reg × Instr Reg) :=
  [(none,.alu (.mulLo 64) 1 [.reg 0,.imm 8]), (none,.ld .weak (.sp .global) 8 [2] (.reg 1)),
   (none,.alu (.add 64) 2 [.reg 2,.reg 2]), (none,.st .weak (.sp .global) 8 (.reg 1) [.reg 2]),
   (none,.exit)]

theorem double_body_order : mapDoubleKernel.body.mapM translate = some doubleCode := rfl

theorem barExchangeKernel_eval :
    evalCTA barExchangeKernel 2 20 (.zeros 16) = .ok (.ofU64Words [1, 0]) :=
  LeanNative.CUDA.barExchangeKernel_eval

theorem dropBarExchangeKernel_race :
    evalCTA dropBarExchangeKernel 2 20 (.zeros 16) = .dataRace .shared 8 :=
  LeanNative.CUDA.dropBarExchangeKernel_race

theorem mapDoubleKernel_eval :
    evalCTA mapDoubleKernel 2 20 (.ofU64Words [3, 5]) = .ok (.ofU64Words [6, 10]) :=
  LeanNative.CUDA.mapDoubleKernel_eval

theorem drf_cta_serial_equivalence (k : PTXKernel) (n fuel : Nat) (m out : ByteMemory)
    (h : evalCTA k n fuel m = .ok out) :
    ∃ z, runCTA fuel k.body (initCTAState k {} { x := n } ⟨0,0,0⟩ m {}) = .ok z ∧
      z.globalMem = out :=
  LeanNative.CUDA.drf_cta_serial_equivalence k n fuel m out h

theorem exchange_bridge :
    (∀ t, barExchangeKernel.body.mapM translate = some (Exchange.env t).code) ∧
    Exchange.Safe ∧ Realizable Exchange ∧ SerialRealizable Exchange ∧
    (∃ z, runCTA 20 barExchangeKernel.body
      (initCTAState barExchangeKernel {} { x := 2 } ⟨0,0,0⟩ (.zeros 16) {}) = .ok z ∧
      z.globalMem = .ofU64Words [1,0]) ∧
    (∀ t, dropBarExchangeKernel.body.mapM translate = some (DropBar.env t).code) ∧
    ¬DropBar.Safe ∧ evalCTA dropBarExchangeKernel 2 20 (.zeros 16) = .dataRace .shared 8 :=
  ⟨exchange_body_order,exchange_safe,exchange_realizable,exchange_serial,
   drf_cta_serial_equivalence _ _ _ _ _ barExchangeKernel_eval,drop_body_order,
   drop_unsafe,dropBarExchangeKernel_race⟩

end LachesisBridge
