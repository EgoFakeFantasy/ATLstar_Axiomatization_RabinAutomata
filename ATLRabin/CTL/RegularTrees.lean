import ATLRabin.Games.UniformMenus

import ATLRabin.Automata.FiniteMonitors

import ATLRabin.Coalitions.RealSuccessors

/-! # Regularization of universally checked labelled strategy trees

A node outputs one label for each of its possible children, then the
environment chooses a direction. The incoming direction remains observable,
including on distinct edges with the same world label. Any (even infinite
memory) realization of a linear word condition has a finite one.
-/

namespace ATLRabin.Branching
open Game Separation Separation.Dir

structure Tree (D L : Type) (X : Type u) where
  next : X → D → X
  label : X → L

namespace Tree
variable {D L : Type} {X : Type u} (T : Tree D L X)
def walk (x : X) (dirs : Stream D) : Stream X
  | 0 => x | n+1 => T.next (walk x dirs n) (dirs (n+1))
def word (x : X) (dirs : Stream D) : Stream (D×L) :=
  fun n=>(dirs n,T.label (T.walk x dirs n))
end Tree

def branchingGame (D L : Type) [Nonempty D] [Nonempty L] : Reaction (D × L) (D → L) where
  available _ _ := True
  post _ f z := z.2=f z.1
  hasAction _ := ⟨fun _=>Classical.choice inferInstance,trivial⟩
  hasReply _ f _ := let d := Classical.choice (inferInstance : Nonempty D); ⟨(d,f d),rfl⟩

variable {D L AP : Type} [Nonempty D] [Nonempty L] [DecidableEq AP]
variable {X : Type u}
def recover (T : Tree D L X) (x : X) : List (D×L) → D×L → X
  | [],_ => x
  | y::h,z => T.next (recover T x h y) z.1

omit [Nonempty D] [Nonempty L] in
theorem recover_trace (T : Tree D L X) (x : X) (w : Stream (D×L)) (n) :
    recover T x (past [] w n) (w n)=T.walk x (fun i=>(w i).1) n := by
  induction n with | zero => rfl | succ n ih => exact congrArg (fun z=>T.next z (w (n+1)).1) ih

def linearWord (decode : D×L → AP→Bool) (f : Dir AP) (w : Stream (D×L)) :=
  Fut (Monitor.atomVal (fun n=>decode (w n))) f 0

omit [DecidableEq AP] in
theorem satisfies_wins (T : Tree D L X) (x : X) (base : D) (decode : D×L → AP→Bool) (f : Dir AP)
    (ok : ∀ dirs : Stream D,dirs 0=base → linearWord decode f (T.word x dirs)) :
    (branchingGame D L).Can (linearWord decode f) (base,T.label x) := by
  let p : Reaction.WorldPolicy (D×L) (D→L) := fun h y d=>T.label (T.next (recover T x h y) d)
  refine ⟨p,fun _ _=>trivial,?_⟩
  intro w initial stream
  let dirs : Stream D := fun n=>(w n).1
  have label (n) : (w n).2=T.label (T.walk x dirs n) := by
    cases n with
    | zero => exact congrArg Prod.snd initial
    | succ j =>
      have h := stream j
      change (w (j+1)).2=T.label (T.next (recover T x (past [] w j) (w j)) (dirs (j+1))) at h
      rw [recover_trace] at h; exact h
  have eq : w=T.word x dirs := funext (fun n=>Prod.ext rfl (label n))
  exact eq.symm ▸ ok dirs (congrArg Prod.fst initial)

/-- The finite graph is explicitly the product of a direction, a node
    label, and a pure-past Rabin monitoring mode. The children are total
    for *every* input direction. -/
theorem regularize (coverD : OneStep.Covered D) (coverL : OneStep.Covered L)
    (T : Tree D L X) (x : X) (base : D) (decode : D×L → AP→Bool) (f : Dir AP)
    (ok : ∀ dirs : Stream D,dirs 0=base → linearWord decode f (T.word x dirs)) :
    ∃ (Y : Type) (U : Tree D L Y) (y : Y),OneStep.Covered Y ∧ U.label y=T.label x ∧
      ∀ dirs : Stream D,dirs 0=base → linearWord decode f (U.word y dirs) := by
  let domain := Monitor.closure f.pairs
  let M := Monitor.Mode domain
  let step (m : M) (z : D×L) := Monitor.update domain m (decode z)
  let start (z : D×L) := Monitor.init domain (decode z)
  let R := Monitor.machine f.pairs
  let G := branchingGame D L
  have cert (w : Stream (D×L)) : R.Accepts id (Reaction.memory step start w) ↔ linearWord decode f w := by
    have e (n) : Reaction.memory step start w n=Monitor.run domain (fun n=>decode (w n)) n := by
      induction n with | zero => rfl | succ n ih => exact congrArg (fun m=>step m (w (n+1))) ih
    rw [funext e]; exact Monitor.recognizes f _
  obtain ⟨plan,_,safe⟩ := G.positive_menus step start R (Monitor.vectors _) Monitor.vectors_full
  let a := (base,T.label x)
  have win : G.Can (fun w=>R.Accepts id (Reaction.memory step start w)) a := by
    obtain ⟨q,l,h⟩ := satisfies_wins T x base decode f ok
    exact ⟨q,l,fun w ini reach=>(cert w).mpr (h w ini reach)⟩
  let Y := (D×L)×M
  let nxt (y : Y) (d : D) : Y :=
    let z := (d,plan y.1 y.2 d)
    (z,step y.2 z)
  let y : Y := (a,start a)
  let U : Tree D L Y := ⟨nxt,fun s=>s.1.2⟩
  refine ⟨Y,U,y,OneStep.Covered.prod (OneStep.Covered.prod coverD coverL) ⟨_,Monitor.vectors_full⟩,rfl,?_⟩
  intro dirs ini
  let run := U.walk y dirs
  let w := U.word y dirs
  have obs (n) : (run n).1=w n := by
    cases n with
    | zero => exact Prod.ext ini.symm rfl
    | succ n => rfl
  have mem (n) : (run n).2=Reaction.memory step start w n := by
    induction n with
    | zero => exact congrArg start (obs 0)
    | succ n ih =>
      change step (run n).2 (run (n+1)).1=step (Reaction.memory step start w n) (w (n+1))
      rw [ih,obs]
  apply (cert w).mp
  apply safe a win w (obs 0).symm
  intro n
  change (w (n+1)).2=plan (w n) (Reaction.memory step start w n) (w (n+1)).1
  rw [←obs n,←mem n]; rfl

end ATLRabin.Branching
