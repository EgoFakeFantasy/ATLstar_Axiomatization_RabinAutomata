import ATLRabin.CTL.CTLFiniteModel

/-! # A finite-memory refuter when the branching specification has no model

The input player first chooses the next incoming direction; the responder
may then select any node label. This order lets a responding strategy
produce a labelled tree for *all* directions rather than a single trace.
-/

namespace ATLRabin.Branching
open Game Separation Separation.Dir
def directGame (D L : Type) [Nonempty D] [Nonempty L] : Reaction (D×L) D where
  available _ _:=True
  post _ d z:=z.1=d
  hasAction _:=⟨Classical.choice inferInstance,trivial⟩
  hasReply _ d _:=⟨(d,Classical.choice inferInstance),rfl⟩
variable {D L AP : Type} [Nonempty D] [Nonempty L] [DecidableEq AP]
theorem direct_or_tree (ds : OneStep.Covered D) (ls : OneStep.Covered L) (root : D×L)
    (decode : D×L→AP→Bool) (f : Dir AP) :
    (directGame D L).Can (fun w=>¬linearWord decode f w) root ∨
    ∃ (Y : Type) (T : Tree D L Y) (y : Y),OneStep.Covered Y ∧ T.label y=root.2 ∧
      ∀dir : Stream D,dir 0=root.1 → linearWord decode f (T.word y dir) := by
  classical
  let G := directGame D L
  by_cases h : G.Can (fun w=>¬linearWord decode f w) root
  · exact Or.inl h
  · right
    let dom := Monitor.closure f.pairs
    let S := Monitor.Mode dom
    let st (s : S) (z : D×L) := Monitor.update dom s (decode z)
    let ini (z : D×L) := Monitor.init dom (decode z)
    let R := Monitor.machine f.pairs
    have cert (w : Stream (D×L)) : R.Accepts id (Reaction.memory st ini w) ↔ linearWord decode f w := by
      have e (n) : Reaction.memory st ini w n=Monitor.run dom (fun n=>decode (w n)) n := by
        induction n with | zero=>rfl | succ n ih=>exact congrArg (fun m=>st m (w (n+1))) ih
      rw [funext e]; exact Monitor.recognizes f _
    obtain ⟨reply,legal,win⟩ := G.negative_menus st ini R (Monitor.vectors _) Monitor.vectors_full
    have no : ¬G.Can (fun w=>¬R.Accepts id (Reaction.memory st ini w)) root := by
      rintro ⟨p,g,hp⟩; exact h ⟨p,g,fun w x e done=>hp w x e ((cert w).mpr done)⟩
    let Y := (D×L)×S
    let next (y : Y) (d : D) : Y :=
      let z := reply y.1 y.2 d
      (z,st y.2 z)
    let T : Tree D L Y := ⟨next,fun p=>p.1.2⟩
    let y : Y := (root,ini root)
    refine ⟨Y,T,y,OneStep.Covered.prod (OneStep.Covered.prod ds ls) ⟨_,Monitor.vectors_full⟩,rfl,?_⟩
    intro dir initial
    let run := T.walk y dir
    let w := T.word y dir
    have obs (i) : (run i).1=w i := by
      cases i with
      | zero=>exact Prod.ext initial.symm rfl
      | succ i=>exact Prod.ext (legal (run i).1 (run i).2 (dir (i+1)) trivial) rfl
    have mem (i) : (run i).2=Reaction.memory st ini w i := by
      induction i with
      | zero=>exact congrArg ini (obs 0)
      | succ i ih=>
        change st (run i).2 (run (i+1)).1=st (Reaction.memory st ini w i) (w (i+1)); rw [ih,obs]
    apply (cert w).mp (win root no w (obs 0).symm ?_)
    intro i; refine ⟨dir (i+1),trivial,?_⟩
    rw [←obs i,←mem i]; exact obs (i+1)

structure Spoiler (D L : Type) where
  mem : Nat
  init : D×L → (Fin mem→Bool)
  next : (Fin mem→Bool) → D×L → (Fin mem→Bool)
  offer : D×L → (Fin mem→Bool) → D
namespace Spoiler
def follows (g : Spoiler D L) (w : Stream (D×L)) :=
  ∀i,(w (i+1)).1=g.offer (w i) (Reaction.memory g.next g.init w i)
end Spoiler

theorem spoiler (f : Dir AP) (decode : D×L→AP→Bool) (starts : D×L→Prop)
    (win : ∀r,starts r → (directGame D L).Can (fun w=>¬linearWord decode f w) r) :
    ∃g : Spoiler D L,∀w : Stream (D×L),starts (w 0) → g.follows w → ¬linearWord decode f w := by
  let a := f.neg
  let dom := Monitor.closure a.pairs
  let st (s : Monitor.Mode dom) (z : D×L) := Monitor.update dom s (decode z)
  let ini (z:D×L) := Monitor.init dom (decode z)
  let R := Monitor.machine a.pairs
  let G := directGame D L
  have cert (w : Stream (D×L)) : R.Accepts id (Reaction.memory st ini w) ↔ ¬linearWord decode f w := by
    have e (n) : Reaction.memory st ini w n=Monitor.run dom (fun n=>decode (w n)) n := by
      induction n with | zero=>rfl | succ n ih=>exact congrArg (fun m=>st m (w (n+1))) ih
    rw [funext e]; exact Monitor.recognizes a _
  obtain ⟨act,_,safe⟩ := G.positive_menus st ini R (Monitor.vectors _) Monitor.vectors_full
  refine ⟨⟨dom.length,ini,st,act⟩,?_⟩; intro w start ok
  obtain ⟨p,leg,h⟩ := win (w 0) start
  exact (cert w).mp (safe (w 0) ⟨p,leg,fun xs x out=>(cert xs).mpr (h xs x out)⟩ w rfl ok)
end ATLRabin.Branching

namespace ATLRabin.CT
open Game Branching Separation
open Spec
theorem no_model_spoiler (p : F) (noneAvailable : ¬FinSat p) :
    ∃ g : Spoiler (D p.closure) (Lab p.closure),∀w,
      (w 0).1=none → g.follows w → ¬linearWord (decode p.closure) (system p.closure p) w := by
  let L := p.closure
  apply spoiler (system L p) (decode L) (fun z=>z.1=none)
  intro root hr
  have dirs : OneStep.Covered (D L) := by
    refine ⟨none :: (List.finRange L.length).map some,?_⟩
    intro d; cases d with | none=>exact .head _ | some j=>exact .tail _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  rcases direct_or_tree dirs ⟨_,Monitor.vectors_full⟩ root (decode L) (system L p) with hx|⟨Y,T,y,fin,_,s⟩
  · exact hx
  · exact (noneAvailable ⟨Y,Reconstruction.model T,fin,Reconstruction.root_sat T y (fun ds ini=>s ds (ini.trans hr.symm))
      p.self_mem p.closure_closed⟩).elim
end ATLRabin.CT
