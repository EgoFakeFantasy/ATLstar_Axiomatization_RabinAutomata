import ATLRabin.Semantics.WitnessSound

/-! # Finite conservative expansion and genuine GE

`conservative_extension` starts from an old model of G and constructs
an incoming-edge expansion satisfying E. It does not assert G → E in
the original model. `GE` reflects validity only for conclusions in the
old signature, ensuring that even deep auxiliary-atom occurrences are
excluded. No strategy or determinacy hypothesis remains. -/

namespace ATLRabin
open Game Separation
namespace CGS
universe u v
variable {k : Nat} {X : Type u} (g : CGS.{u,v} k X)

theorem projects_step {y z : g.EdgeWorld} (step : g.edgeGame.Step y z) :
    g.Step y.project z.project ∧ ∃ h : g.Step y.project z.project,z=.edge y.project z.project h := by
  obtain ⟨a,atZ⟩ := step
  have base : g.delta y.project a=z.project := (g.edgeCover.right y _).symm.trans (congrArg EdgeWorld.project atZ)
  let h : g.Step y.project z.project := ⟨a,base⟩
  have fresh : z=g.edgeCover.next y z.project := atZ.symm.trans (congrArg (g.edgeCover.next y) base)
  exact ⟨h,h,fresh.trans (EdgeWorld.choose_edge h)⟩

theorem projects_reach {y z : g.EdgeWorld} (r : g.edgeGame.Reach y z) : g.Reach y.project z.project := by
  induction r with | refl => exact .refl _ | cons s _ ih => exact .cons (g.projects_step s).1 ih
end CGS

namespace Witness
universe u v
variable {k : Nat} {A L : Type} [DecidableEq L] {X : Type u}
variable (f : Dir L) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : L→State k A)

def labels {V : A→X→Prop} (plan : MenuPlan f g c ps V) : Marks f → g.EdgeWorld → Prop
  | _,.root _ => False
  | .inl m,.edge x z _ => plan.positive x m z
  | .inr m,.edge x z _ => plan.negative x m z

theorem labels_iff {V : A→X→Prop} (plan : MenuPlan f g c ps V) {y z : g.EdgeWorld} (s : g.edgeGame.Step y z) :
    (∀ m,labels f g c ps plan (.inl m) z ↔ plan.positive y.project m z.project) ∧
    (∀ m,labels f g c ps plan (.inr m) z ↔ plan.negative y.project m z.project) := by
  obtain ⟨_,h,eq⟩ := g.projects_step s
  constructor
  · intro m; exact Iff.of_eq (congrArg (labels f g c ps plan (.inl m)) eq)
  · intro m; exact Iff.of_eq (congrArg (labels f g c ps plan (.inr m)) eq)

theorem lifted_word {V : A→X→Prop} (lab : Marks f → g.EdgeWorld → Prop) (d : Dir L) (ys : Stream g.EdgeWorld) :
    Reaction.memory (delta d g.edgeGame (ν f ps) (g.merged V lab)) (enter d g.edgeGame (ν f ps) (g.merged V lab)) ys =
      Reaction.memory (delta d g ps V) (enter d g ps V) (fun n=>(ys n).project) := by
  rw [running,running]; apply congrArg (Monitor.run (Monitor.closure d.pairs))
  funext n i; dsimp [letter]
  exact congrArg (fun p : Prop=>@decide p (Classical.propDecidable p)) (propext (g.edge_state V lab (ps i) (ys n)))

omit [DecidableEq L] in
theorem lifted_payoff {V : A→X→Prop} (lab : Marks f → g.EdgeWorld → Prop) (ys : Stream g.EdgeWorld) :
    g.edgeGame.PathSat (g.merged V lab) (pathOf (ν f ps) f) ys 0 ↔
      g.PathSat V (pathOf ps f) (fun n=>(ys n).project) 0 := by
  change g.edgeGame.PathSat _ (pathOf (fun i=>(ps i).rename Sum.inl) f) ys 0 ↔ _
  rw [pathOf_rename]; exact g.edge_path V lab _ ys 0

theorem realize_E (V : A→X→Prop) (root : X) (start : g.StateSat V (G f c eta ps) root)
    (plan : MenuPlan f g c ps V) :
    g.edgeGame.StateSat (g.merged V (labels f g c ps plan)) (E f c eta ps) (.root root) := by
  let lab := labels f g c ps plan
  let e := g.edgeGame
  let B := g.merged V lab
  have marked {y z : g.EdgeWorld} (s : e.Step y z) := labels_iff f g c ps plan s
  have Gtrue {y} (r : e.Reach (.root root) y) := (g.state_iff ..).mp ((g.sat_AG ..).mp start _ (g.projects_reach r))
  apply (E_iff ..).mpr
  constructor
  · intro y _ m; obtain ⟨a,force⟩ := plan.force y.project m
    refine ⟨a,fun z out=>?_⟩
    have base := ((g.edgeCover.realizes g c.members a).mp out).1
    obtain ⟨b,_,reaches⟩ := out
    exact ((marked ⟨b,reaches⟩).1 m).mpr (force z.project base)
  · intro y _ m a; obtain ⟨z,out,mark⟩ := plan.reply y.project m a
    obtain ⟨b,agree,bz⟩ := out
    let wz : g.EdgeWorld := .edge y.project z ⟨b,bz⟩
    refine ⟨wz,?_,mark⟩
    apply (g.edgeCover.realizes g c.members a).mpr
    exact ⟨⟨b,agree,bz⟩,(CGS.EdgeWorld.choose_edge ⟨b,bz⟩).symm⟩
  · intro y r etaTrue ys st legal path
    have game := (Gtrue r).mp ((g.edge_state V lab eta y).mp etaTrue)
    apply (lifted_payoff f g ps lab ys).mpr
    apply plan.yes _ game _ (congrArg CGS.EdgeWorld.project st)
    intro n
    have h := (marked (legal n)).1 _ |>.mp (path n)
    rw [lifted_word f g ps lab f ys] at h; exact h
  · intro y r notEta ys st legal path
    have neg : ¬g.StateSat V (.can c (pathOf ps f)) y.project :=
      fun can=>notEta ((g.edge_state V lab eta y).mpr ((Gtrue r).mpr can))
    intro yes
    apply plan.no _ neg _ (congrArg CGS.EdgeWorld.project st) _ ((lifted_payoff f g ps lab ys).mp yes)
    intro n
    have h := (marked (legal n)).2 _ |>.mp (path n)
    rw [lifted_word f g ps lab f.neg ys] at h; exact h

/-- The E-extension coexists with preservation of every old subformula,
not merely the particular input template or its outer strategic clause. -/
theorem conservative_extension (V : A→X→Prop) (x : X) (h : g.StateSat V (G f c eta ps) x) :
    ∃ lab : Marks f → g.EdgeWorld → Prop,
      g.edgeGame.StateSat (g.merged V lab) (E f c eta ps) (.root x) ∧
      (∀ s : State k A,∀ y,g.edgeGame.StateSat (g.merged V lab) (embed f s) y ↔ g.StateSat V s y.project) ∧
      (∀ p : Path k A,∀ ys n,g.edgeGame.PathSat (g.merged V lab) (p.rename Sum.inl) ys n ↔
        g.PathSat V p (fun j=>(ys j).project) n) ∧
      (CGS.FiniteWorlds (X:=X) → CGS.FiniteWorlds (X:=g.EdgeWorld)) ∧
      (g.FiniteActions → g.edgeGame.FiniteActions) := by
  obtain ⟨plan⟩ := menu_exists f g c ps V
  let lab := labels f g c ps plan
  exact ⟨lab,realize_E f g c eta ps V x h plan,g.edge_state V lab,g.edge_path V lab,
    g.edge_finite,g.edge_finite_actions⟩

/-- Validity quantifies over arbitrary nonempty pointed games of arbitrary
world/action cardinalities in independently chosen universes u and v. -/
def Valid.{w,a} {k A} (s : State k A) := ∀ (X : Type w) (g : CGS.{w,a} k X) (V : A→X→Prop) (x : X),g.StateSat V s x

theorem GE (χ : State k A)
    (premise : Valid.{u,v} ((E f c eta ps).imp (embed f χ))) : Valid.{u,v} ((G f c eta ps).imp χ) := by
  intro X g V x; apply (g.state_imp ..).mpr; intro h
  obtain ⟨lab,e,preserve,_⟩ := conservative_extension f g c eta ps V x h
  exact (preserve χ (.root x)).mp ((g.edgeGame.state_imp ..).mp (premise _ g.edgeGame (g.merged V lab) (.root x)) e)

end Witness
end ATLRabin
