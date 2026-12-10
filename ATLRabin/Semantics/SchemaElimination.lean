import ATLRabin.Semantics.SchemaSound

/-! # The verified conservative expansion and GE for the paper's actual rule -/
namespace ATLRabin.Paper.Schema
open Game Separation
open ATLRabin.Witness (pathOf pathOf_rename letter Valid)
universe u v
variable {k n : Nat} {A : Type} {X : Type u}
variable (R : Instance n) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : Fin n→State k A)
def labels {V : A→X→Prop} (plan : MenuPlan R g c ps V) : Marks R → g.EdgeWorld → Prop
  | _,.root _ => False
  | .inl m,.edge x z _ => plan.positive x m z
  | .inr m,.edge x z _ => plan.negative x m z

theorem labels_iff {V : A→X→Prop} (plan : MenuPlan R g c ps V) {y z : g.EdgeWorld} (s : g.edgeGame.Step y z) :
    (∀ m,labels R g c ps plan (.inl m) z ↔ plan.positive y.project m z.project) ∧
    (∀ m,labels R g c ps plan (.inr m) z ↔ plan.negative y.project m z.project) := by
  obtain ⟨_,h,eq⟩ := g.projects_step s
  constructor
  · intro m; exact Iff.of_eq (congrArg (labels R g c ps plan (.inl m)) eq)
  · intro m; exact Iff.of_eq (congrArg (labels R g c ps plan (.inr m)) eq)

theorem lifted_word {V : A→X→Prop} (lab : Marks R → g.EdgeWorld → Prop) {t : Dir (Fin n)} (d : Diagram t) (ys : Stream g.EdgeWorld) :
    Reaction.memory (delta d g.edgeGame (ν R ps) (g.merged V lab)) (enter d g.edgeGame (ν R ps) (g.merged V lab)) ys =
      Reaction.memory (delta d g ps V) (enter d g ps V) (fun n=>(ys n).project) := by
  rw [running,running]; apply congrArg (Monitor.run (domain d.clauses))
  funext n i; dsimp [letter]
  exact congrArg (fun p : Prop=>@decide p (Classical.propDecidable p)) (propext (g.edge_state V lab (ps i) (ys n)))

theorem lifted_payoff {V : A→X→Prop} (lab : Marks R → g.EdgeWorld → Prop) (ys : Stream g.EdgeWorld) :
    g.edgeGame.PathSat (g.merged V lab) (pathOf (ν R ps) R.formula) ys 0 ↔
      g.PathSat V (pathOf ps R.formula) (fun n=>(ys n).project) 0 := by
  change g.edgeGame.PathSat _ (pathOf (fun i=>(ps i).rename Sum.inl) R.formula) ys 0 ↔ _
  rw [pathOf_rename]; exact g.edge_path V lab _ ys 0

theorem realize_E (V : A→X→Prop) (root : X) (start : g.StateSat V (G R c eta ps) root)
    (plan : MenuPlan R g c ps V) :
    g.edgeGame.StateSat (g.merged V (labels R g c ps plan)) (E R c eta ps) (.root root) := by
  let lab := labels R g c ps plan
  let e := g.edgeGame
  let B := g.merged V lab
  have marked {y z : g.EdgeWorld} (s : e.Step y z) := labels_iff R g c ps plan s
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
    apply (lifted_payoff R g ps lab ys).mpr
    apply plan.yes _ game _ (congrArg CGS.EdgeWorld.project st)
    intro n
    have h := (marked (legal n)).1 _ |>.mp (path n)
    rw [lifted_word R g ps lab R.yes ys] at h; exact h
  · intro y r notEta ys st legal path
    have neg : ¬g.StateSat V (.can c (pathOf ps R.formula)) y.project :=
      fun can=>notEta ((g.edge_state V lab eta y).mpr ((Gtrue r).mpr can))
    intro yes
    apply plan.no _ neg _ (congrArg CGS.EdgeWorld.project st) _ ((lifted_payoff R g ps lab ys).mp yes)
    intro n
    have h := (marked (legal n)).2 _ |>.mp (path n)
    rw [lifted_word R g ps lab R.no ys] at h; exact h

/-- The E-extension coexists with preservation of every old subformula,
not merely the particular input template or its outer strategic clause. -/
theorem conservative_extension (V : A→X→Prop) (x : X) (h : g.StateSat V (G R c eta ps) x) :
    ∃ lab : Marks R → g.EdgeWorld → Prop,
      g.edgeGame.StateSat (g.merged V lab) (E R c eta ps) (.root x) ∧
      (∀ s : State k A,∀ y,g.edgeGame.StateSat (g.merged V lab) (embed R s) y ↔ g.StateSat V s y.project) ∧
      (∀ p : Path k A,∀ ys n,g.edgeGame.PathSat (g.merged V lab) (p.rename Sum.inl) ys n ↔
        g.PathSat V p (fun j=>(ys j).project) n) ∧
      (CGS.FiniteWorlds (X:=X) → CGS.FiniteWorlds (X:=g.EdgeWorld)) ∧
      (g.FiniteActions → g.edgeGame.FiniteActions) := by
  obtain ⟨plan⟩ := menu_exists R g c ps V
  let lab := labels R g c ps plan
  exact ⟨lab,realize_E R g c eta ps V x h plan,g.edge_state V lab,g.edge_path V lab,
    g.edge_finite,g.edge_finite_actions⟩

theorem GE (χ : State k A)
    (premise : Valid.{u,v} ((E R c eta ps).imp (embed R χ))) : Valid.{u,v} ((G R c eta ps).imp χ) := by
  intro X g V x; apply (g.state_imp ..).mpr; intro h
  obtain ⟨lab,e,preserve,_⟩ := conservative_extension R g c eta ps V x h
  exact (preserve χ (.root x)).mp ((g.edgeGame.state_imp ..).mp (premise _ g.edgeGame (g.merged V lab) (.root x)) e)

end ATLRabin.Paper.Schema
