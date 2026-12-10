import ATLRabin.Semantics.WitnessFormula

/-! # Local positive forcing and contingent counterplay

A local proof of GW must separately build a positive enforcing strategy
and, given an arbitrary original strategy, an actual negative outcome.
The latter never exchanges the quantifiers over a coalition and its reply. -/

namespace ATLRabin
open Game
namespace CGS
universe u v t
variable {k : Nat} {X : Type u} {M : Type t} (G : CGS.{u,v} k X)

def lastMode (τ : M → X → M) (ι : X→M) : List X → X → M
  | [],x => ι x
  | y::l,x => τ (lastMode τ ι l y) x

theorem lastMode_at (τ : M → X → M) (ι : X→M) (xs : Stream X) (n : Nat) :
    lastMode τ ι (past [] xs n) (xs n)=Reaction.memory τ ι xs n := by
  induction n with | zero => rfl | succ n ih => exact congrArg (fun m=>τ m (xs (n+1))) ih

theorem force_marks (C : Fin k → Prop) (τ : M → X → M) (ι : X→M) (q : M→X→Prop) (x : X)
    (able : ∀ y,G.Reach x y → ∀ m,∃ c : G.Move C y,∀ z,G.Realizes C c z→q m z) :
    G.Can C (fun xs => ∀ n,q (Reaction.memory τ ι xs n) (xs (n+1))) x := by
  classical
  let p : G.Strategy C := fun h y => if r : G.Reach x y then (able y r (lastMode τ ι h y)).choose
    else fun i=>Classical.choice (G.action y i.val)
  refine ⟨p,?_⟩; intro xs start out n
  have r : G.Reach x (xs n) := start ▸ G.reach_after (G.outcome_legal C out) n
  have step := out n
  simp only [p,dif_pos r] at step
  have yes := (able (xs n) r (lastMode τ ι (past [] xs n) (xs n))).choose_spec (xs (n+1)) step
  exact lastMode_at τ ι xs n ▸ yes

theorem counter_marks (C : Fin k → Prop) (τ : M → X → M) (ι : X→M) (q : M→X→Prop) (x : X)
    (able : ∀ y,G.Reach x y → ∀ m,∀ c : G.Move C y,∃ z,G.Realizes C c z ∧ q m z)
    (p : G.Strategy C) :
    ∃ xs : Stream X,xs 0=x ∧ G.Outcomes C p xs ∧ ∀ n,q (Reaction.memory τ ι xs n) (xs (n+1)) := by
  classical
  let step (h : List X) (y : {z // G.Reach x z}) := (able y.val y.property (lastMode τ ι h y.val) (p h y.val)).choose
  have good (h : List X) (y : {z // G.Reach x z}) :
      G.Realizes C (p h y.val) (step h y) ∧ q (lastMode τ ι h y.val) (step h y) :=
    (able y.val y.property (lastMode τ ι h y.val) (p h y.val)).choose_spec
  have reachable (h : List X) (y : {z // G.Reach x z}) : G.Reach x (step h y) := by
    obtain ⟨a,_,z⟩ := (good h y).1
    exact G.reach_trans y.property (.cons ⟨a,z⟩ (.refl _))
  let run : Nat → {z // G.Reach x z} × List X :=
    Nat.rec (⟨x,.refl x⟩,[]) (fun _ t => (⟨step t.2 t.1,reachable t.2 t.1⟩,t.1.val::t.2))
  let xs (n) := (run n).1.val
  have hists (n) : (run n).2 = past [] xs n := by
    induction n with | zero => rfl | succ n ih => exact congrArg (List.cons (xs n)) ih
  have every (n) := good (run n).2 (run n).1
  refine ⟨xs,rfl,?_,?_⟩
  · intro n; change G.Realizes C (p (past [] xs n) (xs n)) (step (run n).2 (run n).1)
    rw [←hists]; exact (every n).1
  · intro n; rw [←lastMode_at,←hists]; exact (every n).2

end CGS
end ATLRabin
