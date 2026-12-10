import ATLRabin.Semantics.Schema

/-! # Exact bidirectional reading of an arbitrary certified witness formula -/
namespace ATLRabin.Paper.Schema
open Game Separation
open ATLRabin.Witness (pathOf conjunction conjunction_iff)
universe u v
variable {k n : Nat} {A : Type} {X : Type u}
variable (R : Instance n) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : Fin n→State k A)
structure Local (V : Vocabulary R A → X → Prop) (root : X) : Prop where
  positive : ∀ y,g.Reach root y → ∀ m,∃ a : g.Move c.members y,∀ z,g.Realizes c.members a z → V (.inr (.inl m)) z
  negative : ∀ y,g.Reach root y → ∀ m,∀ a : g.Move c.members y,∃ z,g.Realizes c.members a z ∧ V (.inr (.inr m)) z
  whenTrue : ∀ y,g.Reach root y → g.StateSat V (embed R eta) y →
    ∀ xs,xs 0=y → g.PathLegal xs →
    (∀ n,V (.inr (.inl (Reaction.memory (delta R.yes g (ν R ps) V) (enter R.yes g (ν R ps) V) xs n))) (xs (n+1))) →
    g.PathSat V (pathOf (ν R ps) R.formula) xs 0
  whenFalse : ∀ y,g.Reach root y → ¬g.StateSat V (embed R eta) y →
    ∀ xs,xs 0=y → g.PathLegal xs →
    (∀ n,V (.inr (.inr (Reaction.memory (delta R.no g (ν R ps) V) (enter R.no g (ν R ps) V) xs n))) (xs (n+1))) →
    ¬g.PathSat V (pathOf (ν R ps) R.formula) xs 0

theorem E_iff (V : Vocabulary R A → X → Prop) (x : X) :
    g.StateSat V (E R c eta ps) x ↔ Local R g c eta ps V x := by
  let pp := (Monitor.vectors (domain R.yes.clauses).length).map (fun m => State.P c (plus R (A:=A) m))
  let nn := (Monitor.vectors (domain R.no.clauses).length).map (fun m => State.D c (minus R (A:=A) m))
  let psi := pathOf (ν R ps) R.formula
  let kp := pathOf (posParams R ps) (R.yes.kappa)
  let km := pathOf (negParams R ps) (R.no.kappa)
  have pk (xs : Stream X) := kappa_path R.yes g (ν R ps) V (plus R) xs
  have mk (xs : Stream X) := kappa_path R.no g (ν R ps) V (minus R) xs
  let pos := (embed R eta).imp (State.all (kp.imp psi))
  let neg := (embed R eta).neg.imp (State.all (km.imp psi.neg))
  change (g.StateSat V (CGS.AG (conjunction pp)) x ∧ g.StateSat V (CGS.AG (conjunction nn)) x ∧
    g.StateSat V (CGS.AG (pos.and neg)) x) ↔ _
  rw [g.sat_AG,g.sat_AG,g.sat_AG]
  constructor
  · rintro ⟨p,n,side⟩
    constructor
    · intro y reach m
      apply (g.sat_P V c (plus R m) y).mp
      exact (conjunction_iff g ..).mp (p y reach) _ (List.mem_map.mpr ⟨m,Monitor.vectors_full _,rfl⟩)
    · intro y reach m
      apply (g.sat_D V c (minus R m) y).mp
      exact (conjunction_iff g ..).mp (n y reach) _ (List.mem_map.mpr ⟨m,Monitor.vectors_full _,rfl⟩)
    · intro y reach et xs st leg all
      have imp := (g.state_imp ..).mp (side y reach).1 et
      have path := (g.all_iff ..).mp imp xs st leg
      exact (g.path_imp ..).mp path ((pk xs).mpr all)
    · intro y reach et xs st leg all
      have imp := (g.state_imp ..).mp (side y reach).2 et
      have path := (g.all_iff ..).mp imp xs st leg
      exact (g.path_imp ..).mp path ((mk xs).mpr all)
  · intro L
    refine ⟨?_,?_,?_⟩
    · intro y reach; apply (conjunction_iff g ..).mpr; intro a mem
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem; exact (g.sat_P ..).mpr (L.positive y reach m)
    · intro y reach; apply (conjunction_iff g ..).mpr; intro a mem
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem; exact (g.sat_D ..).mpr (L.negative y reach m)
    · intro y reach
      constructor
      · apply (g.state_imp ..).mpr; intro et; apply (g.all_iff ..).mpr; intro xs st leg
        apply (g.path_imp ..).mpr; intro applicable
        exact L.whenTrue y reach et xs st leg ((pk xs).mp applicable)
      · apply (g.state_imp ..).mpr; intro et; apply (g.all_iff ..).mpr; intro xs st leg
        apply (g.path_imp ..).mpr; intro applicable
        exact L.whenFalse y reach et xs st leg ((mk xs).mp applicable)

end ATLRabin.Paper.Schema
