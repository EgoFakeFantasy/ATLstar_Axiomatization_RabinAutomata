import ATLRabin.Semantics.LocalWitness

import ATLRabin.Games.UniformMenus

/-! # The native GW implication and source-world witness menus

The unconditional GW proof starts from the displayed formula E in an
arbitrary interpretation; it does not call game determinacy. To prepare
the converse model expansion we separately construct the signed menus
using uniform Rabin strategies for the actual original-world payoff. -/

namespace ATLRabin
namespace CGS
open Game
universe u v
variable {k : Nat} {X : Type u} (g : CGS.{u,v} k X)
theorem can_congr (c : Fin k → Prop) {P Q : Stream X→Prop} (h : ∀ w,P w ↔Q w) (x : X) :
    g.Can c P x ↔ g.Can c Q x := by
  constructor <;> rintro ⟨p,win⟩ <;> refine ⟨p,fun w st out=>?_⟩
  · exact (h w).mp (win w st out)
  · exact (h w).mpr (win w st out)
end CGS

namespace Witness
open Game Separation
universe u v
variable {k : Nat} {A L : Type} [DecidableEq L] {X : Type u}

omit [DecidableEq L] in
theorem pathOf_rename {B} (ps : L→State k A) (map : A→B) (d : Dir L) :
    pathOf (fun i=>(ps i).rename map) d = (pathOf ps d).rename map := by
  induction d <;> simp_all [pathOf,Path.rename,State.rename]

variable (f : Dir L) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : L→State k A)

theorem GW (V : Vocabulary f A → X → Prop) (x : X) :
    g.StateSat V ((E f c eta ps).imp (embed f (G f c eta ps))) x := by
  apply (g.state_imp ..).mpr; intro holds
  have l := (E_iff f g c eta ps V x).mp holds
  let old := fun a=>V (.inl a)
  have path (w : Stream X) : g.PathSat V (pathOf (ν f ps) f) w 0 ↔ g.PathSat old (pathOf ps f) w 0 := by
    change g.PathSat V (pathOf (fun i=>(ps i).rename Sum.inl) f) w 0 ↔ _
    rw [pathOf_rename]; exact path_reduct .. 
  apply (state_reduct g Sum.inl V (G f c eta ps) x).mpr
  apply (g.sat_AG ..).mpr; intro y reachable
  apply (g.state_iff ..).mpr; constructor
  · intro et
    have et' := (state_reduct g Sum.inl V eta y).mpr et
    let τ := delta f g (ν f ps) V; let ι := enter f g (ν f ps) V
    obtain ⟨policy,safe⟩ := g.force_marks c.members τ ι (fun m z=>V (.inr (.inl m)) z) y
      (fun z reach => l.positive z (g.reach_trans reachable reach))
    refine ⟨policy,?_⟩; intro w st out
    exact (path w).mp (l.whenTrue y reachable et' w st (g.outcome_legal _ out) (safe w st out))
  · intro wins; apply Classical.byContradiction; intro ne
    obtain ⟨policy,safe⟩ := wins
    let τ := delta f.neg g (ν f ps) V; let ι := enter f.neg g (ν f ps) V
    obtain ⟨w,st,out,marks⟩ := g.counter_marks c.members τ ι (fun m z=>V (.inr (.inr m)) z) y
      (fun z reach => l.negative z (g.reach_trans reachable reach)) policy
    exact l.whenFalse y reachable (fun h=>ne ((state_reduct g Sum.inl V eta y).mp h)) w st
      (g.outcome_legal _ out) marks ((path w).mpr (safe w st out))

structure MenuPlan (V : A→X→Prop) where
  positive : X → Pos f → X → Prop
  negative : X → Neg f → X → Prop
  force : ∀ x m,∃ a : g.Move c.members x,∀ z,g.Realizes c.members a z→positive x m z
  reply : ∀ x m,∀ a : g.Move c.members x,∃ z,g.Realizes c.members a z∧negative x m z
  yes : ∀ x,g.StateSat V (.can c (pathOf ps f)) x→∀ w,w 0=x→
    Reaction.Follows (delta f g ps V) (enter f g ps V) positive w → g.PathSat V (pathOf ps f) w 0
  no : ∀ x,¬g.StateSat V (.can c (pathOf ps f)) x→∀ w,w 0=x→
    Reaction.Follows (delta f.neg g ps V) (enter f.neg g ps V) negative w → ¬g.PathSat V (pathOf ps f) w 0

theorem word_game (d : Dir L) (V : A→X→Prop) (w : Stream X) :
    g.PathSat V (pathOf ps d) w 0 ↔
      (Monitor.machine d.pairs).Accepts id (Reaction.memory (delta d g ps V) (enter d g ps V) w) := by
  rw [running]; exact interpretation g ps V w d

theorem menu_exists (V : A→X→Prop) : Nonempty (MenuPlan f g c ps V) := by
  classical
  let d := g.reactions c.members
  obtain ⟨act,legal,good⟩ := d.positive_menus (delta f g ps V) (enter f g ps V) (Monitor.machine f.pairs)
    (Monitor.vectors _) Monitor.vectors_full
  obtain ⟨resp,allowed,safe⟩ := d.negative_menus (delta f.neg g ps V) (enter f.neg g ps V) (Monitor.machine f.neg.pairs)
    (Monitor.vectors _) Monitor.vectors_full
  let plus x m z := d.post x (act x m) z
  let minus x m z := ∃ t,d.available x t ∧ resp x m t=z
  refine ⟨⟨plus,minus,?_,?_,?_,?_⟩⟩
  · intro x m
    let a := act x m
    have eq : a.1=x := legal x m
    exact ⟨eq ▸ a.2,fun _ t=>⟨eq,t⟩⟩
  · intro x m a
    let t : g.Tagged c.members := ⟨x,a⟩
    obtain ⟨eq,reply⟩ := allowed x m t rfl
    exact ⟨_,reply,t,rfl,rfl⟩
  · intro x can w start follows; apply (word_game g ps f V w).mpr
    apply good x _ w start follows; apply (g.reaction_can c.members _ x).mp
    exact (g.can_congr c.members (word_game g ps f V) x).mp can
  · intro x no w start follows
    have neg := word_game g ps f.neg V w
    apply neg.mpr; apply safe x _ w start follows
    intro conflict; apply no
    apply (g.can_congr c.members (P:=fun w=>¬(Monitor.machine f.neg.pairs).Accepts id
      (Reaction.memory (delta f.neg g ps V) (enter f.neg g ps V) w)) ?_ x).mp ((g.reaction_can c.members _ x).mpr conflict)
    intro xs; have h := not_congr (word_game g ps f.neg V xs).symm
    exact h.trans (show (¬¬g.PathSat V (pathOf ps f) xs 0) ↔ _ from Classical.not_not)

end Witness
end ATLRabin
