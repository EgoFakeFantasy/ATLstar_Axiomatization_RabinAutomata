import ATLRabin.Semantics.SchemaLocal

/-! # Soundness of GW and uniform menus for any actually checked witness data -/
namespace ATLRabin.Paper.Schema
open Game Separation
open ATLRabin.Witness (pathOf state_reduct path_reduct pathOf_rename)
universe u v
variable {k n : Nat} {A : Type} {X : Type u}
variable (R : Instance n) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : Fin n→State k A)
theorem GW (V : Vocabulary R A → X → Prop) (x : X) :
    g.StateSat V ((E R c eta ps).imp (embed R (G R c eta ps))) x := by
  apply (g.state_imp ..).mpr; intro holds
  have l := (E_iff R g c eta ps V x).mp holds
  let old := fun a=>V (.inl a)
  have path (w : Stream X) : g.PathSat V (pathOf (ν R ps) R.formula) w 0 ↔ g.PathSat old (pathOf ps R.formula) w 0 := by
    change g.PathSat V (pathOf (fun i=>(ps i).rename Sum.inl) R.formula) w 0 ↔ _
    rw [pathOf_rename]; exact path_reduct .. 
  apply (state_reduct g Sum.inl V (G R c eta ps) x).mpr
  apply (g.sat_AG ..).mpr; intro y reachable
  apply (g.state_iff ..).mpr; constructor
  · intro et
    have et' := (state_reduct g Sum.inl V eta y).mpr et
    let τ := delta R.yes g (ν R ps) V; let ι := enter R.yes g (ν R ps) V
    obtain ⟨policy,safe⟩ := g.force_marks c.members τ ι (fun m z=>V (.inr (.inl m)) z) y
      (fun z reach => l.positive z (g.reach_trans reachable reach))
    refine ⟨policy,?_⟩; intro w st out
    exact (path w).mp (l.whenTrue y reachable et' w st (g.outcome_legal _ out) (safe w st out))
  · intro wins; apply Classical.byContradiction; intro ne
    obtain ⟨policy,safe⟩ := wins
    let τ := delta R.no g (ν R ps) V; let ι := enter R.no g (ν R ps) V
    obtain ⟨w,st,out,marks⟩ := g.counter_marks c.members τ ι (fun m z=>V (.inr (.inr m)) z) y
      (fun z reach => l.negative z (g.reach_trans reachable reach)) policy
    exact l.whenFalse y reachable (fun h=>ne ((state_reduct g Sum.inl V eta y).mp h)) w st
      (g.outcome_legal _ out) marks ((path w).mpr (safe w st out))

structure MenuPlan (V : A→X→Prop) where
  positive : X → Pos R → X → Prop
  negative : X → Neg R → X → Prop
  force : ∀ x m,∃ a : g.Move c.members x,∀ z,g.Realizes c.members a z→positive x m z
  reply : ∀ x m,∀ a : g.Move c.members x,∃ z,g.Realizes c.members a z∧negative x m z
  yes : ∀ x,g.StateSat V (.can c (pathOf ps R.formula)) x→∀ w,w 0=x→
    Reaction.Follows (delta R.yes g ps V) (enter R.yes g ps V) positive w → g.PathSat V (pathOf ps R.formula) w 0
  no : ∀ x,¬g.StateSat V (.can c (pathOf ps R.formula)) x→∀ w,w 0=x→
    Reaction.Follows (delta R.no g ps V) (enter R.no g ps V) negative w → ¬g.PathSat V (pathOf ps R.formula) w 0

theorem menu_exists (V : A→X→Prop) : Nonempty (MenuPlan R g c ps V) := by
  classical
  let d := g.reactions c.members
  obtain ⟨act,legal,good⟩ := d.positive_menus (delta R.yes g ps V) (enter R.yes g ps V) (rabin R.yes.clauses)
    (Monitor.vectors _) Monitor.vectors_full
  obtain ⟨resp,allowed,safe⟩ := d.negative_menus (delta R.no g ps V) (enter R.no g ps V) (rabin R.no.clauses)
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
  · intro x can w start follows; apply (word_game g ps R.yes V w).mpr
    apply good x _ w start follows; apply (g.reaction_can c.members _ x).mp
    exact (g.can_congr c.members (word_game g ps R.yes V) x).mp can
  · intro x no w start follows
    have neg := word_game g ps R.no V w
    apply neg.mpr; apply safe x _ w start follows
    intro conflict; apply no
    apply (g.can_congr c.members (P:=fun w=>¬(rabin R.no.clauses).Accepts id
      (Reaction.memory (delta R.no g ps V) (enter R.no g ps V) w)) ?_ x).mp ((g.reaction_can c.members _ x).mpr conflict)
    intro xs; have h := not_congr (word_game g ps R.no V xs).symm
    exact h.trans (show (¬¬g.PathSat V (pathOf ps R.formula) xs 0) ↔ _ from Classical.not_not)

end ATLRabin.Paper.Schema
