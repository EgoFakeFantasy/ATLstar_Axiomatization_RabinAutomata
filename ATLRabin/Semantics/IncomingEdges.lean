import ATLRabin.Semantics.FunctionalCover

/-! # Old-formula preservation and incoming-edge copies

The strongly functional successor law is proved for this particular edge
expansion. Every old nested strategic formula and every path index is
preserved, also with completely arbitrary disjoint fresh labels.
Both vertices and actions stay finite when they were finite originally. -/

namespace ATLRabin
open Game
universe u v t
namespace Cover
variable {X : Type u} {Y : Type t} {k : Nat} (E : Cover X Y) (G : CGS.{u,v} k X)
  {A B : Type} (names : A → B) (V : A → X → Prop) (N : B → Y → Prop)
  (valuation : ∀ a y,N (names a) y ↔ V a (E.project y))

include valuation
mutual
  theorem state_preserved : ∀ (s : State k A) y,
      (E.game G).StateSat N (s.rename names) y ↔ G.StateSat V s (E.project y)
    | .atom a,y => valuation a y
    | .top,_ => Iff.rfl
    | .neg a,y => not_congr (state_preserved a y)
    | .and a b,y => and_congr (state_preserved a y) (state_preserved b y)
    | .can c p,y => E.can_iff G c.members _ _ y (fun ys _ _ => path_preserved p ys 0)
  theorem path_preserved : ∀ (p : Path k A) (ys : Stream Y) n,
      (E.game G).PathSat N (p.rename names) ys n ↔ G.PathSat V p (fun i => E.project (ys i)) n
    | .state (.atom a),ys,n => valuation a (ys n)
    | .state a,ys,n => state_preserved a (ys n)
    | .neg a,ys,n => not_congr (path_preserved a ys n)
    | .and a b,ys,n => and_congr (path_preserved a ys n) (path_preserved b ys n)
    | .next a,ys,n => path_preserved a ys (n+1)
    | .until a b,ys,n => by
      change (∃ j,n≤j ∧ _ ∧ ∀ i,n≤i→i<j→_) ↔ (∃ j,n≤j ∧ _ ∧ ∀ i,n≤i→i<j→_)
      apply exists_congr; intro j; apply and_congr Iff.rfl; apply and_congr (path_preserved b ys j)
      constructor <;> intro h i l lt
      · exact (path_preserved a ys i).mp (h i l lt)
      · exact (path_preserved a ys i).mpr (h i l lt)
end

end Cover
namespace CGS
variable {X : Type u} {k : Nat} (G : CGS.{u,v} k X)
inductive EdgeWorld
  | root : X → EdgeWorld
  | edge (x z : X) (leg : G.Step x z) : EdgeWorld

namespace EdgeWorld
variable {G}
def project : G.EdgeWorld → X | .root x | .edge _ x _ => x

noncomputable def choose (x z : X) : G.EdgeWorld := by
  classical exact if h : G.Step x z then .edge x z h else .root z

theorem choose_right (x z : X) : (choose (G:=G) x z).project=z := by unfold choose; split <;> rfl
theorem choose_edge {x z : X} (leg : G.Step x z) : choose (G:=G) x z=.edge x z leg := dif_pos leg

end EdgeWorld

noncomputable def edgeCover : Cover X G.EdgeWorld where
  project := EdgeWorld.project
  next y z := EdgeWorld.choose y.project z
  right _ _ := EdgeWorld.choose_right ..

noncomputable def edgeGame := G.edgeCover.game G

def merged {A B : Type} (V : A → X → Prop) (labels : B → G.EdgeWorld → Prop) : Sum A B → G.EdgeWorld → Prop
  | .inl p,y => V p y.project | .inr q,y => labels q y

theorem edge_state {A B : Type} (V : A → X → Prop) (labels : B → G.EdgeWorld → Prop)
    (s : State k A) (y : G.EdgeWorld) :
    G.edgeGame.StateSat (G.merged V labels) (s.rename Sum.inl) y ↔ G.StateSat V s y.project :=
  G.edgeCover.state_preserved G Sum.inl V (G.merged V labels) (fun _ _ => Iff.rfl) s y

theorem edge_path {A B : Type} (V : A → X → Prop) (labels : B → G.EdgeWorld → Prop)
    (p : Path k A) (ys : Stream G.EdgeWorld) (n : Nat) :
    G.edgeGame.PathSat (G.merged V labels) (p.rename Sum.inl) ys n ↔ G.PathSat V p (fun i=> (ys i).project) n :=
  G.edgeCover.path_preserved G Sum.inl V (G.merged V labels) (fun _ _ => Iff.rfl) p ys n

def FiniteWorlds := ∃ L : List X, ∀ x,x∈L
def FiniteActions := ∀ x i, ∃ L : List (G.Act x i), ∀ a,a∈L

theorem edge_finite (h : FiniteWorlds (X:=X)) : FiniteWorlds (X:=G.EdgeWorld) := by
  classical
  obtain ⟨xs,full⟩ := h
  refine ⟨xs.map EdgeWorld.root ++ xs.flatMap (fun x=>xs.map (EdgeWorld.choose (G:=G) x)),?_⟩
  intro y; cases y with
  | root x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,full x,rfl⟩)
  | edge x z leg => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,full x,
      List.mem_map.mpr ⟨z,full z,EdgeWorld.choose_edge leg⟩⟩)

theorem edge_finite_actions (h : G.FiniteActions) : G.edgeGame.FiniteActions := fun y => h y.project

end CGS
end ATLRabin
