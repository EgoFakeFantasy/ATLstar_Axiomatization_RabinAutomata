import ATLRabin.Semantics.IncomingEdges

/-! # Local strategic operations

One-step dual ability has the quantifiers ∀ coalition action, ∃ feasible
reply. Universal path quantification ranges over actual infinite paths;
global state assertions include the root and every reachable position. -/

namespace ATLRabin
open Game
namespace CGS
universe u v
variable {k : Nat} {X : Type u} (G : CGS.{u,v} k X)

def consStream (x : X) (w : Stream X) : Stream X | 0 => x | n+1 => w n

theorem cons_past (x : X) (w : Stream X) (n) :
    past [] (consStream x w) (n+1)=past [] w n ++ [x] := by
  induction n with | zero => rfl | succ n ih => exact congrArg (List.cons (w n)) ih

theorem outcome_first (C : Fin k → Prop) (p : G.Strategy C) (x z : X)
    (leg : G.Realizes C (p [] x) z) :
    ∃ w : Stream X,w 0=x ∧ w 1=z ∧ G.Outcomes C p w := by
  let tail : G.Strategy C := fun h y => p (h++[x]) y
  obtain ⟨ys,st,ok⟩ := G.strategy_extends C z tail
  refine ⟨consStream x ys,rfl,st,?_⟩
  intro n; cases n with
  | zero => change G.Realizes C (p [] x) (ys 0); rw [st]; exact leg
  | succ n => rw [cons_past]; exact ok n

theorem next_iff (C : Fin k → Prop) (P : X → Prop) (x : X) :
    G.Can C (fun w => P (w 1)) x ↔ ∃ c : G.Move C x,∀ z,G.Realizes C c z → P z := by
  constructor
  · rintro ⟨p,wins⟩; refine ⟨p [] x,?_⟩; intro z hz
    obtain ⟨w,st,first,ok⟩ := G.outcome_first C p x z hz; exact first ▸ wins w st ok
  · rintro ⟨c,force⟩
    classical
    let p : G.Strategy C := fun _ y => if h : y=x then h ▸ c else fun i=>Classical.choice (G.action y i.val)
    refine ⟨p,?_⟩; intro w start out
    apply force (w 1); have step := out 0
    change G.Realizes C (p [] (w 0)) (w 1) at step
    have py : p [] (w 0) = start ▸ c := by simp [p,start]
    rw [py] at step
    exact (G.realizes_cast C start.symm c _).mp step

theorem sat_P {A} (V : A → X → Prop) (c : Coalition k) (s : State k A) (x : X) :
    G.StateSat V (State.P c s) x ↔ ∃ a : G.Move c.members x, ∀ z,G.Realizes c.members a z → G.StateSat V s z :=
  G.next_iff c.members _ x

theorem sat_D {A} (V : A → X → Prop) (c : Coalition k) (s : State k A) (x : X) :
    G.StateSat V (State.D c s) x ↔ ∀ a : G.Move c.members x, ∃ z,G.Realizes c.members a z ∧ G.StateSat V s z := by
  change (¬ G.StateSat V (State.P c s.neg) x) ↔ _
  rw [G.sat_P]; change (¬∃ a,∀ z,G.Realizes c.members a z → ¬G.StateSat V s z) ↔ _
  classical simp

inductive Reach : X → X → Prop
  | refl (x) : Reach x x
  | cons {x z y} : G.Step x z → Reach z y → Reach x y

theorem reach_trans {x z y} (a : G.Reach x z) (b : G.Reach z y) : G.Reach x y := by
  induction a with | refl => exact b | cons edge _ ih => exact .cons edge (ih b)

theorem reach_after {w : Stream X} (leg : G.PathLegal w) (n : Nat) : G.Reach (w 0) (w n) := by
  induction n with | zero => exact .refl _ | succ n ih => exact G.reach_trans ih (.cons (leg n) (.refl _))

theorem has_path (x : X) : ∃ w : Stream X,w 0=x ∧ G.PathLegal w := by
  let p : G.Strategy (Coalition.empty k).members := fun _ _ i => Bool.noConfusion i.property
  obtain ⟨w,st,out⟩ := G.strategy_extends _ x p
  exact ⟨w,st,G.outcome_legal _ out⟩

theorem reach_path {x y : X} (r : G.Reach x y) : ∃ w : Stream X, w 0=x ∧ G.PathLegal w ∧ ∃ n, w n=y := by
  induction r with
  | refl a => obtain ⟨w,st,h⟩ := G.has_path a; exact ⟨w,st,h,0,st⟩
  | @cons x z y e _ ih =>
    obtain ⟨w,st,h,n,finish⟩ := ih
    refine ⟨consStream x w,rfl,?_,n+1,finish⟩
    intro j; cases j with
    | zero => change G.Step x (w 0); rw [st]; exact e
    | succ j => exact h j

theorem path_always {A} (V : A→X→Prop) (p : Path k A) (w : Stream X) (n : Nat) :
    G.PathSat V p.always w n ↔ ∀j,n≤j→G.PathSat V p w j := by
  change (¬∃ j,n≤j ∧ ¬G.PathSat V p w j ∧ ∀ i,n≤i→i<j→True) ↔ _
  grind

def AG {k A} (s : State k A) := State.all (Path.always (.state s))

theorem sat_AG {A} (V : A→X→Prop) (p : State k A) (x : X) :
    G.StateSat V (AG p) x ↔ ∀ y,G.Reach x y → G.StateSat V p y := by
  rw [AG,G.all_iff]
  constructor
  · intro h y r; obtain ⟨w,st,leg,n,atY⟩ := G.reach_path r
    have yes := (G.path_always ..).mp (h w st leg) n (Nat.zero_le n)
    change G.StateSat V p (w n) at yes; exact atY ▸ yes
  · intro h w st legal; apply (G.path_always ..).mpr; intro n _
    exact h _ (st ▸ G.reach_after legal n)

end CGS
end ATLRabin
