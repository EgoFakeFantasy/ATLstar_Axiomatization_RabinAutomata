import ATLRabin.Semantics.StrategicSyntax

/-! # Functional covers of world-history CGSs

Here a starting copy and an observed next base world determine the next
copy. Mere commutation of outcomes with projection does not imply this:
two distinct joint actions with the same projected outcome could
otherwise reveal a hidden choice. `can_iff` compares full strategy
spaces, including adaptive strategies and all possible outcomes. -/

namespace ATLRabin
open Game
universe u v t
structure Cover (X : Type u) (Y : Type t) where
  project : Y → X
  next : Y → X → Y
  right : ∀ y x, project (next y x)=x

namespace CGS
variable {k : Nat} {X : Type u} (G : CGS.{u,v} k X)
theorem realizes_cast (C : Fin k → Prop) {x y : X} (e : x=y) (c : G.Move C x) (z : X) :
    G.Realizes C (e ▸ c) z ↔ G.Realizes C c z := by cases e; rfl
end CGS

namespace Cover
variable {X : Type u} {Y : Type t} {k : Nat} (E : Cover X Y) (G : CGS.{u,v} k X)

def game : CGS.{t,v} k Y where
  Act y i := G.Act (E.project y) i
  action y i := G.action (E.project y) i
  delta y a := E.next y (G.delta (E.project y) a)

theorem realizes (C : Fin k → Prop) {y z : Y} (c : G.Move C (E.project y)) :
    (E.game G).Realizes C c z ↔ G.Realizes C c (E.project z) ∧ z=E.next y (E.project z) := by
  constructor
  · rintro ⟨a,agree,outcome⟩
    have eq : G.delta (E.project y) a = E.project z :=
      (E.right y _).symm.trans (congrArg E.project outcome)
    exact ⟨⟨a,agree,eq⟩,outcome.symm.trans (congrArg (E.next y) eq)⟩
  · rintro ⟨⟨a,agree,outcome⟩,eq⟩
    exact ⟨a,agree,(congrArg (E.next y) outcome).trans eq.symm⟩

noncomputable def seed (y : Y) (x : X) : Y := by
  classical exact if E.project y=x then y else E.next y x

theorem seed_right (y : Y) (x : X) : E.project (E.seed y x)=x := by
  unfold seed; split; assumption; exact E.right y x

def walkFrom (y : Y) (xs : Stream X) : Nat → Y
  | 0 => y | n+1 => E.next (walkFrom y xs n) (xs (n+1))
theorem project_walk (y : Y) {xs : Stream X} (start : xs 0=E.project y) :
    (fun n => E.project (E.walkFrom y xs n))=xs := by
  funext n; cases n with | zero => exact start.symm | succ n => exact E.right _ _

noncomputable def hist (start : Y) : List X → X → Y × List Y
  | [],x => (E.seed start x,[])
  | z::h,x => let (y,l) := hist start h z; (E.next y x,y::l)

theorem hist_right (y : Y) (h : List X) (x : X) : E.project (E.hist y h x).1=x := by
  cases h <;> first | exact E.seed_right _ _ | exact E.right _ _

theorem hist_walk (y : Y) {xs : Stream X} (st : xs 0=E.project y) (n : Nat) :
    E.hist y (past [] xs n) (xs n)=(E.walkFrom y xs n,past [] (E.walkFrom y xs) n) := by
  induction n with
  | zero => change (E.seed y (xs 0),[])=(y,[]); simp [seed,st]
  | succ n ih => change E.hist y (xs n::past [] xs n) (xs (n+1))=_
                 rw [hist,ih]; rfl

theorem map_past {S : Type u} {T : Type t} (f : S→T) (xs : Stream S) (n) :
    (past [] xs n).map f=past [] (fun j=>f (xs j)) n := by
  induction n with | zero => rfl | succ n ih => exact congrArg (List.cons (f (xs n))) ih

noncomputable def push (C : Fin k → Prop) (y : Y) (p : (E.game G).Strategy C) : G.Strategy C :=
  fun h x => (E.hist_right y h x) ▸ (p (E.hist y h x).2 (E.hist y h x).1)

def pull (C : Fin k → Prop) (p : G.Strategy C) : (E.game G).Strategy C :=
  fun h y => p (h.map E.project) (E.project y)

theorem push_lifts (C : Fin k → Prop) (y : Y) (p : (E.game G).Strategy C) {xs : Stream X}
    (start : xs 0=E.project y) (out : G.Outcomes C (E.push G C y p) xs) :
    (E.game G).Outcomes C p (E.walkFrom y xs) := by
  let w := E.walkFrom y xs
  have project (n) : E.project (w n)=xs n := congrFun (E.project_walk y start) n
  intro n; apply (E.realizes G C _).mpr; constructor
  · have old := (G.realizes_cast C (E.hist_right y (past [] xs n) (xs n)) _ (xs (n+1))).mp (out n)
    rw [E.hist_walk y start n] at old
    change G.Realizes C (p (past [] w n) (w n)) (E.project (w (n+1)))
    rw [project (n+1)]; exact old
  · change w (n+1)=E.next (w n) (E.project (w (n+1))); rw [project]; rfl

theorem pull_projects (C : Fin k → Prop) (p : G.Strategy C) {w : Stream Y}
    (out : (E.game G).Outcomes C (E.pull G C p) w) :
    G.Outcomes C p (fun n => E.project (w n)) := by
  intro n
  have old := ((E.realizes G C _).mp (out n)).1
  change G.Realizes C (p ((past [] w n).map E.project) (E.project (w n))) _ at old
  rw [map_past] at old; exact old

theorem can_iff (C : Fin k → Prop) (P : Stream Y → Prop) (Q : Stream X → Prop) (y : Y)
    (match_ : ∀ ys,ys 0=y → (E.game G).PathLegal ys → (P ys ↔ Q (fun n=>E.project (ys n)))) :
    (E.game G).Can C P y ↔ G.Can C Q (E.project y) := by
  constructor
  · rintro ⟨p,win⟩
    refine ⟨E.push G C y p,?_⟩; intro xs st out
    let ys := E.walkFrom y xs
    have p_out := E.push_lifts G C y p st out
    have h := (match_ ys rfl ((E.game G).outcome_legal C p_out)).mp (win ys rfl p_out)
    exact (E.project_walk y st) ▸ h
  · rintro ⟨p,win⟩; refine ⟨E.pull G C p,?_⟩
    intro ys st out; apply (match_ ys st ((E.game G).outcome_legal C out)).mpr
    exact win _ (congrArg E.project st) (E.pull_projects G _ _ out)

end Cover
end ATLRabin
