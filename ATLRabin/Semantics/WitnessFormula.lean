import ATLRabin.Semantics.CoalitionStep

import ATLRabin.Automata.CheckedMonitor

/-! # The actual witness formula of the Rabin calculus

The language contains only current state atoms, Boolean connectives,
coalition ability, X and U. Past syntax, mode data and proof trees are
metalevel certificate data only. The signed auxiliary atoms are introduced
by disjoint sums, including for arbitrary deeply nested old parameters. -/

namespace ATLRabin
open Game Separation
namespace Witness
variable {k : Nat} {A : Type}
def pathOf {L : Type} (params : L → State k A) : Dir L → Path k A
  | .atom i => .state (params i) | .top => .state .top | .neg a => .neg (pathOf params a)
  | .and a b => .and (pathOf params a) (pathOf params b) | .step a => .next (pathOf params a)
  | .until a b => .until (pathOf params a) (pathOf params b)

def conjunction : List (State k A) → State k A | [] => .top | f::fs => .and f (conjunction fs)

variable {L : Type} [DecidableEq L] (f : Dir L)
abbrev Pos := Monitor.Mode (Monitor.closure f.pairs)
abbrev Neg := Monitor.Mode (Monitor.closure f.neg.pairs)
abbrev Marks := Sum (Pos f) (Neg f)
abbrev Vocabulary (A : Type) := Sum A (Marks f)

def embed (s : State k A) : State k (Vocabulary f A) := s.rename Sum.inl
def plus (m : Pos f) : State k (Vocabulary f A) := .atom (.inr (.inl m))
def minus (m : Neg f) : State k (Vocabulary f A) := .atom (.inr (.inr m))

def posParams (ps : L → State k A) : Monitor.Marked f → State k (Vocabulary f A)
  | .inl i => embed f (ps i) | .inr m => plus f m
def negParams (ps : L → State k A) : Monitor.Marked f.neg → State k (Vocabulary f A)
  | .inl i => embed f (ps i) | .inr m => minus f m

def G (c : Coalition k) (eta : State k A) (ps : L → State k A) : State k A :=
  CGS.AG (eta.iffF (.can c (pathOf ps f)))

def E (c : Coalition k) (eta : State k A) (ps : L → State k A) : State k (Vocabulary f A) :=
  let checkPlus := (Monitor.vectors (Monitor.closure f.pairs).length).map (fun m => State.P c (plus f m))
  let checkMinus := (Monitor.vectors (Monitor.closure f.neg.pairs).length).map (fun m => State.D c (minus f m))
  let phi := pathOf (fun i => embed f (ps i)) f
  let kp := pathOf (posParams f ps) (Monitor.kappa f)
  let km := pathOf (negParams f ps) (Monitor.kappa f.neg)
  (CGS.AG (conjunction checkPlus)).and ((CGS.AG (conjunction checkMinus)).and
    (CGS.AG (((embed f eta).imp (State.all (kp.imp phi))).and
      ((embed f eta).neg.imp (State.all (km.imp phi.neg))))))

/- State renaming (with arbitrary ambient target valuation) is a
semantics-preserving signature restriction in the identical game. -/
mutual
  theorem state_reduct {X : Type u} (g : CGS.{u,v} k X) {B : Type} (map : A→B) (V : B→X→Prop) :
      ∀ s : State k A,∀ x,g.StateSat V (s.rename map) x ↔ g.StateSat (fun a=>V (map a)) s x
    | .atom _,_ | .top,_ => Iff.rfl
    | .neg a,x => not_congr (state_reduct g map V a x)
    | .and a b,x => and_congr (state_reduct g map V a x) (state_reduct g map V b x)
    | .can c p,x => by
      change (∃ s,∀ w,w 0=x→g.Outcomes c.members s w→_) ↔ ∃ s,∀ w,w 0=x→g.Outcomes c.members s w→_
      constructor <;> rintro ⟨s,win⟩ <;> refine ⟨s,fun w st out => ?_⟩
      · exact (path_reduct g map V p w 0).mp (win w st out)
      · exact (path_reduct g map V p w 0).mpr (win w st out)
  theorem path_reduct {X : Type u} (g : CGS.{u,v} k X) {B : Type} (map : A→B) (V : B→X→Prop) :
      ∀ p : Path k A,∀ w n,g.PathSat V (p.rename map) w n ↔ g.PathSat (fun a=>V (map a)) p w n
    | .state s,w,n => state_reduct g map V s (w n)
    | .neg a,w,n => not_congr (path_reduct g map V a w n)
    | .and a b,w,n => and_congr (path_reduct g map V a w n) (path_reduct g map V b w n)
    | .next a,w,n => path_reduct g map V a w (n+1)
    | .until a b,w,n => by
      change (∃ j,n≤j ∧ _ ∧ ∀ i,n≤i→i<j→_) ↔ ∃ j,n≤j ∧ _ ∧ ∀ i,n≤i→i<j→_
      apply exists_congr; intro j; apply and_congr Iff.rfl; apply and_congr (path_reduct g map V b w j)
      constructor <;> intro h i low lt
      · exact (path_reduct g map V a w i).mp (h i low lt)
      · exact (path_reduct g map V a w i).mpr (h i low lt)
end

variable {X : Type u} (g : CGS.{u,v} k X)

theorem pathOf_iff {Q : Type} (ps : Q→State k A) (V : A→X→Prop) (w : Stream X) (d : Dir Q) (n : Nat) :
    g.PathSat V (pathOf ps d) w n ↔ Dir.Fut (fun i j => g.StateSat V (ps i) (w j)) d n := by
  induction d generalizing n with
  | atom | top => rfl
  | neg a ih => exact not_congr (ih n)
  | and a b ia ib => exact and_congr (ia n) (ib n)
  | step a ih => exact (ih (n+1)).trans (Dir.step_fut _ _).symm
  | «until» a b ia ib =>
    change (∃ j,n≤j ∧ _ ∧ ∀ i,n≤i→i<j→_) ↔ Until Dir.future _ _ n
    rw [future_interval]; apply exists_congr; intro j; apply and_congr Iff.rfl; apply and_congr (ib j)
    constructor <;> intro h i low lt
    · exact (ia i).mp (h i low lt)
    · exact (ia i).mpr (h i low lt)

theorem conjunction_iff (V : A→X→Prop) (fs : List (State k A)) (x : X) :
    g.StateSat V (conjunction fs) x ↔ ∀ f,f∈fs→g.StateSat V f x := by
  induction fs with
  | nil => simp [conjunction,CGS.StateSat]
  | cons f fs ih => change (_ ∧ _) ↔ _; rw [ih]; simp

noncomputable def letter (ps : L→State k A) (V : A→X→Prop) (x : X) (i : L) : Bool := by
  classical exact decide (g.StateSat V (ps i) x)

theorem interpretation (ps : L→State k A) (V : A→X→Prop) (w : Stream X) (d : Dir L) :
    g.PathSat V (pathOf ps d) w 0 ↔ (Monitor.machine d.pairs).Accepts id
      (Monitor.run (Monitor.closure d.pairs) (fun n => letter g ps V (w n))) := by
  apply (pathOf_iff g ps V w d 0).trans
  rw [Monitor.recognizes]; apply Iff.of_eq; apply congrFun; apply Dir.valuation_congr
  intro i n; simp [Monitor.atomVal,letter]

end Witness
end ATLRabin
