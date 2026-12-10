import ATLRabin.Automata.PaperCertificates

import ATLRabin.Semantics.ConservativeElimination

/-! # The original rule with arbitrary checked diagrams

This is the public object-language statement. Read `G` and `E`: the
two mode spaces are the exact duplicate-free closures including all
letter slots, with independent checked input proof trees for both signs. -/

namespace ATLRabin.Paper.Schema
open Game Separation
open ATLRabin.Witness (pathOf conjunction letter pathOf_iff)
variable {k n : Nat} {A : Type} (R : Instance n)
abbrev Pos := Mode R.yes.clauses
abbrev Neg := Mode R.no.clauses
abbrev Marks := Sum (Pos R) (Neg R)
abbrev Vocabulary (A : Type) := Sum A (Marks R)
def embed (s : State k A) : State k (Vocabulary R A) := s.rename Sum.inl
def plus (m : Pos R) : State k (Vocabulary R A) := .atom (.inr (.inl m))
def minus (m : Neg R) : State k (Vocabulary R A) := .atom (.inr (.inr m))
abbrev ν (ps : Fin n → State k A) (i : Fin n) := embed R (ps i)

def combine {J B : Type} (ps : Fin n → State k B) (mark : J → State k B) : Sum (Fin n) J → State k B
  | .inl i => ps i | .inr m => mark m
abbrev posParams (ps : Fin n → State k A) := combine (ν R ps) (plus R)
abbrev negParams (ps : Fin n → State k A) := combine (ν R ps) (minus R)

def G (c : Coalition k) (eta : State k A) (ps : Fin n → State k A) : State k A :=
  CGS.AG (eta.iffF (.can c (pathOf ps R.formula)))

def E (c : Coalition k) (eta : State k A) (ps : Fin n → State k A) : State k (Vocabulary R A) :=
  let checkPlus := (Monitor.vectors (domain R.yes.clauses).length).map (fun m => State.P c (plus R m))
  let checkMinus := (Monitor.vectors (domain R.no.clauses).length).map (fun m => State.D c (minus R m))
  let phi := pathOf (ν R ps) R.formula
  let kp := pathOf (posParams R ps) R.yes.kappa
  let km := pathOf (negParams R ps) R.no.kappa
  (CGS.AG (conjunction checkPlus)).and ((CGS.AG (conjunction checkMinus)).and
    (CGS.AG (((embed R eta).imp (State.all (kp.imp phi))).and
      ((embed R eta).neg.imp (State.all (km.imp phi.neg))))))

universe u v
variable {X : Type u} {t : Dir (Fin n)}
noncomputable def enter (d : Diagram t) (g : CGS.{u,v} k X) {B : Type} (ps : Fin n→State k B) (V : B→X→Prop) :=
  fun x => Monitor.init (domain d.clauses) (letter g ps V x)
noncomputable def delta (d : Diagram t) (g : CGS.{u,v} k X) {B : Type} (ps : Fin n→State k B) (V : B→X→Prop) :=
  fun m x => Monitor.update (domain d.clauses) m (letter g ps V x)
theorem running (d : Diagram t) (g : CGS.{u,v} k X) {B : Type} (ps : Fin n→State k B) (V : B→X→Prop) (xs : Stream X) :
    Reaction.memory (delta d g ps V) (enter d g ps V) xs = Monitor.run (domain d.clauses) (fun j=>letter g ps V (xs j)) := by
  funext j; induction j with | zero => rfl | succ j ih => exact congrArg (fun m=>delta d g ps V m (xs (j+1))) ih

theorem kappa_path (d : Diagram t) (g : CGS.{u,v} k X) {B} (ps : Fin n→State k B) (V : B→X→Prop)
    (mark : Mode d.clauses → State k B) (xs : Stream X) :
    g.PathSat V (pathOf (combine ps mark) d.kappa) xs 0 ↔
      ∀ j,g.StateSat V (mark (Reaction.memory (delta d g ps V) (enter d g ps V) xs j)) (xs (j+1)) := by
  let w := fun j=>letter g ps V (xs j)
  let q := fun m j=>g.StateSat V (mark m) (xs j)
  rw [pathOf_iff,running]; apply Iff.trans _ (compatible d w q)
  apply Iff.of_eq; apply congrFun; apply Dir.valuation_congr
  intro i j; cases i with
  | inl i => change g.StateSat V (ps i) (xs j) ↔ letter g ps V (xs j) i =true; simp [ATLRabin.Witness.letter]
  | inr => rfl

theorem word_game (g : CGS.{u,v} k X) (ps : Fin n→State k A) (d : Diagram t) (V : A→X→Prop) (w : Stream X) :
    g.PathSat V (pathOf ps t) w 0 ↔
      (rabin d.clauses).Accepts id (Reaction.memory (delta d g ps V) (enter d g ps V) w) := by
  rw [running,recognizes]; apply (pathOf_iff g ps V w t 0).trans
  apply Iff.of_eq; apply congrFun; apply Dir.valuation_congr
  intro i j; simp [Monitor.atomVal,ATLRabin.Witness.letter]

end ATLRabin.Paper.Schema
