import ATLRabin.CTL.ReynoldsSound

/-! # Admissible linear and modal reasoning inside Reynolds

The PLTL reflection principle returns a derivation (using the independent
C1–C8 completeness proof). E-subformulas and atoms are treated as unrelated
word letters; hence this principle cannot solve branching validity. -/
namespace ATLRabin.CT
open Separation Separation.Dir
namespace Word
def At (e : Val F) (f : F) (n : Nat) := Fut e f.lin n
@[simp] theorem top (e n) : At e F.top n := True.intro
@[simp] theorem bot (e n) : ¬At e F.bot n := fun h=>h trivial
@[simp] theorem neg (e) (a : F) (n) : At e a.neg n ↔ ¬At e a n := Iff.rfl
@[simp] theorem and (e) (a b : F) (n) : At e (a.and b) n ↔ At e a n ∧ At e b n := Iff.rfl
@[simp] theorem imp (e) (a b : F) (n) : At e (a.imp b) n ↔ (At e a n → At e b n) := by change (¬(At e a n ∧ ¬At e b n))↔_; grind
@[simp] theorem disj (e) (a b : F) (n) : At e (a.disj b) n ↔ At e a n ∨ At e b n := by change (¬(¬At e a n ∧ ¬At e b n))↔_; grind
@[simp] theorem iffF (e) (a b : F) (n) : At e (a.iffF b) n ↔ (At e a n ↔ At e b n) := by simp [F.iffF]; grind
@[simp] theorem x (e) (a : F) (n) : At e a.next n ↔ At e a (n+1) := step_fut ..
@[simp] theorem u (e) (a b : F) (n) :
    At e (a.until b) n ↔ ∃j,n≤j ∧ At e b j ∧ ∀t,n≤t→t<j→At e a t := future_interval
@[simp] theorem ev (e) (a : F) (n) : At e a.ev n ↔ ∃j,n≤j ∧ At e a j := by simp [F.ev]
@[simp] theorem g (e) (a : F) (n) : At e a.g n ↔ ∀j,n≤j→At e a j := by simp [F.g]
@[simp] theorem conj (e) (l : List F) (n) : At e (.conj l) n ↔ ∀a,a∈l → At e a n := by
  induction l with | nil=>simp [F.conj] | cons a l h=>simp [F.conj,h]
@[simp] theorem any (e) (l : List F) (n) : At e (.any l) n ↔ ∃a,a∈l ∧ At e a n := by
  induction l with | nil=>simp [F.any] | cons a l h=>simp [F.any,h]
theorem br (e) (i) (p : F) : F.br (fun f=>At e f i) p ↔ At e p i := by
  induction p with | atom | top | next | «until» | ex=>rfl | neg _ h=>exact not_congr h
                   | and _ _ h g=>exact and_congr h g
end Word

namespace Derives
theorem ltl (a : F) (ok : ∀ e,Word.At e a 0) : Derives a := by
  obtain ⟨proof,good⟩ := (numbered_certificate a.lin).mp ok
  let L := a.lin.atoms
  let val (n : Nat) := if h:n<L.length then L[n] else F.top
  have idval (p : F) (hp:p∈L) : val (L.idxOf p)=p := by simp [val,List.idxOf_lt_length_iff.mpr hp]
  have pair {A B C : Type} (op:A→B→C) {u v x y} (e:u=v) (h:x=y) : op u x=op v y := by cases e; cases h; rfl
  have recover (p : F) (incl:∀s,s∈p.lin.atoms → s∈L) :
      F.embed val (Linear.F.ofDir (p.lin.ren L.idxOf))=p := by
    induction p with
    | atom p | ex p _ =>exact idval _ (incl _ (.head _))
    | top=>rfl
    | neg p ih=>exact congrArg F.neg (ih incl)
    | next p ih=>exact congrArg F.next (ih incl)
    | and p q ih jh=>exact pair F.and (ih (fun s h=>incl s (List.mem_append_left _ h))) (jh (fun s h=>incl s (List.mem_append_right _ h)))
    | «until» p q ih jh=>exact pair F.until (ih (fun s h=>incl s (List.mem_append_left _ h))) (jh (fun s h=>incl s (List.mem_append_right _ h)))
  exact recover a (fun _ h=>h) ▸ (linear (Linear.Tree.checked proof good) val)

theorem join (L : List F) (h:∀f,f∈L→Derives f) : Derives (F.conj L) := by
  induction L with
  | nil=>exact taut (fun _=>trivial)
  | cons a l ih=>exact lift2 (h a (.head _)) (ih (fun f m=>h f (.tail _ m))) (fun _ x y=>And.intro x y)

/-- Use global instances of *existing theorems* inside a linear argument. -/
theorem ltl_from (L : List F) (prem : ∀f,f∈L→Derives f) (a : F)
    (h : ∀e,(∀f,f∈L→∀n,Word.At e f n) → Word.At e a 0) : Derives a := by
  apply Derives.mp (Derives.genG (join L prem))
  apply ltl; intro e; apply (Word.imp ..).mpr; intro base
  exact h e (fun f hf n=>(Word.conj ..).mp ((Word.g ..).mp base n (Nat.zero_le n)) f hf)

theorem contra {a b : F} (h : Derives (a.imp b)) : Derives (b.neg.imp a.neg) := lift1 h (by simp; grind)
theorem trans {a b c : F} (h : Derives (a.imp b)) (s : Derives (b.imp c)) : Derives (a.imp c) := lift2 h s (by simp; grind)
theorem monoA {a b : F} (h : Derives (a.imp b)) : Derives (a.box.imp b.box) := .mp (.genA h) (.c9 ..)
theorem monoG {a b : F} (h : Derives (a.imp b)) : Derives (a.g.imp b.g) := .mp (.genG h) (.c2 ..)
theorem monoAG {a b : F} (h : Derives (a.imp b)) : Derives (a.ag.imp b.ag) := monoA (monoG h)
theorem monoX {a b : F} (h : Derives (a.imp b)) : Derives (a.next.imp b.next) :=
  .mp (.mp (.genG h) (lift1 (.c3 (a.imp b)) (by simp; grind))) (.c5 ..)
theorem monoE {a b : F} (h : Derives (a.imp b)) : Derives (a.ex.imp b.ex) := by
  have ax := monoA (contra h)
  exact lift2 (lift2 ax (c13 a) (c:=b.neg.box.imp a.ex.neg) (by simp; grind)) (c13 b) (by simp; grind)
theorem a_intro_e (a : F) : Derives (a.imp a.ex) := trans (.c12 _) (.c11 _)
end Derives
end ATLRabin.CT
