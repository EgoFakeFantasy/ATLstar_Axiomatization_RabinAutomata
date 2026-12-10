import ATLRabin.Automata.RabinNormalForm

import ATLRabin.LTL.LinearSound

/-! # Finite proof syntax and the native future linear calculus

No validity oracle occurs in `Tree.conclusion`. Its leaves are the eight
original schemata or successful finite Boolean checks. Modus ponens is
accepted only if its two recursively checked children actually match. -/

namespace ATLRabin.Linear
namespace F
open Separation
def ofDir : Dir Nat → F
  | .atom i => .atom i | .top => .top | .neg a => .neg (ofDir a)
  | .and a b => .and (ofDir a) (ofDir b) | .step a => .next (ofDir a)
  | .until a b => .until (ofDir a) (ofDir b)
def toDir : F → Dir Nat
  | .atom i => .atom i | .top => .top | .neg a => .neg (toDir a)
  | .and a b => .and (toDir a) (toDir b) | .next a => .step (toDir a)
  | .until a b => .until (toDir a) (toDir b)
theorem of_to (a : F) : ofDir (toDir a)=a := by induction a <;> simp_all [ofDir,toDir]
theorem to_of (a : Dir Nat) : toDir (ofDir a)=a := by induction a <;> simp_all [ofDir,toDir]
theorem holds_ofDir (w : Word) (d : Dir Nat) (n : Nat) :
    Holds w (ofDir d) n ↔ Dir.Fut (fun k n => w n k) d n := by
  induction d generalizing n with
  | atom | top => rfl
  | neg a ih => exact not_congr (ih n)
  | and a b ha hb => exact and_congr (ha n) (hb n)
  | step a ih => exact (ih (n+1)).trans (Dir.step_fut _ n).symm
  | «until» a b ha hb =>
    change (∃ j, n≤j ∧ Holds w (ofDir b) j ∧ ∀ i,n≤i→i<j→Holds w (ofDir a) i) ↔ Until Dir.future _ _ n
    rw [future_interval]; simp only [ha,hb]

end F

inductive Tree where
  | bool (a : F)
  | c1 (a : F) | c2 (a b : F) | c3 (a : F)
  | c4 (a : F) | c5 (a b : F) | c6 (a : F)
  | c7 (a b : F) | c8 (a b : F)
  | mp (a b : F) (left right : Tree)
  | nec (p : Tree)
deriving Repr, DecidableEq

namespace Tree
def conclusion : Tree → Option F
  | .bool a => if a.check then some a else none
  | .c1 a => some (a.neg.neg.ev.iff' a.ev)
  | .c2 a b => some ((a.imp b).always.imp (a.always.imp b.always))
  | .c3 a => some (a.always.iff' (a.and (a.next.and a.always.next)))
  | .c4 a => some (a.neg.next.iff' a.next.neg)
  | .c5 a b => some ((a.imp b).next.imp (a.next.imp b.next))
  | .c6 a => some ((a.imp a.next).always.imp (a.imp a.always))
  | .c7 a b => some ((a.until b).iff' (b.disj (a.and (a.until b).next)))
  | .c8 a b => some ((a.until b).imp b.ev)
  | .mp a b l r => if conclusion l = some a ∧ conclusion r = some (a.imp b) then some b else none
  | .nec p => (conclusion p).map F.always

theorem checked (p : Tree) {a : F} (h : p.conclusion = some a) : HL a := by
  induction p generalizing a with
  | bool b =>
    simp only [conclusion] at h; split at h
    next yes => cases h; exact .taut _ yes
    next => cases h
  | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 =>
    simp only [conclusion,Option.some.injEq] at h; subst a
    first | apply HL.c1 | apply HL.c2 | apply HL.c3 | apply HL.c4 | apply HL.c5 | apply HL.c6 | apply HL.c7 | apply HL.c8
  | mp x y l r il ir =>
    simp only [conclusion] at h; split at h
    next ok => cases h; exact .mp (il ok.1) (ir ok.2)
    next => cases h
  | nec p ih =>
    simp only [conclusion,Option.map_eq_some_iff] at h
    obtain ⟨b,ok,rfl⟩ := h; exact .gen (ih ok)

theorem exists_of_hilbert {a : F} (h : HL a) : ∃ t : Tree,t.conclusion=some a := by
  induction h with
  | taut b yes => exact ⟨.bool b,by simp [conclusion,yes]⟩
  | c1 a => exact ⟨.c1 a,rfl⟩
  | c2 a b => exact ⟨.c2 a b,rfl⟩
  | c3 a => exact ⟨.c3 a,rfl⟩
  | c4 a => exact ⟨.c4 a,rfl⟩
  | c5 a b => exact ⟨.c5 a b,rfl⟩
  | c6 a => exact ⟨.c6 a,rfl⟩
  | c7 a b => exact ⟨.c7 a b,rfl⟩
  | c8 a b => exact ⟨.c8 a b,rfl⟩
  | @mp a b _ _ ia ib =>
    obtain ⟨l,hl⟩ := ia; obtain ⟨r,hr⟩ := ib
    exact ⟨.mp a b l r,by simp [conclusion,hl,hr]⟩
  | gen h ih => obtain ⟨t,ok⟩ := ih; exact ⟨.nec t,by simp [conclusion,ok]⟩

theorem finite_certificate (a : F) : (∃ t : Tree, t.conclusion=some a) ↔ ∀ w,Holds w a 0 := by
  constructor
  · rintro ⟨t,ok⟩; exact (linear_certificate_calculus a).mp (checked t ok)
  · intro h; exact exists_of_hilbert ((linear_certificate_calculus a).mpr h)

end Tree
end ATLRabin.Linear
