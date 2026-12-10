import ATLRabin.CTL.SpoilerRefutation

/-! # Weak completeness of the original Reynolds CTL* calculus

No completeness theorem, automaton oracle or full-path lifting predicate
is assumed. Unsatisfiability supplies a finite directional refuter. The
AA expansion records its internal state, and the last-switch LC derivation
refutes its claim. This proves the original object-level Hilbert statement
by a different argument from Reynolds's chronicle construction.
-/
namespace ATLRabin.CT
open Game Branching Separation Separation.Dir Derives Spec

theorem refutable_of_no_finite_model (p : F) (noneAvailable : ¬FinSat p) : Derives p.neg := by
  let L := p.closure
  obtain ⟨g,refutes⟩ := no_model_spoiler p noneAvailable
  let A := Wiring.data L g
  let S := Wiring.flags L g
  let B := S.bad p
  have guard : Derives (A.theta.imp B) := by
    apply ltl_from (Wiring.rules L A) (Wiring.validRules L A)
    intro e applies; apply (Word.imp ..).mpr
    exact Wiring.rejection_bad L g e p p.self_mem p.closure_closed refutes (obey:=applies)
  have st : A.theta.StateLike := ⟨trivial,trivial,trivial⟩
  have necessary : Derives (A.theta.imp B.box) := trans (modal_stable st) (monoA guard)
  apply Derives.aa A (p:=p.neg) _ (trans necessary (S.impossible p))
  intro i; exact Wiring.fresh L p p.self_mem i

theorem finite_model_of_consistent (p : F) (con : ¬Derives p.neg) : FinSat p :=
  Classical.byContradiction (fun no=>con (refutable_of_no_finite_model p no))

/-- A finite derivation in the printed calculus iff truth on all actual
    paths in all small serial transition structures. All universes are
    handled by `sound_all`; counterexamples always have small models. -/
theorem reynolds_completeness (p : F) : Derives p ↔ Valid p := by
  refine ⟨sound,?_⟩; intro valid
  have no : ¬FinSat p.neg := by
    rintro ⟨_,M,_,w,leg,h⟩; exact h (valid M w leg 0)
  exact lift1 (refutable_of_no_finite_model p.neg no) (by simp)

theorem valid_at_zero_complete (p : F) (h : ∀{X : Type} (M : Model X) (w : Stream X),M.Legal w → M.Sat p w 0) :
    Derives p :=
  (reynolds_completeness p).mpr (fun M w legal i=>(M.suffix p w i).mpr (h M _ (M.legal_shift w legal i)))

end ATLRabin.CT
