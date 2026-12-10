import ATLRabin.CTL.BranchReconstruction

/-! # Finite-model property of standard CTL*

This is a semantic theorem, not a surrogate for Reynolds Hilbert
completeness. An arbitrary serial R-generated model realizing a finite
formula is compressed to a finite serial R-generated model. Its proof
uses only the checked Rabin compiler, tree game and word reconstruction,
not an imported tableau theorem or an assumed semantic equivalence. -/

namespace ATLRabin.CT
open Game Branching Separation Separation.Dir
open Spec
def FinSat (p : F) := ∃ (Y : Type) (M : Model Y),OneStep.Covered Y ∧
  ∃v : Stream Y,M.Legal v ∧ M.Sat p v 0

private theorem cover_d (L : List F) : OneStep.Covered (D L) := by
  refine ⟨none :: (List.finRange L.length).map some,?_⟩
  intro d; cases d with
  | none=>exact .head _
  | some j=>exact .tail _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)

theorem finite_model_property (p : F) {X : Type u} (M : Model X) (v : Stream X)
    (leg : M.Legal v) (sat : M.Sat p v 0) : FinSat p := by
  let r : M.Route := ⟨v,leg⟩
  let L := p.closure
  obtain ⟨Y,T,y,finite,_,holds⟩ := regularize (cover_d L) ⟨_,Monitor.vectors_full⟩
    (M.tree L) r none (decode L) (system L p) (M.realizes_system p r sat)
  exact ⟨Y,Reconstruction.model T,finite,Reconstruction.root_sat T y holds p.self_mem p.closure_closed⟩

/-- No pointedness convention is hidden: the witnessing fullpath supplies
    a world, and seriality is a property of the output frame itself. -/
theorem satisfiable_iff_finite (p : F) :
    (∃ (X : Type) (M : Model X) (v : Stream X),M.Legal v ∧ M.Sat p v 0) ↔ FinSat p :=
  ⟨fun ⟨_,M,v,h,g⟩=>finite_model_property p M v h g,fun ⟨X,M,_,v,h,g⟩=>⟨X,M,v,h,g⟩⟩

end ATLRabin.CT
