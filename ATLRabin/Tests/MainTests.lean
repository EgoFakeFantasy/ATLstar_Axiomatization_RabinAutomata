import ATLRabin.MainTheorems

import ATLRabin.Tests.PaperTests

/-! # Endpoint checks and a counterexample to a stronger, invalid rule

GE permits an expansion; it does not assert G implies E under the
arbitrary original marker valuation. Nonempty finite player sets include
the one-player case. -/
namespace ATLRabin.Paper.Tests
open Game Separation
private def unitGame : CGS 1 Unit where
  Act _ _ := Unit
  action _ _ := ⟨()⟩
  delta _ _ := ()
theorem definition_without_first_witness :
    ∃ R : Instance 0,R.formula=.top ∧
      let c := Coalition.grand 1
      let η := State.top (k:=1) (A:=Nat)
      let q : Fin 0→State 1 Nat := Fin.elim0
      let V : Schema.Vocabulary R Nat→Unit→Prop := fun _ _=>False
      unitGame.StateSat V (Schema.embed R (Schema.G R c η q)) () ∧
      ¬unitGame.StateSat V (Schema.E R c η q) () := by
  obtain ⟨R,ok⟩:=admits_signed (Dir.top : Dir (Fin 0))
  refine ⟨R,ok,?_,?_⟩
  · apply (Witness.state_reduct unitGame Sum.inl _ _ ()).mpr
    apply (unitGame.sat_AG ..).mpr; intro y _
    apply (unitGame.state_iff ..).mpr
    rw [ok]; exact ⟨fun _=>⟨fun _ _ _=>(),fun _ _ _=>trivial⟩,fun _=>trivial⟩
  · intro e; let L := (Schema.E_iff ..).mp e
    let m : Schema.Pos R:=fun _=>false
    obtain ⟨a,force⟩:= L.positive () (.refl ()) m
    exact force _ (unitGame.fill_realizes _ _ a)
end ATLRabin.Paper.Tests
