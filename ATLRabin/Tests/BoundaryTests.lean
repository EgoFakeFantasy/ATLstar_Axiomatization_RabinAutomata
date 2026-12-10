import ATLRabin.Games.PositionalDetermination

import ATLRabin.LTL.LinearSound

/-! # Statement and regression checks

These tests distinguish a Boolean propositional certificate from a temporal
validity oracle, and a Rabin pair from a parity or Büchi-only substitute. -/

namespace ATLRabin.Tests
open Game
open Linear

#guard (F.imp (.next (.atom 0)) (.next (.atom 0))).check
#guard !(F.next (.atom 0)).check
#guard !(F.imp (.atom 0) (.next (.atom 0))).check

private def zeroPairs : Rabin Bool where
  count := 0
  hit i := Fin.elim0 i
  avoid i := Fin.elim0 i

example (w : Stream Bool) : ¬zeroPairs.Accepts id w := by
  rintro ⟨i,_⟩; exact Fin.elim0 i

private def eventualTrue : Rabin Bool where
  count := 1
  hit _ := fun _ => True
  avoid _ := fun b => b = false

example : eventualTrue.Accepts id (fun _ => true) := by
  refine (eventualTrue.accepts_iff_GF_FG id _).mpr ⟨⟨0,by decide⟩, fun k => ⟨k,Nat.le_refl _,trivial⟩,
    0,fun _ _ e => Bool.noConfusion e⟩

example : ¬eventualTrue.Accepts id (fun _ => false) := by
  intro h
  obtain ⟨_,_,k,tail⟩ := (eventualTrue.accepts_iff_GF_FG id _).mp h
  exact tail k (Nat.le_refl _) rfl

/-- Arbitrarily many legal moves from every vertex: the statement does not
require finite worlds, finite actions, a bound on delay or memoryless play
from the losing side. -/
private def unbounded : Arena Nat where
  dom _ := True
  turn _ := true
  step _ _ := True
  serial _ _ := ⟨0,trivial,trivial⟩

example : ∃ move : Nat → Nat, unbounded.Legal true (fun _ => move) ∧
    ∀ x, unbounded.Wins true (eventualTrue.objective (fun _ => true)) x →
      unbounded.Secures true (eventualTrue.objective (fun _ => true)) x (fun _ => move) := by
  obtain ⟨f,leg,sec⟩ :=
    (eventualTrue.positional_determinacy (fun _ => true) unbounded [true] (by simp)).2
  exact ⟨f,leg,fun x => sec x trivial⟩

end ATLRabin.Tests
