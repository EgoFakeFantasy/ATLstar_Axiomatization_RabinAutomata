import ATLRabin.Semantics.SchemaElimination

/-! # Boundary checks for the signed Rabin rules

An accepting run needs both conditions at the very same index. The GE
conclusion may not contain a fresh label even inside nested strategic or
temporal syntax. The last example is simultaneous matching pennies:
neither player can precommit to the required reply. -/

namespace ATLRabin.Paper.Tests
open Game
private def crossed : Rabin Bool where
  count := 2
  hit i b := if i.val=0 then b=false else b=true
  avoid i b := if i.val=0 then False else b=true

example : ¬crossed.Accepts id (fun _=>true) := by
  rintro ⟨i,hit,avoid⟩
  by_cases e : i.val=0
  · obtain ⟨_,_,yes⟩ := hit 0; simp [crossed,e] at yes
  · exact avoid (fun k=>⟨k,Nat.le_refl _,by simp [crossed,e]⟩)

private def eventuallyA : Rabin Bool where
  count := 1
  hit _ b := b=true
  avoid _ b := b=false

example : eventuallyA.Accepts id (fun j=>decide (0<j)) := by
  apply (eventuallyA.accepts_iff_GF_FG ..).mpr
  exact ⟨⟨0,by decide⟩,fun k=>⟨k+1,by omega,by change decide (0<k+1)=true; simp⟩,
    1,fun j le=>by change ¬decide (0<j)=false; simp; omega⟩

private def alwaysA : Rabin Bool where
  count := 1
  hit _ b := b=true
  avoid _ _ := False
example : alwaysA.Accepts id (fun _=>true) :=
  ⟨⟨0,by decide⟩,fun j=>⟨j,Nat.le_refl _,rfl⟩,fun h=>by obtain ⟨_,_,f⟩ := h 0; exact f⟩

mutual
  def oldState : State k (Sum A B) → Bool
    | .atom (.inl _) | .top => true | .atom (.inr _) => false | .neg a => oldState a
    | .and a b => oldState a && oldState b | .can _ p => oldPath p
  def oldPath : Path k (Sum A B) → Bool
    | .state s => oldState s | .neg p | .next p => oldPath p
    | .and a b | .until a b => oldPath a && oldPath b
end

mutual
  theorem oldState_embed {B : Type} (s : State k A) : oldState (s.rename (Sum.inl (β:=B))) = true := by
    cases s with
    | atom | top => rfl
    | neg a => exact oldState_embed a
    | and a b => exact Bool.and_eq_true_iff.mpr ⟨oldState_embed a,oldState_embed b⟩
    | can _ p => exact oldPath_embed p
  theorem oldPath_embed {B : Type} (p : Path k A) : oldPath (p.rename (Sum.inl (β:=B))) = true := by
    cases p with
    | state s => exact oldState_embed s
    | neg a | next a => exact oldPath_embed a
    | and a b | «until» a b => exact Bool.and_eq_true_iff.mpr ⟨oldPath_embed a,oldPath_embed b⟩
end

private def deepCollision : State 2 (Sum Nat Nat) :=
  .can (Coalition.grand _) (.next (.state (.can (Coalition.empty _) (.until (.state .top) (.state (.atom (.inr 7)))))))
#guard !oldState deepCollision
example : ¬∃ old : State 2 Nat,old.rename Sum.inl = deepCollision := by
  rintro ⟨s,h⟩; have e:= oldState_embed (B:=Nat) s; rw [h] at e; cases e

private def game : CGS 2 Bool where
  Act _ _ := Bool
  action _ _ := ⟨false⟩
  delta x a := x || xor (a 0) (a 1)
private def left : Coalition 2 := fun i=>decide (i.val=0)
private def right : Coalition 2 := fun i=>decide (i.val=1)
private def val (_ : Unit) (x : Bool) : Prop := x=true
private def p : State 2 Unit := .atom ()

example : ¬game.StateSat val (State.P left p) false := by
  rw [game.sat_P]; rintro ⟨c,force⟩
  let b : Bool := c ⟨0,rfl⟩
  have outcome : game.Realizes left.members c false := by
    refine ⟨fun _=>b,?_,?_⟩
    · intro i; have hi : i.val.val=0 := of_decide_eq_true i.property
      have eq : i=⟨0,rfl⟩ := Subtype.ext (Fin.ext hi)
      exact eq ▸ rfl
    · change (false || xor b b)=false; cases b <;> rfl
  exact Bool.noConfusion (force false outcome)

example : ¬game.StateSat val (State.P right p.neg) false := by
  rw [game.sat_P]; rintro ⟨c,force⟩
  let b : Bool := c ⟨1,rfl⟩
  let a : (i : Fin 2)→game.Act false i := fun i=>if i.val=1 then b else !b
  have outcome : game.Realizes right.members c true := by
    refine ⟨a,?_,?_⟩
    · intro i; have hi : i.val.val=1 := of_decide_eq_true i.property
      have eq : i=⟨1,rfl⟩ := Subtype.ext (Fin.ext hi)
      rw [eq]; rfl
    · change (false || xor (!b) b)=true; cases b <;> rfl
  exact force true outcome rfl

example : game.StateSat val (State.P (Coalition.grand 2) p) false := by
  apply (game.sat_P ..).mpr
  let c : game.Move (Coalition.grand 2).members false := fun i=>decide (i.val.val=0)
  refine ⟨c,?_⟩; rintro z ⟨a,agree,step⟩
  have a0 : a 0=true := agree ⟨0,rfl⟩
  have a1 : a 1=false := agree ⟨1,rfl⟩
  change (false || xor (a 0) (a 1))=z at step
  change z=true; rw [a0,a1] at step; exact step.symm

end ATLRabin.Paper.Tests
