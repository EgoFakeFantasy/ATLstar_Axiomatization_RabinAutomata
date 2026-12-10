import ATLRabin.Coalitions.RealSuccessors

import ATLRabin.Semantics.CoalitionStep

/-! # From local truth tables to a concurrent game on the original frame

The `z` equations live only on successor types that actually occur.
Fresh truth labels on a nonrealized Boolean assignment do not buy power.
After refinement the transition relation is equal to the original relation,
not merely bisimilar in the one-step fragment. -/

namespace ATLRabin.OneStep

structure LocalTable (k n : Nat) (B : Type) where
  typ : Fin n → B
  separate : ∀ i j,typ i=typ j → i=j
  z : Mask k → (B→Prop) → Prop
  topRule (c) : z c (fun _=>True)
  botRule (c) : ¬z c (fun _=>False)
  emptyRule (b) : z Mask.bot b ↔ ∀i,b (typ i)
  grandRule (b) : z Mask.top b ↔ ¬z Mask.bot (fun t=>¬b t)
  localRule {c b d} : (∀ i,b (typ i) → d (typ i)) → z c b → z c d
  disjointRule {c d b f} : Mask.Apart c d → z c b → z d f → z (Mask.union c d) (fun t=>b t ∧ f t)

namespace LocalTable
variable {k n : Nat} {B : Type} (T : LocalTable k n B)
def extend (y : Mask n) (t : B) : Prop := ∃j,T.typ j=t ∧ y j
theorem extend_typ (y : Mask n) (i) : T.extend y (T.typ i) ↔ y i := by
  constructor
  · rintro ⟨j,h,hj⟩; exact T.separate j i h ▸ hj
  · intro hi; exact ⟨i,rfl,hi⟩

def effect : Effect k n where
  eff c y := T.z c (T.extend y)
  full c := T.localRule (fun i _=>(T.extend_typ _ i).mpr trivial) (T.topRule c)
  live c hy := T.botRule c (T.localRule (fun i h=>(T.extend_typ _ i).mp h) hy)
  mono h := T.localRule (fun i s=>(T.extend_typ _ i).mpr (h i ((T.extend_typ _ i).mp s)))
  empty y := by
    classical
    rw [T.emptyRule]
    constructor
    · intro h; funext i; apply propext; exact ⟨fun _=>trivial,fun _=>(T.extend_typ y i).mp (h i)⟩
    · rintro rfl i; exact (T.extend_typ _ i).mpr trivial
  grand y := by classical simp [T.grandRule,T.emptyRule,T.extend_typ]
  combine hc hy hz := T.localRule (fun i (h : T.extend _ (T.typ i) ∧ T.extend _ (T.typ i))=>
    (T.extend_typ _ i).mpr ⟨(T.extend_typ _ i).mp h.1,(T.extend_typ _ i).mp h.2⟩) (T.disjointRule hc hy hz)

theorem abstract_iff (c) (b : B→Prop) : T.effect.eff c (fun j=>b (T.typ j)) ↔ T.z c b :=
  ⟨T.localRule (fun j h=>(T.extend_typ _ j).mp h),T.localRule (fun j h=>(T.extend_typ _ j).mpr h)⟩
end LocalTable

structure TypedFrame (k : Nat) (X B : Type) where
  owner : Fin k
  size : X→Nat
  arity : X→Nat
  menu (x) : LocalTable k (size x) B
  color (x) : Effect.Refinement (arity x) (size x)
  next (x) : Fin (arity x)→X

namespace TypedFrame
variable {k : Nat} {X B : Type} (F : TypedFrame k X B)
noncomputable def game : CGS k X where
  Act x := (F.menu x).effect.RefAct (F.color x) F.owner
  action x i := ⟨((F.menu x).effect.defaultAct i,fun _=>(F.color x).fallback)⟩
  delta x a := F.next x ((F.menu x).effect.actualResult (F.color x) F.owner a)

theorem has_finite_actions : F.game.FiniteActions := fun x i=>(F.menu x).effect.finite_refAct (F.color x) F.owner i

theorem same_edges (x z : X) : F.game.Step x z ↔ ∃ j,F.next x j=z := by
  constructor
  · rintro ⟨a,h⟩; exact ⟨_,h⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := (F.menu x).effect.actual_onto (F.color x) F.owner j
    exact ⟨a,congrArg (F.next x) ha⟩

/-- Including all full infinite paths, not selected/bundled paths. -/
theorem same_paths (w : Game.Stream X) : F.game.PathLegal w ↔ ∀ i,∃ j,F.next (w i) j=w (i+1) := by
  constructor <;> intro h i
  · exact (F.same_edges ..).mp (h i)
  · exact (F.same_edges ..).mpr (h i)

theorem force_profile (c : Mask k) (P : X→Prop) (x : X) : F.game.Can c (fun w=>P (w 1)) x ↔
    ∃ a : (i : Fin k) → F.game.Act x i,∀ b,(∀i,c i → b i=a i) → P (F.game.delta x b) := by
  classical
  rw [F.game.next_iff]
  constructor
  · rintro ⟨a,h⟩; refine ⟨F.game.fill c x a,?_⟩; intro b hb
    apply h _; refine ⟨b,?_,rfl⟩
    intro ⟨i,hi⟩; simpa [CGS.fill,hi] using hb i hi
  · rintro ⟨a,h⟩; refine ⟨fun i=>a i.val,?_⟩
    rintro z ⟨b,hb,rfl⟩; exact h b (fun i hi=>hb ⟨i,hi⟩)

theorem realizes_table (x : X) (c : Mask k) (b : B→Prop) (P : X→Prop)
    (truth : ∀ j,P (F.next x j) ↔ b ((F.menu x).typ ((F.color x).typeOf j))) :
    F.game.Can c (fun w=>P (w 1)) x ↔ (F.menu x).z c b := by
  rw [F.force_profile,←(F.menu x).abstract_iff,(F.menu x).effect.actual_represents (F.color x) F.owner]
  constructor <;> rintro ⟨a,win⟩ <;> refine ⟨a,?_⟩ <;> intro g extn
  · exact (truth _).mp (win g extn)
  · exact (truth _).mpr (win g extn)
end TypedFrame
end ATLRabin.OneStep
