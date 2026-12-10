import Std

/-! # Swapping a temporal modality with one reset register

This module proves a directional lemma usable both towards the future and
towards the past. The transition may terminate (the beginning of time).
The temporal operator is strong until: an eventual stop is required.
`swap_until` is valid even on infinite segments with no reset. -/

namespace ATLRabin.Separation
universe u v

inductive Until {X : Type u} (next : X → Option X) (a b : X → Prop) : X → Prop
  | stop {x} : b x → Until next a b x
  | more {x y} : a x → next x = some y → Until next a b y → Until next a b x

def Step {X : Type u} (next : X → Option X) (p : X → Prop) (x : X) :=
  ∃ y, next x = some y ∧ p y

section
variable {X : Type u} (next : X → Option X) (cut : X → Prop) (force : X → Bool)
  (a b : Bool → X → Prop)

def Hit (v : Bool) := Until next (fun x => ¬cut x ∧ a v x) (b v)
def Pass (v : Bool) (x : X) := ¬Until next (fun y => ¬cut y) (fun y => ¬a v y) x

/-- A successful later segment is reached through zero or more resets;
the register value just after each reset is selected at that boundary. -/
def Anchor := Until next
  (fun x => ¬cut x ∨ Step next (Pass next cut a (force x)) x)
  (fun x => cut x ∧ Step next (Hit next cut a b (force x)) x)

variable {next cut force a b}
theorem pass_here {v x} (p : Pass next cut a v x) : a v x := by
  apply Classical.byContradiction; intro no; exact p (.stop no)

theorem pass_next {v x y} (p : Pass next cut a v x) (nc : ¬cut x) (eq : next x = some y) :
    Pass next cut a v y := fun fail => p (.more nc eq fail)

theorem pass_cut {v x} (h : a v x) (c : cut x) : Pass next cut a v x := by
  intro fail; cases fail with
  | stop no => exact no h
  | more nc _ _ => exact nc c

theorem pass_prepend {v x y} (h : a v x) (eq : next x = some y) (p : Pass next cut a v y) :
    Pass next cut a v x := by
  intro fail; cases fail with
  | stop no => exact no h
  | more _ eq' tail => obtain rfl := Option.some.inj (eq.symm.trans eq'); exact p tail

variable (r : X → Bool)
  (rule : ∀ x y, next x = some y → (cut x → r y=force x) ∧ (¬cut x → r y=r x))

include rule

theorem hit_sound {x v} (h : Hit next cut a b v x) (initial : r x = v) :
    Until next (fun z => a (r z) z) (fun z => b (r z) z) x := by
  induction h with
  | stop t => exact .stop (initial ▸ t)
  | @more x y guard eq _ ih =>
    exact .more (initial ▸ guard.2) eq (ih (((rule x y eq).2 guard.1).trans initial))

theorem anchor_sound {x} (hit : Anchor next cut force a b x) :
    Pass next cut a (r x) x → Until next (fun z => a (r z) z) (fun z => b (r z) z) x := by
  induction hit with
  | @stop x goal =>
    rintro pass
    obtain ⟨cutx,y,eq,within⟩ := goal
    exact .more (pass_here pass) eq (hit_sound r rule within ((rule x y eq).1 cutx))
  | @more x y keep eq _ ih =>
    intro pass
    refine .more (pass_here pass) eq (ih ?_)
    by_cases c : cut x
    · obtain ⟨z,nz,safe⟩ := keep.resolve_left (fun nc => nc c)
      obtain rfl := Option.some.inj (eq.symm.trans nz)
      exact (rule x _ eq).1 c ▸ safe
    · exact (rule x y eq).2 c ▸ pass_next pass c eq

theorem swap_until (x : X) :
    Until next (fun z => a (r z) z) (fun z => b (r z) z) x ↔
      Hit next cut a b (r x) x ∨ (Pass next cut a (r x) x ∧ Anchor next cut force a b x) := by
  constructor
  · intro accept
    induction accept with
    | stop h => exact Or.inl (.stop h)
    | @more x y guard eq _ ih =>
      by_cases c : cut x
      · apply Or.inr; refine ⟨pass_cut guard c,?_⟩
        rcases ih with h|⟨p,t⟩
        · exact .stop ⟨c,y,eq,(rule x y eq).1 c ▸ h⟩
        · exact .more (Or.inr ⟨y,eq,(rule x y eq).1 c ▸ p⟩) eq t
      · have e := (rule x y eq).2 c
        rcases ih with h|⟨p,t⟩
        · exact Or.inl (.more ⟨c,guard⟩ eq (e ▸ h))
        · exact Or.inr ⟨pass_prepend guard eq (e ▸ p),.more (Or.inl c) eq t⟩
  · rintro (h|⟨p,t⟩)
    · exact hit_sound r rule h rfl
    · exact anchor_sound r rule t p
end

inductive Dir (A : Type u) where
  | atom : A → Dir A
  | top : Dir A
  | neg : Dir A → Dir A
  | and : Dir A → Dir A → Dir A
  | step : Dir A → Dir A
  | until : Dir A → Dir A → Dir A
deriving DecidableEq, Repr

namespace Dir
variable {A : Type u} {B : Type v} {X : Type v}
def bot : Dir A := .neg .top
def disj (a b : Dir A) : Dir A := .neg (.and (.neg a) (.neg b))
def imp (a b : Dir A) : Dir A := disj (.neg a) b
def select (cond yes no : Dir A) : Dir A := disj (.and cond yes) (.and (.neg cond) no)
def test (v : Bool) : Dir A := if v then .top else bot

def denote (next : X → Option X) (v : A → X → Prop) : Dir A → X → Prop
  | .atom i => v i
  | .top => fun _ => True
  | .neg f => fun x => ¬denote next v f x
  | .and f g => fun x => denote next v f x ∧ denote next v g x
  | .step f => Step next (denote next v f)
  | .until f g => Until next (denote next v f) (denote next v g)

@[simp] theorem denote_disj (next : X → Option X) (v : A → X → Prop) (a b : Dir A) (x : X) :
    denote next v (disj a b) x ↔ denote next v a x ∨ denote next v b x := by
  change ¬ (¬_ ∧ ¬_) ↔ _; grind

@[simp] theorem denote_select (next : X → Option X) (v : A → X → Prop) (c a b : Dir A) (x : X) :
    denote next v (select c a b) x ↔ @ite Prop (denote next v c x) (Classical.propDecidable _) (denote next v a x) (denote next v b x) := by
  classical
  simp only [select,denote_disj]; change (_ ∧ _) ∨ ((¬_) ∧ _) ↔ _
  split <;> grind

end Dir
end ATLRabin.Separation
