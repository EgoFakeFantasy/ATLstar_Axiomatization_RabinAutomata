import ATLRabin.Automata.ResetSeparation

/-! # Effective one-register erasure

For each hypothetical current bit this recursive operation returns an
actual expression *without the bit name*. Both directions use the same
syntax and proof. No external separation theorem is a parameter. -/

namespace ATLRabin.Separation
universe u v
namespace Dir
variable {A : Type u} {X : Type v}

def extra (e : A → X → Prop) (r : X → Bool) : Option A → X → Prop
  | none => fun x => r x = true
  | some k => e k

def sub (f : A → Dir B) : Dir A → Dir B
  | .atom i => f i | .top => .top | .neg a => .neg (sub f a)
  | .and a b => .and (sub f a) (sub f b) | .step a => .step (sub f a)
  | .until a b => .until (sub f a) (sub f b)

theorem denote_sub (next : X → Option X) (e : B → X → Prop) (f : A → Dir B) (a : Dir A) :
    denote next e (a.sub f) = denote next (fun i => denote next e (f i)) a := by
  induction a with
  | atom | top => rfl
  | neg a ih => simp only [sub,denote,ih]
  | and a b ih jh | «until» a b ih jh => simp only [sub,denote,ih,jh]
  | step a ih => simp only [sub,denote,ih]

def hitTerm (cut : Dir A) (a b : Bool → Dir A) (i : Bool) :=
  Dir.until (and (neg cut) (a i)) (b i)

def passTerm (cut : Dir A) (a : Bool → Dir A) (i : Bool) :=
  neg (Dir.until (neg cut) (neg (a i)))

def byNext (force : Dir A) (f : Bool → Dir A) := select force (step (f true)) (step (f false))

def ancTerm (cut force : Dir A) (a b : Bool → Dir A) := Dir.until
  (disj (neg cut) (byNext force (passTerm cut a)))
  (and cut (byNext force (hitTerm cut a b)))

def erase (cut force : Dir A) : Dir (Option A) → Bool → Dir A
  | .atom none,i => test i
  | .atom (some k),_ => .atom k
  | .top,_ => .top
  | .neg a,i => .neg (erase cut force a i)
  | .and a b,i => .and (erase cut force a i) (erase cut force b i)
  | .step a,i =>
    let a' := erase cut force a
    select cut (byNext force a') (.step (a' i))
  | .until a b,i =>
    let a' := erase cut force a
    let b' := erase cut force b
    disj (hitTerm cut a' b' i) (.and (passTerm cut a' i) (ancTerm cut force a' b'))

theorem byNext_correct (next : X → Option X) (e : A → X → Prop) (force : Dir A) (f : Bool → Dir A)
    (bit : X → Bool) (eb : ∀ x, denote next e force x ↔ bit x = true) (x : X) :
    denote next e (byNext force f) x ↔ Step next (denote next e (f (bit x))) x := by
  rw [byNext,denote_select]; cases h : bit x with
  | false => rw [if_neg (fun hf => Bool.noConfusion (h ▸ (eb x).mp hf))]; rfl
  | true => rw [if_pos ((eb x).mpr h)]; rfl

theorem erase_correct (next : X → Option X) (e : A → X → Prop) (cut force : Dir A) (r bit : X → Bool)
    (eb : ∀ x, denote next e force x ↔ bit x = true)
    (rule : ∀ x y, next x = some y → (denote next e cut x → r y=bit x) ∧ (¬denote next e cut x → r y=r x))
    (a : Dir (Option A)) (x : X) :
    denote next (extra e r) a x ↔ denote next e (erase cut force a (r x)) x := by
  let E := denote next e
  let J := denote next (extra e r)
  induction a generalizing x with
  | atom i =>
    cases i with
    | none => change (r x=true) ↔ denote next e (test (r x)) x
              cases r x <;> simp [test,denote,bot]
    | some => exact Iff.rfl
  | top => exact Iff.rfl
  | neg a ih => exact not_congr (ih x)
  | and a b ha hb => exact and_congr (ha x) (hb x)
  | step a ih =>
    change Step next (J a) x ↔ _
    rw [erase,denote_select]
    have matchBit (b : Bool) (same : ∀ y, next x=some y → r y=b) :
        Step next (J a) x ↔ Step next (E (erase cut force a b)) x := by
      apply exists_congr; intro y; apply and_congr_right; intro edge; exact same y edge ▸ ih y
    split
    next isCut => rw [byNext_correct next e force _ bit eb]; exact matchBit _ (fun y edge => (rule x y edge).1 isCut)
    next stable => exact matchBit _ (fun y edge => (rule x y edge).2 stable)
  | «until» a b ha hb =>
    let a' := erase cut force a; let b' := erase cut force b
    let pa (v) := E (a' v); let pb (v) := E (b' v)
    have ea : J a = fun z => pa (r z) z := funext (fun z => propext (ha z))
    have eqb : J b = fun z => pb (r z) z := funext (fun z => propext (hb z))
    have anc : E (ancTerm cut force a' b') = Anchor next (E cut) bit pa pb := by
      change Until next _ _ = Until next _ _
      congr 1
      · funext y; apply propext
        rw [denote_disj,byNext_correct next e force _ bit eb]; rfl
      · funext y; apply propext
        apply and_congr Iff.rfl
        exact byNext_correct next e force _ bit eb y
    change Until next (J a) (J b) x ↔ _
    rw [ea,eqb,erase,denote_disj]
    change _ ↔ Hit next (E cut) pa pb (r x) x ∨ (Pass next (E cut) pa (r x) x ∧ E (ancTerm cut force a' b') x)
    rw [anc]; exact swap_until r rule x

end Dir
end ATLRabin.Separation
