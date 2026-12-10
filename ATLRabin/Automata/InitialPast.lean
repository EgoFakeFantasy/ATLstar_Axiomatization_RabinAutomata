import ATLRabin.Automata.ResetCompiler

/-! # Initial elimination of arbitrary finite past registers

`pastErase` removes a named pure-past predicate from a future temporal
formula **at time zero**. Subsequent occurrences still have their full
time-dependent meaning. The calculation never introduces a fresh symbol
into the resulting future-only formula. -/

namespace ATLRabin.Separation
namespace Dir
universe u
variable {A B : Type u}

abbrev Val (A : Type u) := A → Nat → Prop
def future (n : Nat) : Option Nat := some (n+1)
def previous : Nat → Option Nat | 0 => none | n+1 => some n
abbrev Fut (e : Val A) := denote future e
abbrev Past (e : Val A) := denote previous e
def consVal (p : Nat → Prop) (e : Val A) : Val (Option A) | none => p | some a => e a

def ren (f : A → B) (t : Dir A) : Dir B := t.sub (fun i => atom (f i))
theorem denote_ren (next : Nat → Option Nat) (e : Val B) (f : A → B) (t : Dir A) :
    denote next e (ren f t) = denote next (fun i => e (f i)) t := denote_sub .. 

theorem valuation_congr {next : Nat → Option Nat} {e e' : Val A} (h : ∀ a n, e a n ↔ e' a n) (t : Dir A) :
    denote next e t = denote next e' t := by
  have eq : e = e' := funext (fun a => funext (fun n => propext (h a n)))
  rw [eq]

theorem until_unroll {X} {n : X → Option X} {a b : X → Prop} {x : X} :
    Until n a b x ↔ b x ∨ (a x ∧ Step n (Until n a b) x) := by
  constructor
  · intro h; cases h with | stop h => exact .inl h | more p eq h => exact .inr ⟨p,_,eq,h⟩
  · rintro (b|⟨p,_,eq,h⟩); exact .stop b; exact .more p eq h

@[simp] theorem step_fut (p : Nat → Prop) (n : Nat) : Step future p n ↔ p (n+1) := by
  constructor
  · rintro ⟨y,eq,h⟩; exact (Option.some.inj eq) ▸ h
  · exact fun h => ⟨_,rfl,h⟩

@[simp] theorem step_base (p : Nat → Prop) : ¬Step previous p 0 := by rintro ⟨_,h,_⟩; cases h
@[simp] theorem step_succ (p : Nat → Prop) (n : Nat) : Step previous p (n+1) ↔ p n := by
  constructor
  · rintro ⟨y,eq,h⟩; exact (Option.some.inj eq) ▸ h
  · exact fun h => ⟨_,rfl,h⟩

/-- Eliminate a past source whose next value is overwritten by a fresh
input signal or carried unchanged; `init` specifies its actual initial bit. -/
def initial (cut force init : Dir A) (q : Dir (Option A)) : Dir A :=
  select init (erase cut force q true) (erase cut force q false)

theorem initial_correct (e : Val A) (cut force init : Dir A) (q : Dir (Option A)) (r : Nat → Prop)
    (base : Fut e init 0 ↔ r 0)
    (update : ∀ n, (Fut e cut n → (r (n+1) ↔ Fut e force n)) ∧ (¬Fut e cut n → (r (n+1) ↔ r n))) :
    Fut (consVal r e) q 0 ↔ Fut e (initial cut force init q) 0 := by
  classical
  let bit (n : Nat) := decide (r n)
  let value (n : Nat) := decide (Fut e force n)
  have ee : extra e bit = consVal r e := by
    funext i n; cases i <;> simp [extra,consVal,bit]
  have tr := erase_correct future e cut force bit value (by simp [value])
    (fun n y edge => by
      obtain rfl := Option.some.inj edge
      exact ⟨fun h => by simp [bit,value,propext ((update n).1 h)],
        fun h => by simp [bit,propext ((update n).2 h)]⟩) q 0
  rw [ee] at tr
  change denote future (consVal r e) q 0 ↔ denote future e (initial cut force init q) 0
  rw [initial,denote_select]; by_cases z : r 0
  · rw [if_pos (base.mpr z)]; simpa [bit,z] using tr
  · rw [if_neg (fun p => z (base.mp p))]; simpa [bit,z] using tr

/-- Insert new parameters below the distinguished register. -/
def beneath (f : A → B) : Option A → Option B | none => none | some x => some (f x)
def plug (d : Dir B) (f : A → B) (q : Dir (Option A)) : Dir B :=
  q.sub (fun | none => d | some i => atom (f i))

theorem plug_correct (next : Nat → Option Nat) (e : Val B) (d : Dir B) (f : A → B) (q : Dir (Option A)) :
    denote next e (plug d f q) = denote next (consVal (denote next e d) (fun i=>e (f i))) q := by
  rw [plug,denote_sub]; apply valuation_congr; intro a n; cases a <;> rfl

theorem beneath_correct (next : Nat → Option Nat) (e : Val B) (r : Nat → Prop) (f : A → B) (q : Dir (Option A)) :
    denote next (consVal r e) (ren (beneath f) q) = denote next (consVal r (fun i=>e (f i))) q := by
  rw [denote_ren]; apply valuation_congr; intro a n; cases a <;> rfl

def add1 {B : Type u} (i : B) : Option B := some i
def add2 {B : Type u} (i : B) : Option (Option B) := some (some i)
def head {B : Type u} : Dir (Option B) := atom none
def second {B : Type u} : Dir (Option (Option B)) := atom (some none)

def pastErase (a : Dir A) {B : Type u} (names : A → B) (q : Dir (Option B)) : Dir B :=
  match a with
  | .atom i => plug (.atom (names i)) id q
  | .top => plug .top id q
  | .neg a => pastErase a names (plug (.neg head) add1 q)
  | .and a b => pastErase a names (pastErase b (add1 ∘ names) (plug (.and second head) add2 q))
  | .step a => pastErase a names (initial .top head bot (ren (beneath add1) q))
  | .until a b =>
    let cut := disj (.step head) (.neg (.step second))
    let erased := initial cut (.step head) head (ren (beneath add2) q)
    pastErase a names (pastErase b (add1 ∘ names) erased)

theorem pastErase_correct (a : Dir A) {B : Type u} (names : A → B) (q : Dir (Option B)) (e : Val B) :
    Fut e (pastErase a names q) 0 ↔ Fut (consVal (Past (fun i => e (names i)) a) e) q 0 := by
  induction a generalizing B with
  | atom i => exact Iff.of_eq (congrFun (plug_correct future e (.atom (names i)) id q) 0)
  | top => exact Iff.of_eq (congrFun (plug_correct future e .top id q) 0)
  | neg a ih =>
    rw [pastErase,ih]
    exact Iff.of_eq (congrFun (plug_correct future _ (.neg head) add1 q) 0)
  | and a b ia ib =>
    rw [pastErase,ia,ib]
    exact Iff.of_eq (congrFun (plug_correct future _ (.and second head) add2 q) 0)
  | step a ih =>
    rw [pastErase,ih]
    let ea := consVal (Past (fun i => e (names i)) a) e
    let r := Past (fun i => e (names i)) (.step a)
    have h := initial_correct ea .top head bot (ren (beneath add1) q) r
      (by change (¬True) ↔ Step previous _ 0; simp)
      (fun n => ⟨fun _ => step_succ _ n,fun h => (h trivial).elim⟩)
    exact h.symm.trans (Iff.of_eq (congrFun (beneath_correct future ea r add1 q) 0))
  | «until» a b ia ib =>
    rw [pastErase,ia,ib]
    let va := Past (fun i => e (names i)) a
    let vb := Past (fun i => e (names i)) b
    let r := Past (fun i => e (names i)) (.until a b)
    let es := consVal vb (consVal va e)
    let cut : Dir (Option (Option B)) := disj (.step head) (.neg (.step second))
    have base : Fut es head 0 ↔ r 0 := by
      change vb 0 ↔ Until previous va vb 0
      rw [until_unroll]; simp
    have update (n) : (Fut es cut n → (r (n+1) ↔ Fut es (.step head) n)) ∧
        (¬Fut es cut n → (r (n+1) ↔ r n)) := by
      have eq : r (n+1) ↔ vb (n+1) ∨ (va (n+1) ∧ r n) := by
        change Until previous va vb (n+1) ↔ _; rw [until_unroll,step_succ]; rfl
      have cu : Fut es cut n ↔ vb (n+1) ∨ ¬va (n+1) := by
        change denote future es (disj _ _) n ↔ _
        rw [denote_disj]; change Step future vb n ∨ ¬Step future va n ↔ _; simp
      change (_ → (r (n+1) ↔ Step future vb n)) ∧ _
      rw [eq,step_fut,cu]; grind
    have h := initial_correct es cut (.step head) head (ren (beneath add2) q) r base update
    exact h.symm.trans (Iff.of_eq (congrFun (beneath_correct future es r add2 q) 0))

end Dir
end ATLRabin.Separation
