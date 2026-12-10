import ATLRabin.LTL.LinearCertificates

/-! # Native certificate guards (§3.8)

Each Y operand gets a false-initialised previous-value register. A
non-strict since is expanded into its current-right or current-left
and strict-since register form; the strict register records the
*previous* inclusive-since value. Register names and old letters
are disjoint constructors. Only temporal subformulas obtain registers. -/

namespace ATLRabin.Separation
namespace Guard
open Dir
universe u
variable {A : Type u}
abbrev Alphabet (A : Type u) := Sum A (Dir A)

def source : Dir A → Dir A | .step a => a | f => f
def regs : Dir A → List (Dir A)
  | .atom _ | .top => []
  | .neg a => regs a
  | .and a b => regs a ++ regs b
  | .step a => .step a :: regs a
  | .until a b => .until a b :: (regs a ++ regs b)

def tag (d : Dir A) : Dir (Alphabet A) := .atom (.inr d)
def star : Dir A → Dir (Alphabet A)
  | .atom a => .atom (.inl a) | .top => .top
  | .neg a => .neg (star a) | .and a b => .and (star a) (star b)
  | .step a => tag (.step a)
  | .until a b => Dir.disj (star b) (.and (star a) (tag (.until a b)))

def Ready (L : List (Dir A)) (g : Dir A) := ∀ t,t ∈ regs g → t ∈ L
def Closed (L : List (Dir A)) := ∀ t,t ∈ L → Ready L (source t)

theorem closed_regs (f : Dir A) : Closed (regs f) := by
  induction f with
  | atom | top => intro _ h; cases h
  | neg a ih => exact ih
  | and a b ia ib =>
    intro t h z hz; rcases List.mem_append.mp h with ha|hb
    · exact List.mem_append_left _ (ia t ha z hz)
    · exact List.mem_append_right _ (ib t hb z hz)
  | step a ih =>
    intro t h z hz; rcases List.mem_cons.mp h with rfl|ha
    · exact List.mem_cons_of_mem _ hz
    · exact List.mem_cons_of_mem _ (ih _ ha z hz)
  | «until» a b ia ib =>
    intro t h z hz; rcases List.mem_cons.mp h with rfl|h
    · exact hz
    · apply List.mem_cons_of_mem; rcases List.mem_append.mp h with ha|hb
      · exact List.mem_append_left _ (ia _ ha z hz)
      · exact List.mem_append_right _ (ib _ hb z hz)

def AndList : List (Dir A) → Dir A | [] => .top | x::xs => .and x (AndList xs)
def equivF (p q : Dir A) := Dir.and (Dir.imp p q) (Dir.imp q p)
def constraints (L : List (Dir A)) : Dir (Alphabet A) := .and
  (AndList (L.map (fun f => .neg (tag f))))
  (allTime (AndList (L.map (fun f => equivF (.step (tag f)) (star (source f))))))

def old (w : Val (Alphabet A)) (i : A) := w (.inl i)
def faithful (L : List (Dir A)) (e : Val (Alphabet A)) (n : Nat) :=
  ∀ t,t ∈ L → (e (.inr t) n ↔ Step previous (Past (old e) (source t)) n)

theorem star_correct {L} (w : Val (Alphabet A)) {n} (law : faithful L w n) (f : Dir A)
    (ready : Ready L f) : Fut w (star f) n ↔ Past (old w) f n := by
  induction f with
  | atom | top => rfl
  | neg a ih => exact not_congr (ih ready)
  | and a b ia ib => exact and_congr (ia (fun z hz => ready z (List.mem_append_left _ hz)))
                                     (ib (fun z hz => ready z (List.mem_append_right _ hz)))
  | step a _ => exact law _ (ready _ (.head _))
  | «until» a b ia ib =>
    have ha := ia (fun z hz => ready z (List.mem_cons_of_mem _ (List.mem_append_left _ hz)))
    have hb := ib (fun z hz => ready z (List.mem_cons_of_mem _ (List.mem_append_right _ hz)))
    have ht := law _ (ready _ (.head _))
    change denote future w (Dir.disj _ _) n ↔ Until previous _ _ n
    rw [denote_disj,until_unroll]; exact or_congr hb (and_congr ha ht)

theorem andList_iff (w : Val A) (xs : List (Dir A)) (n : Nat) :
    Fut w (AndList xs) n ↔ ∀ f, f ∈ xs → Fut w f n := by
  induction xs with
  | nil => simp [AndList,denote]
  | cons x xs ih =>
    change (_ ∧ Fut w (AndList xs) n) ↔ _; rw [ih]; simp

theorem equivF_iff (w : Val A) (a b : Dir A) (n : Nat) : Fut w (equivF a b) n ↔ (Fut w a n ↔ Fut w b n) := by
  change (Fut w (Dir.imp a b) n ∧ Fut w (Dir.imp b a) n) ↔ _
  rw [imp_correct,imp_correct]; grind

theorem constraints_iff (w : Val (Alphabet A)) (L : List (Dir A)) :
    Fut w (constraints L) 0 ↔
      (∀ t, t ∈ L → ¬w (.inr t) 0) ∧
      (∀ n t, t ∈ L → (w (.inr t) (n+1) ↔ Fut w (star (source t)) n)) := by
  change (Fut w (AndList _) 0 ∧ Fut w (allTime _) 0) ↔ _
  rw [andList_iff,allTime_future]
  constructor
  · rintro ⟨base,rec⟩; constructor
    · intro t mem; exact base _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
    · intro n t mem
      have law := (andList_iff w _ n).mp (rec n (Nat.zero_le n)) _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
      exact (step_fut _ n).symm.trans ((equivF_iff w _ _ n).mp law)
  · rintro ⟨base,rec⟩; constructor
    · intro f mem; obtain ⟨t,tm,rfl⟩ := List.mem_map.mp mem; exact base t tm
    · intro n _; apply (andList_iff ..).mpr; intro f mem; obtain ⟨t,tm,rfl⟩ := List.mem_map.mp mem
      exact (equivF_iff ..).mpr ((step_fut _ n).trans (rec n t tm))

theorem run_unique {L : List (Dir A)} (closure : Closed L) (w : Val (Alphabet A))
    (ok : Fut w (constraints L) 0) (n : Nat) : faithful L w n := by
  obtain ⟨base,step⟩ := (constraints_iff w L).mp ok
  induction n with
  | zero => intro t mem; exact iff_of_false (base _ mem) (step_base _)
  | succ n ih =>
    intro t mem
    exact (step n t mem).trans ((star_correct w ih (source t) (closure t mem)).trans (step_succ _ n).symm)

def extend (e : Val A) : Val (Alphabet A)
  | .inl i => e i
  | .inr f => Step previous (Past e (source f))

theorem extension_satisfies (L : List (Dir A)) (e : Val A) : Fut (extend e) (constraints L) 0 := by
  apply (constraints_iff ..).mpr
  exact ⟨fun _ _ => step_base _, fun n t _ => (step_succ _ n).trans
    (star_correct (extend e) (L:=regs (source t)) (fun _ _ => Iff.rfl) (source t) (fun _ h=>h)).symm⟩

end Guard
end ATLRabin.Separation
