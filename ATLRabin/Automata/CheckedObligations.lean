import ATLRabin.Automata.RegisterGuards

/-! # The finite judgement Dζ → ζ* of the manuscript

`Guard.finite_certificate_iff` is an iff over all words, not a semantic
assumption used as an inference rule. On the right is a finite proof
accepted by the concrete Lean function `Linear.Tree.conclusion`.
The finite renaming is injective on the actual formula vocabulary. -/

namespace ATLRabin.Separation
namespace Dir
universe u
variable {A : Type}

def atoms : Dir A → List A
  | .atom i => [i] | .top => [] | .neg a | .step a => atoms a
  | .and a b | .until a b => atoms a ++ atoms b

theorem agree_on {T : Type} (next : T → Option T) (e d : A → T → Prop) (f : Dir A)
    (agree : ∀ a, a ∈ f.atoms → e a = d a) : denote next e f = denote next d f := by
  induction f with
  | atom i => exact agree i (.head _)
  | top => rfl
  | neg a ih | step a ih => simp only [denote,ih agree]
  | and a b ha hb | «until» a b ha hb =>
    simp only [denote,ha (fun i hi => agree i (List.mem_append_left _ hi)),hb (fun i hi => agree i (List.mem_append_right _ hi))]

def numbered [DecidableEq A] (d : Dir A) : Linear.F := Linear.F.ofDir (d.ren (fun a => d.atoms.idxOf a))

theorem index_separates [DecidableEq A] (s : List A) {a b : A} (ha : a ∈ s) (hb : b ∈ s)
    (eq : s.idxOf a = s.idxOf b) : a = b := by
  have h := List.getElem_idxOf (x:=a) (xs:=s) (List.idxOf_lt_length_of_mem ha)
  have g := List.getElem_idxOf (x:=b) (xs:=s) (List.idxOf_lt_length_of_mem hb)
  exact h.symm.trans (by simp [eq])

theorem numbered_certificate [DecidableEq A] (d : Dir A) :
    (∀ e : Val A, Fut e d 0) ↔ ∃ t : Linear.Tree, t.conclusion=some d.numbered := by
  rw [Linear.Tree.finite_certificate]
  constructor
  · intro all w; apply (Linear.F.holds_ofDir ..).mpr
    change denote future _ (ren _ d) 0; rw [denote_ren]; exact all _
  · intro all e
    let w : Linear.Word := fun n k => ∃ a, a ∈ d.atoms ∧ d.atoms.idxOf a=k ∧ e a n
    have h := (Linear.F.holds_ofDir ..).mp (all w)
    change denote future _ (ren _ d) 0 at h; rw [denote_ren] at h
    have eq : denote future (fun a n => w n (d.atoms.idxOf a)) d = denote future e d := by
      apply agree_on; intro a ha; funext n; apply propext; constructor
      · rintro ⟨b,hb,same,ok⟩; exact index_separates d.atoms hb ha same ▸ ok
      · exact fun ok => ⟨a,ha,rfl,ok⟩
    exact (Iff.of_eq (congrFun eq 0)).mp h
end Dir

namespace Guard
open Dir
universe u
variable {A : Type}

def registry (z : Dir (Dir A)) := z.atoms.flatMap regs
def obligation (z : Dir (Dir A)) := Dir.imp (constraints (registry z)) (z.sub star)
def Valid (z : Dir (Dir A)) := ∀ old : Val A, Fut (Past old) z 0

theorem registry_ready (z : Dir (Dir A)) {t} (inZ : t ∈ z.atoms) : Ready (registry z) t :=
  fun _ m => List.mem_flatMap.mpr ⟨t,inZ,m⟩

theorem registry_closed (z : Dir (Dir A)) : Closed (registry z) := by
  intro reg mem f dep; obtain ⟨t,inZ,inT⟩ := List.mem_flatMap.mp mem
  exact (registry_ready z inZ) f (closed_regs t reg inT f dep)

theorem guarded_word (z : Dir (Dir A)) (w : Val (Alphabet A)) (ok : Fut w (constraints (registry z)) 0) :
    Fut w (z.sub star) = Fut (Past (old w)) z := by
  change denote future w (z.sub star) = _
  rw [denote_sub]; apply agree_on; intro t inside; funext n
  exact propext (star_correct w (run_unique (registry_closed z) w ok n) t (registry_ready z inside))

theorem obligation_iff (z : Dir (Dir A)) :
    Valid z ↔ ∀ w : Val (Alphabet A), Fut w (obligation z) 0 := by
  constructor
  · intro valid w; apply (imp_correct ..).mpr; intro ok
    rw [guarded_word z w ok]; exact valid (old w)
  · intro valid e
    have ok := extension_satisfies (registry z) e
    have h := (imp_correct ..).mp (valid (extend e)) ok
    rw [guarded_word z _ ok] at h; exact h

theorem finite_certificate_iff [DecidableEq A] (z : Dir (Dir A)) :
    Valid z ↔ ∃ t : Linear.Tree, t.conclusion = some (obligation z).numbered :=
  (obligation_iff z).trans (numbered_certificate _)

end Guard
end ATLRabin.Separation
