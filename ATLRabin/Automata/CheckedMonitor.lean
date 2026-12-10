import ATLRabin.Automata.FiniteMonitors

/-! # A certified monitor package for an arbitrary strategic template

Mode names have their own syntactic summand; they cannot collide with
earlier world parameters. `kappa_correct` checks the mark at n+1 for
the mode just after reading position n. `package` assembles the four
facts actually consumed downstream, for both signs via `package_signed`.
-/

namespace ATLRabin.Separation.Monitor
open Dir Game
variable {A : Type} [DecidableEq A]

def descriptor (L : List (Dir A)) (m : Mode L) : Dir A :=
  Guard.AndList ((List.finRange L.length).map (fun j => if m j then L[j] else .neg L[j]))

omit [DecidableEq A] in
theorem past_andList (e : Val A) (xs : List (Dir A)) (n : Nat) :
    Past e (Guard.AndList xs) n ↔ ∀ d, d ∈ xs → Past e d n := by
  induction xs with
  | nil => simp [Guard.AndList,denote]
  | cons x xs ih => change (_ ∧ Past e (Guard.AndList xs) n) ↔ _; rw [ih]; simp

theorem descriptor_correct (ds : List (Dir A)) (m : Mode (covers ds)) (w : Game.Stream (A→Bool)) (n : Nat) :
    Past (atomVal w) (descriptor (covers ds) m) n ↔ run (covers ds) w n = m := by
  rw [descriptor,past_andList]
  constructor
  · intro h; funext j
    have hj := h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    have good := coordinate_correct ds w n j
    cases b : m j <;> simp only [b,Bool.false_eq_true,↓reduceIte,denote] at hj
    · cases e : run (covers ds) w n j with
      | false => rfl
      | true => exact (hj (good.mp e)).elim
    · exact good.mpr hj
  · intro same f mem; obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    have good := coordinate_correct ds w n j
    rw [same] at good
    cases b : m j <;> simp [b] at good ⊢
    · exact good
    · exact good

instance modeDecEq (L : List (Dir A)) : DecidableEq (Mode L) := fun a b =>
  if h : ∀ i,a i=b i then isTrue (funext h) else isFalse (fun e => h (fun i => congrFun e i))

abbrev Marked (f : Dir A) := Sum A (Mode (closure f.pairs))
def rows (f : Dir A) : List (Dir (Marked f) × Marked f) :=
  (vectors (closure f.pairs).length).map (fun m => (ren Sum.inl (descriptor (closure f.pairs) m),Sum.inr m))
def kappa (f : Dir A) : Dir (Marked f) := Guard.compatibilityAll (rows f)

def merge (f : Dir A) (old : Val A) (mark : Mode (closure f.pairs) → Nat → Prop) : Val (Marked f)
  | .inl i => old i | .inr m => mark m

theorem kappa_correct (f : Dir A) (w : Game.Stream (A→Bool)) (q : Mode (closure f.pairs) → Nat → Prop) :
    Fut (merge f (atomVal w) q) (kappa f) 0 ↔ ∀ n,q (run (closure f.pairs) w n) (n+1) := by
  rw [kappa,Guard.compatibilityAll_iff]
  constructor
  · intro all n
    let m := run (closure f.pairs) w n
    let r : Dir (Marked f) × Marked f := (ren Sum.inl (descriptor (closure f.pairs) m),Sum.inr m)
    have inside : r ∈ rows f := List.mem_map.mpr ⟨m,vectors_full _,rfl⟩
    apply all r inside n
    change denote previous _ (ren Sum.inl _) n
    rw [denote_ren]; exact (descriptor_correct (tests f.pairs) m w n).mpr rfl
  · intro h r member n hist
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp member
    change denote previous _ (ren Sum.inl _) n at hist
    rw [denote_ren] at hist
    change q m (n+1); rw [←(descriptor_correct (tests f.pairs) m w n).mp hist]; exact h n

structure Checked (f : Dir A) : Prop where
  recognizes : ∀ w,(machine f.pairs).Accepts id (run (closure f.pairs) w) ↔ Fut (atomVal w) f 0
  compatibility : ∀ w q,Fut (merge f (atomVal w) q) (kappa f) 0 ↔ ∀ n,q (run (closure f.pairs) w n) (n+1)
  normProof : ∃ p : Linear.Tree,p.conclusion=some (Guard.obligation (Guard.nf f)).numbered
  edgeProof : ∃ p : Linear.Tree,p.conclusion=some (Guard.obligation (Guard.pe (rows f))).numbered

theorem package (f : Dir A) : Checked f :=
  ⟨recognizes f,kappa_correct f,Guard.nf_certificate f,Guard.pe_certificate (rows f)⟩

theorem package_signed (f : Dir A) : Checked f ∧ Checked (.neg f) := ⟨package f,package _⟩

end ATLRabin.Separation.Monitor
