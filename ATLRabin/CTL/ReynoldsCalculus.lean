import ATLRabin.CTL.CTLFiniteModel

import ATLRabin.LTL.LinearCertificates

/-! # The native Reynolds Hilbert calculus

Reference: M. Reynolds, JSL 66(3), 2001, §§2,5–8. C3 in the
published base is one-way; the converse used by the manuscript’s linear
certificate checker is derived below, rather than added to CTL*.
C14 permits only primitive atoms. AA tests Boolean coverage/disjointness,
syntactic state-formula form, injective marks and freshness at every depth.
-/
namespace ATLRabin.CT
namespace F
def bot := top.neg
def imp (a b : F) := (a.and b.neg).neg
def disj (a b : F) := (a.neg.and b.neg).neg
def iffF (a b : F) := (a.imp b).and (b.imp a)
def ev (a : F) := F.top.until a
def g (a : F) := a.neg.ev.neg
def box (a : F) := a.neg.ex.neg
def ag (a : F) := a.g.box
def ax (a : F) := a.next.box
def conj : List F → F | []=>.top | a::l=>a.and (conj l)
def any : List F → F | []=>.bot | a::l=>a.disj (any l)
def atoms : F → List Nat
  | .atom i=>[i] | .top=>[] | .neg a | .ex a | .next a=>a.atoms
  | .and a b | .until a b=>a.atoms++b.atoms
def StateLike : F → Prop
  | .atom _ | .ex _ | .top=>True
  | .neg a=>StateLike a | .and a b=>StateLike a ∧ StateLike b | _=>False
def br (v : F→Prop) : F→Prop
  | .top=>True | .neg a=>¬br v a | .and a b=>br v a ∧ br v b | a=>v a
@[simp] theorem br_imp (v) (a b : F) : br v (a.imp b) ↔ (br v a → br v b) := by change (¬(_ ∧ ¬_)) ↔ _; grind
@[simp] theorem br_and (v) (a b : F) : br v (a.and b) ↔ br v a ∧ br v b := Iff.rfl
@[simp] theorem br_neg (v) (a : F) : br v a.neg ↔ ¬br v a := Iff.rfl
@[simp] theorem br_disj (v) (a b : F) : br v (a.disj b) ↔ br v a ∨ br v b := by change (¬(¬_ ∧ ¬_)) ↔ _; grind
@[simp] theorem br_iff (v) (a b : F) : br v (a.iffF b) ↔ (br v a ↔ br v b) := by simp [iffF]; grind
@[simp] theorem br_top (v) : br v top := trivial
@[simp] theorem br_bot (v) : ¬br v bot := fun h=>h trivial
@[simp] theorem br_conj (v) (xs) : br v (conj xs) ↔ ∀ f,f∈xs → br v f := by
  induction xs with | nil=>simp [conj] | cons a l ih=>simp [conj,ih]
@[simp] theorem br_any (v) (xs) : br v (any xs) ↔ ∃ f,f∈xs ∧ br v f := by
  induction xs with | nil=>simp [any] | cons a l ih=>simp [any,ih]
def boolean (L : List F) : F→Linear.F
  | .top=>.top | .neg a=>.neg (boolean L a) | .and a b=>.and (boolean L a) (boolean L b)
  | f=>.atom (L.idxOf f)
def taut (a : F) := (boolean a.closure a).check=true
theorem boolean_spec (L : List F) (v : F→Prop) : ∀ (f:F),f∈L → (∀p,p∈f.closure → p∈L) →
    (Linear.F.br (fun z=> match z with
      | .atom n=>if h:n<L.length then v L[n] else False
      | _=>False) (boolean L f) ↔ br v f) := by
  intro f; induction f with
  | atom i | ex i _ | next i _ | «until» i _ _ _ =>
    intro h _; change (if h : L.idxOf _<L.length then v L[_] else False) ↔ _
    rw [dif_pos (List.idxOf_lt_length_iff.mpr h),List.getElem_idxOf]; rfl
  | top=>intros; rfl
  | neg p ih=> intro _ cl; exact not_congr (ih (cl _ (.tail _ p.self_mem)) (fun a h=>cl a (.tail _ h)))
  | and p q ih jh=>
    intro _ cl; exact and_congr
      (ih (cl _ (.tail _ (List.mem_append_left _ p.self_mem))) (fun a h=>cl a (.tail _ (List.mem_append_left _ h))))
      (jh (cl _ (.tail _ (List.mem_append_right _ q.self_mem))) (fun a h=>cl a (.tail _ (List.mem_append_right _ h))))
theorem taut_iff (a : F) : a.taut ↔ ∀v,br v a := by
  constructor
  · intro h v; classical
    let b (z : Linear.F) := match z with
      | .atom n=>if h:n<a.closure.length then v a.closure[n] else False
      | _=>False
    let vb (z : Linear.F) := decide (b z)
    have hh := (Linear.F.test_spec vb _).mp (Linear.F.check_sound h vb)
    have eq : (fun z=> vb z=true)=b := funext (fun z=>propext (by simp [vb]))
    rw [eq] at hh; exact (boolean_spec _ v _ a.self_mem (fun _ h=>h)).mp hh
  · intro h; apply Linear.F.check_complete; intro v
    let v' (p : F) := v (.atom (a.closure.idxOf p))
    have eq (p:F) : Linear.F.br v (boolean a.closure p) ↔ br v' p := by
      induction p with
      | top | atom | ex | next | «until»=>rfl
      | neg _ i=>exact not_congr i
      | and _ _ i j=>exact and_congr i j
    exact (eq a).mpr (h _)
def embed (ρ : Nat → F) : Linear.F → F
  | .atom i=>ρ i | .top=>.top | .neg a=>.neg (embed ρ a)
  | .and a b=>.and (embed ρ a) (embed ρ b) | .next a=>.next (embed ρ a)
  | .until a b=>.until (embed ρ a) (embed ρ b)
def lc (a b : F) := ((a.ex.imp (b.ex.until a.ex).next.ex).ag).imp (a.ex.imp (b.ex.until a.ex).g.ex)
end F

structure AAData where
  states : Nat
  tests : Nat
  mark : Fin states → Nat
  distinct : ∀i j,mark i=mark j → i=j
  init : Fin states
  guard : Fin tests → F
  stateGuard : ∀i,(guard i).StateLike
  fresh : ∀i j,mark i ∉ (guard j).atoms
  delta : Fin states → Fin tests → Fin states
  total : (F.any ((List.finRange tests).map guard)).taut
  exclusive : ∀ i j,i≠j → (((guard i).and (guard j)).neg).taut

namespace AAData
def bit (D : AAData) (q : Fin D.states) := F.atom (D.mark q)
def transition (D : AAData) (q : Fin D.states) (j : Fin D.tests) :=
  ((D.bit q).and (D.guard j)).imp (D.bit (D.delta q j)).ax
def theta (D : AAData) := (D.bit D.init).and
  ((F.conj ((List.finRange D.states).flatMap (fun q=>(List.finRange D.tests).map (D.transition q)))).ag.and
   (F.conj ((List.finRange D.states).flatMap (fun q=>((List.finRange D.states).filter (·≠q)).map
     (fun t=>((D.bit q).and (D.bit t)).neg)))).ag)
end AAData

inductive Derives : F → Prop
  | c0 (a : F) : a.taut → Derives a
  | c1 (a : F) : Derives (a.neg.neg.ev.iffF a.ev)
  | c2 (a b : F) : Derives ((a.imp b).g.imp (a.g.imp b.g))
  | c3 (a : F) : Derives (a.g.imp (a.and (a.next.and a.g.next)))
  | c4 (a : F) : Derives (a.neg.next.iffF a.next.neg)
  | c5 (a b : F) : Derives ((a.imp b).next.imp (a.next.imp b.next))
  | c6 (a : F) : Derives ((a.imp a.next).g.imp (a.imp a.g))
  | c7 (a b : F) : Derives ((a.until b).iffF (b.disj (a.and (a.until b).next)))
  | c8 (a b : F) : Derives ((a.until b).imp b.ev)
  | c9 (a b : F) : Derives ((a.imp b).box.imp (a.box.imp b.box))
  | c10 (a : F) : Derives (a.box.imp a.box.box)
  | c11 (a : F) : Derives (a.box.imp a)
  | c12 (a : F) : Derives (a.imp a.ex.box)
  | c13 (a : F) : Derives (a.neg.box.iffF a.ex.neg)
  | c14 (p : Nat) : Derives ((F.atom p).imp (F.atom p).box)
  | c15 (a : F) : Derives (a.next.box.imp a.box.next)
  | lc (a b : F) : Derives (F.lc a b)
  | mp {a b} : Derives a → Derives (a.imp b) → Derives b
  | genG {a} : Derives a → Derives a.g
  | genA {a} : Derives a → Derives a.box
  | aa (D : AAData) {p : F} : (∀i,D.mark i ∉ p.atoms) → Derives (D.theta.imp p) → Derives p

namespace Derives
theorem taut {a} (h:∀v,F.br v a) : Derives a := .c0 _ (a.taut_iff.mpr h)
theorem lift1 {a b} (h : Derives a) (pa : ∀v,F.br v a→F.br v b) : Derives b :=
  .mp h (taut (fun v=>(F.br_imp _ _ _).mpr (pa v)))
theorem lift2 {a b c} (h : Derives a) (g : Derives b) (pa : ∀v,F.br v a → F.br v b → F.br v c) : Derives c :=
  .mp g (lift1 h (fun v h=>(F.br_imp _ _ _).mpr (pa v h)))
theorem c3_both (a : F) : Derives (a.g.iffF (a.and (a.next.and a.g.next))) := by
  have n := Derives.c4 a.neg.ev
  have u := Derives.c7 .top a.neg
  have back := lift2 n u (c:=(a.and (a.next.and a.g.next)).imp a.g) (by
    intro v; simp only [F.g,F.ev,F.br_imp,F.br_iff,F.br_and,F.br_neg,F.br_disj,F.br_top,true_and]; grind)
  exact lift2 (.c3 a) back (by intro v; simp; grind)

/-- All linear proof lines can be instantiated by arbitrary path formulas;
    this is not unrestricted substitution into branching proofs. -/
theorem linear {f : Linear.F} (h : Linear.HL f) (ρ : Nat→F) : Derives (F.embed ρ f) := by
  induction h with
  | taut a yes =>
    apply taut; intro v
    let view (b : Linear.F) := F.br v (F.embed ρ b)
    have good : ∀b,Linear.F.br view b ↔ F.br v (F.embed ρ b) := by
      intro b; induction b with
      | atom | top | next | «until»=>rfl
      | neg _ ih=>exact not_congr ih
      | and _ _ ih jh=>exact and_congr ih jh
    classical
    let s (b:Linear.F) := decide (view b)
    have hh := (Linear.F.test_spec s _).mp (Linear.F.check_sound yes s)
    have e : (fun b=>s b=true)=view := funext (fun b=>propext (by simp [s]))
    exact (good a).mp (e ▸ hh)
  | c1=>exact .c1 _ | c2=>exact .c2 _ _ | c3=>exact c3_both _
  | c4=>exact .c4 _ | c5=>exact .c5 _ _ | c6=>exact .c6 _
  | c7=>exact .c7 _ _ | c8=>exact .c8 _ _
  | mp _ _ i j=>exact .mp i j | gen _ i=>exact .genG i
end Derives
end ATLRabin.CT
