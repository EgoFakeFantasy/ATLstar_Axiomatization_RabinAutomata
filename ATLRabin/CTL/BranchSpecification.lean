import ATLRabin.CTL.ComputationTree

/-! # A single future-LTL branch condition for CTL* model synthesis

An E-witness is announced by taking its numbered child *once*, followed
only by the continuation child. This does not assert that all paths are
witnesses; a negative existential is checked on every direction stream. -/

namespace ATLRabin.CT
open Game Separation Separation.Dir
namespace F
theorem lin_local (a : F) {e h : Val F} (i) (agree : ∀p,p∈a.closure → ∀j,e p (i+j) ↔ h p (i+j)) :
    Fut e a.lin i ↔ Fut h a.lin i := by
  induction a generalizing i with
  | atom p | ex p _ => exact agree _ (self_mem _) 0
  | top=>rfl
  | neg a ha=> exact not_congr (ha i (fun p hp=>agree p (.tail _ hp)))
  | and a b ha hb=>
    exact and_congr (ha i (fun p hp=>agree p (.tail _ (List.mem_append_left _ hp))))
      (hb i (fun p hp=>agree p (.tail _ (List.mem_append_right _ hp))))
  | next a ha=>
    change Step future _ _ ↔ Step future _ _; rw [step_fut,step_fut]
    exact ha (i+1) (fun p hp j=>by simpa [Nat.add_assoc] using agree p (.tail _ hp) (1+j))
  | «until» a b ha hb=>
    change Until future _ _ i ↔ Until future _ _ i
    rw [future_interval,future_interval]
    have ia (m) (lo:i≤m) := ha m (fun p hp j=>by
      rw [show m+j=i+((m-i)+j) by omega]; exact agree p (.tail _ (List.mem_append_left _ hp)) _)
    have ib (m) (lo:i≤m) := hb m (fun p hp j=>by
      rw [show m+j=i+((m-i)+j) by omega]; exact agree p (.tail _ (List.mem_append_right _ hp)) _)
    constructor <;> rintro ⟨z,le,hz,pre⟩
    · exact ⟨z,le,(ib z le).mp hz,fun m hm lt=>(ia m hm).mp (pre m hm lt)⟩
    · exact ⟨z,le,(ib z le).mpr hz,fun m hm lt=>(ia m hm).mpr (pre m hm lt)⟩
end F

namespace Spec
variable (L : List F)
abbrev Index := Fin L.length
abbrev D := Option (Index L)
abbrev Lab := Index L→Bool
abbrev AP := Sum F (D L)
def read (l : Lab L) (p : F) : Bool := if h:L.idxOf p<L.length then l ⟨_,h⟩ else false
def decode (z : D L × Lab L) : AP L → Bool
  | .inl p=>read L z.2 p
  | .inr d=>decide (d=z.1)
def directed (d : D L) : Dir (AP L) := .atom (.inr d)
def marked (f : F) : Dir (AP L) := .atom (.inl f)
def path (p : F) : Dir (AP L) := p.lin.ren Sum.inl
def tailZero : Dir (AP L) := allTime (directed L none)
def launch (j : Index L) : Dir (AP L) :=
  .and (.step (directed L (some j))) (.step (.step (tailZero L)))
def clause (j : Index L) : Dir (AP L) :=
  match L[j] with
  | .ex a => allTime ((Dir.imp (.and (marked L a.ex) (launch L j)) (path L a)).and
                         (Dir.imp (.neg (marked L a.ex)) (.neg (path L a))))
  | _=>.top
def system (goal : F) : Dir (AP L) :=
  (Dir.imp (.step (tailZero L)) (path L goal)).and (Guard.AndList ((List.finRange L.length).map (clause L)))

variable {L}
def E (w : Stream (D L × Lab L)) := Monitor.atomVal (fun n=>decode L (w n))
def labels (w : Stream (D L × Lab L)) : Val F := fun p j=>read L (w j).2 p=true

theorem path_spec (p : F) (w : Stream (D L × Lab L)) (i) : Fut (E w) (path L p) i ↔ Fut (labels w) p.lin i := by
  unfold path Fut; rw [denote_ren]; rfl

def Fires (dirs : Stream (D L)) (j : Index L) (i : Nat) :=
  dirs (i+1)=some j ∧ ∀ t,i+2≤t → dirs t=none

theorem zeros (w : Stream (D L × Lab L)) (i) :
    Fut (E w) (tailZero L) i ↔ ∀t,i≤t → (w t).1=none := by
  rw [tailZero,allTime_future]
  change (∀t,i≤t → decide (none=(w t).1)=true) ↔ _
  simp [eq_comm]
theorem launches (w : Stream (D L × Lab L)) (j : Index L) (i) :
    Fut (E w) (launch L j) i ↔ Fires (fun n=>(w n).1) j i := by
  change (Step future _ i ∧ Step future _ i) ↔ _
  rw [step_fut,step_fut]
  change (decide (some j=(w (i+1)).1)=true ∧ Step future _ (i+1)) ↔ _
  rw [step_fut]; change (_ ∧ Fut (E w) (tailZero L) (i+2)) ↔ _
  rw [zeros]; simp [Fires,eq_comm]

theorem laws (goal : F) (w : Stream (D L × Lab L)) :
    Branching.linearWord (decode L) (system L goal) w ↔
    ((∀t,1≤t → (w t).1=none) → Fut (labels w) goal.lin 0) ∧
    ∀ (j : Index L) (a : F),L[j]=a.ex → ∀i,
       ((labels w a.ex i ∧ Fires (fun n=>(w n).1) j i) → Fut (labels w) a.lin i) ∧
       (¬labels w a.ex i → ¬Fut (labels w) a.lin i) := by
  change (Fut (E w) (Dir.imp (.step (tailZero L)) _) 0 ∧ Fut (E w) (Guard.AndList _) 0) ↔ _
  rw [imp_correct,path_spec,Guard.andList_iff]
  change ((Step future _ 0 → _) ∧ _) ↔ _
  rw [step_fut]; change ((Fut (E w) (tailZero L) 1 → _) ∧ _) ↔ _
  rw [zeros]; apply and_congr Iff.rfl
  have core (j : Index L) (a : F) (eq:L[j]=a.ex) :
      Fut (E w) (clause L j) 0 ↔ ∀i,
       ((labels w a.ex i ∧ Fires (fun n=>(w n).1) j i) → Fut (labels w) a.lin i) ∧
       (¬labels w a.ex i → ¬Fut (labels w) a.lin i) := by
    unfold clause; rw [eq]; simp only [allTime_future,Nat.zero_le,forall_const]
    apply forall_congr'; intro i
    change (Fut (E w) (Dir.imp _ _) i ∧ Fut (E w) (Dir.imp _ _) i) ↔ _
    rw [imp_correct,imp_correct]; change (((labels w a.ex i ∧ Fut (E w) (launch L j) i) → _) ∧
      (¬labels w a.ex i → ¬Fut (E w) (path L a) i)) ↔ _
    rw [launches,path_spec]
  constructor
  · intro h j a eq; exact (core j a eq).mp (h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  · intro h f mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    cases eq : L[j] with
    | ex a=>exact (core j a eq).mpr (h j a eq)
    | _=>simp [clause,eq,denote]
end Spec
end ATLRabin.CT
