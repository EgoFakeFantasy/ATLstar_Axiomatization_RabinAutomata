import ATLRabin.CTL.WitnessUnfolding

/-! # Recovering all path quantifiers from the branch condition

Any genuine infinite graph path lifts to a direction stream, by choosing
one direction for each actual edge. The existential witness uses the single
prescribed launch then continuation; its negative is tested against the
arbitrary path, including paths switching directions infinitely often.
-/

namespace ATLRabin.CT
open Game Branching Separation Separation.Dir
namespace Reconstruction
open Spec
variable {L : List F} {X : Type} (T : Tree (D L) (Lab L) X) (y : X)
def baseVal (v : Stream X) : Val F := fun p i=>Spec.read L (T.label (v i)) p=true
def model : Model X where
  edge x z := ∃d,T.next x d=z
  serial _ := ⟨_,none,rfl⟩
  val p x := Spec.read L (T.label x) (.atom p)=true
def reached (z : X) := ∃ ds : Stream (D L),ds 0=none ∧ ∃n,T.walk y ds n=z
theorem rootReached : reached T y y := ⟨fun _=>none,rfl,0,rfl⟩

theorem paths_lift (v : Stream X) (hv : (model T).Legal v) :
    ∃ds : Stream (D L),∀n,T.walk (v 0) ds n=v n := by
  let d : Stream (D L) | 0=>none | n+1=>(hv n).choose
  refine ⟨d,?_⟩; intro n; induction n with
  | zero=>rfl
  | succ n ih=>change T.next (T.walk (v 0) d n) ((hv n).choose)=_; rw [ih]; exact (hv n).choose_spec

def spliceDir (ds more : Stream (D L)) (n : Nat) (i : Nat) := if i≤n then ds i else more (i-n)
theorem splice_point (ds more : Stream (D L)) (n) :
    T.walk y (spliceDir ds more n) n=T.walk y ds n := by
  have aux (m) (lo:m≤n) : T.walk y (spliceDir ds more n) m=T.walk y ds m := by
    induction m with
    | zero=>rfl
    | succ m ih=>rw [Tree.walk,Tree.walk,ih (by omega)]; simp [spliceDir,lo]
  exact aux n (Nat.le_refl _)

theorem splice_tail (ds more : Stream (D L)) (n t) :
    T.walk y (spliceDir ds more n) (n+t)=T.walk (T.walk y ds n) more t := by
  induction t with
  | zero=>exact splice_point T y ds more n
  | succ t ih=>
    change T.next (T.walk y (spliceDir ds more n) (n+t)) (spliceDir ds more n (n+t+1))=_
    rw [ih]; simp [spliceDir,show ¬n+t+1≤n by omega,show n+t+1-n=t+1 by omega,Tree.walk]

theorem reach_later {v : Stream X} (reach : reached T y (v 0)) (leg : (model T).Legal v) (i) :
    reached T y (v i) := by
  obtain ⟨ds,ini,n,eq⟩ := reach; obtain ⟨more,mh⟩ := paths_lift T v leg
  exact ⟨spliceDir ds more n,by simpa [spliceDir] using ini,n+i,by rw [splice_tail,eq,mh]⟩

variable {goal : F}
def Good := ∀d : Stream (D L),d 0=none → linearWord (decode L) (system L goal) (T.word y d)
variable (glob : Good (goal:=goal) T y)
include glob

theorem local_laws {z : X} (reach : reached T y z) (ds : Stream (D L)) (j : Index L) (a : F) (he : L[j]=a.ex) :
    ((Spec.read L (T.label z) a.ex=true ∧ Fires ds j 0) → Fut (baseVal T (T.walk z ds)) a.lin 0) ∧
    (¬Spec.read L (T.label z) a.ex=true → ¬Fut (baseVal T (T.walk z ds)) a.lin 0) := by
  obtain ⟨pre,ini,n,arr⟩ := reach
  let all := spliceDir pre ds n
  have init : all 0=none := by simpa [all,spliceDir] using ini
  have h := ((laws ..).mp (glob all init)).2 j a he n
  have eq (t) : T.walk y all (n+t)=T.walk z ds t := by rw [←arr]; exact splice_tail T y pre ds n t
  have same : Fut (labels (T.word y all)) a.lin n ↔ Fut (baseVal T (T.walk z ds)) a.lin 0 := by
    apply linear_congr; intro p t
    change (Spec.read L (T.label (T.walk y all (n+t))) p=true) ↔ (Spec.read L (T.label (T.walk z ds (0+t))) p=true)
    rw [eq,Nat.zero_add]
  have lab : labels (T.word y all) a.ex n ↔ Spec.read L (T.label z) a.ex=true := by
    change (Spec.read L (T.label (T.walk y all n)) _=true) ↔ _; rw [show T.walk y all n=z from eq 0]
  refine ⟨?_,fun no s=>h.2 (fun pos=>no (lab.mp pos)) (same.mpr s)⟩
  rintro ⟨p,fires⟩; apply same.mp (h.1 ⟨lab.mpr p,?_⟩)
  change Fires all j n
  constructor
  · simpa [all,spliceDir,show ¬n+1≤n by omega] using fires.1
  · intro t ht; change spliceDir pre ds n t=_; rw [spliceDir,if_neg (by omega)]; exact fires.2 _ (by omega)

theorem actual_truth {f : F} (cl : F.subClosed L) (inside : f∈L) (v : Stream X)
    (reach : reached T y (v 0)) (leg : (model T).Legal v) (i) :
    (model T).Sat f v i ↔ Fut (baseVal T v) f.lin i := by
  induction f generalizing v i with
  | atom | top=>rfl
  | neg p ih=>exact not_congr (ih (cl _ inside _ (.tail _ p.self_mem)) v reach leg i)
  | and p q ih jh=>
    exact and_congr (ih (cl _ inside _ (.tail _ (List.mem_append_left _ p.self_mem))) v reach leg i)
      (jh (cl _ inside _ (.tail _ (List.mem_append_right _ q.self_mem))) v reach leg i)
  | next p ih=>exact (ih (cl _ inside _ (.tail _ p.self_mem)) v reach leg (i+1)).trans (step_fut ..).symm
  | «until» p q ih jh=>
    change (∃t,i≤t ∧ _ ∧ ∀j,i≤j→j<t→_) ↔ Until future _ _ i
    rw [future_interval]
    have p' := ih (cl _ inside _ (.tail _ (List.mem_append_left _ p.self_mem))) v reach leg
    have q' := jh (cl _ inside _ (.tail _ (List.mem_append_right _ q.self_mem))) v reach leg
    simp only [←p',←q']
  | ex p ih=>
    let z := v i
    have rz : reached T y z := reach_later T y reach leg i
    have jt := List.idxOf_lt_length_iff.mpr inside
    let j : Index L := ⟨_,jt⟩
    have he : L[j]=p.ex := List.getElem_idxOf jt
    have pin := cl _ inside _ (.tail _ p.self_mem)
    change (∃w,w 0=z ∧ (model T).Legal w ∧ (model T).Sat p w 0) ↔ Spec.read L (T.label z) p.ex=true
    constructor
    · rintro ⟨w,st,hw,sat⟩; apply Classical.byContradiction; intro no
      obtain ⟨ds,track⟩ := paths_lift T w hw
      have rule := (local_laws T y glob rz ds j p he).2 no
      have eq : T.walk z ds=w := funext (fun t=>by rw [←st]; exact track t)
      rw [eq] at rule
      exact rule ((ih pin w (st.symm ▸ rz) hw 0).mp sat)
    · intro yes
      let ds : Stream (D L) := fun s=>if s=1 then some j else none
      let w := T.walk z ds
      have hw : (model T).Legal w := fun t=>⟨ds (t+1),rfl⟩
      have fire : Fires ds j 0 := ⟨by simp [ds],fun t ht=>if_neg (by omega)⟩
      exact ⟨w,rfl,hw,(ih pin w rz hw 0).mpr ((local_laws T y glob rz ds j p he).1 ⟨yes,fire⟩)⟩

theorem root_sat (inside : goal∈L) (cl : F.subClosed L) :
    ∃w : Stream X,(model T).Legal w ∧ (model T).Sat goal w 0 := by
  let ds : Stream (D L) := fun _=>none
  let w := T.walk y ds
  have hw : (model T).Legal w := fun t=>⟨ds (t+1),rfl⟩
  have st := ((laws ..).mp (glob ds rfl)).1 (fun _ _=>rfl)
  exact ⟨w,hw,(actual_truth T y glob cl inside w (rootReached T y) hw 0).mpr st⟩
end Reconstruction
end ATLRabin.CT
