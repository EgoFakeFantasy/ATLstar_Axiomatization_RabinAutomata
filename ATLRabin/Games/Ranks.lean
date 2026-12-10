import Std

/-! Set-sized ranks with arbitrary branching bounded by one chosen type.
Branches need not be finite or countable. No imported ordinal library. -/
namespace ATLRabin.Game
universe u
inductive Rank (I : Type u) : Type u where
  | sup (present : I→Prop) (child : ∀i,present i→Rank I)
namespace Rank
variable {I : Type u}
def le (a : Rank I) : Rank I → Prop := Rank.rec (motive:=fun _=>Rank I→Prop)
  (fun s _ ih b=>match b with | .sup t g=>∀i,∀hi:s i,∃j,∃hj:t j,ih i hi (g j hj)) a
def lt (a : Rank I) : Rank I→Prop | .sup t g=>∃ j,∃hj:t j,le a (g j hj)

theorem refl (a : Rank I) : le a a := by
  induction a with |sup s f ih=>exact fun i hi=>⟨i,hi,ih i hi⟩

theorem trans {a b c : Rank I} (ab : le a b) (bc : le b c) : le a c := by
  induction a generalizing b c with
  | sup s f ih=>
    cases b with |sup t g=>
      cases c with |sup u k=>
        intro i hi; obtain ⟨j,hj,ij⟩ := ab i hi; obtain ⟨l,hl,jl⟩ := bc j hj
        exact ⟨l,hl,ih i hi ij jl⟩

theorem le_lt {a b c : Rank I} (ab : le a b) (bc : lt b c) : lt a c := by
  cases c with |sup s f=>obtain ⟨j,h,bj⟩ := bc; exact ⟨j,h,trans ab bj⟩
theorem lt_le {a b c : Rank I} (ab : lt a b) (bc : le b c) : lt a c := by
  cases b with |sup s f=>
    cases c with |sup t g=>
      obtain ⟨i,hi,ai⟩ := ab; obtain ⟨j,hj,ij⟩ := bc i hi; exact ⟨j,hj,trans ai ij⟩
theorem child_lt (s f) (i : I) (h : s i) : lt (f i h) (.sup s f) := ⟨i,h,refl _⟩

theorem total (a b : Rank I) : le a b ∨ lt b a := by
  classical
  induction a generalizing b with
  | sup s f ih=>
    cases b with |sup t g=>
      by_cases yes : le (.sup s f) (.sup t g)
      · exact .inl yes
      · right; apply Classical.byContradiction; intro no
        apply yes; intro i hi
        apply Classical.byContradiction; intro none
        apply no; refine ⟨i,hi,?_⟩
        cases h : f i hi with |sup U k=>
          intro j hj
          have opp := (ih i hi (g j hj)).resolve_left (fun ij=>none ⟨j,hj,ij⟩)
          rw [h] at opp; exact opp

theorem acc_down (t : Rank I) : ∀a,le a t→Acc lt a := by
  induction t with |sup s f ih=>
    intro a at'
    constructor; intro z za
    cases a with |sup v g=>
      obtain ⟨j,hj,zj⟩ := za
      obtain ⟨i,hi,ji⟩ := at' j hj
      exact ih i hi z (trans zj ji)

theorem wf (I : Type u) : WellFounded (@lt I) := ⟨fun t=>acc_down t t (refl t)⟩
theorem ir (t : Rank I) : ¬lt t t := by
  induction t using (wf I).induction with |h a ih=>exact fun aa=>ih a aa aa
theorem strict_le {a b : Rank I} (l : lt a b) : le a b :=
  (total a b).resolve_right (fun ba=>by
    have nonsym {a b : Rank I} (ab : lt a b) (ba : lt b a) : False := by
      induction a using (wf I).induction generalizing b with |h a ih=>exact ih b ba ba ab
    exact nonsym l ba)

theorem min (P : Rank I→Prop) (ex : ∃a,P a) : ∃a,P a ∧ ∀b,P b→le a b := by
  classical
  obtain ⟨a,pa⟩ := ex
  induction a using (wf I).induction with
  | h a ih=>
    by_cases earlier : ∃b,P b ∧ lt b a
    · obtain ⟨b,pb,ba⟩ := earlier; exact ih _ ba pb
    · exact ⟨a,pa,fun b pb=>(total a b).resolve_right (fun ba=>earlier ⟨b,pb,ba⟩)⟩

def zero (I : Type u) : Rank I := .sup (fun _=>False) (fun _ h=>h.elim)
end Rank
end ATLRabin.Game
