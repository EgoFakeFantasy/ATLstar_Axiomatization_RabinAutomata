import ATLRabin.Games.Ranks

namespace ATLRabin.Game.Rank
universe u
variable {I : Type u}

/-- A canonical partial enumeration of the vertex set using stages.
At a stage an unselected element is chosen, if one remains. Only earlier
stages matter; different presentations of the same rank thus agree. -/
noncomputable def pickOne (p : I→Prop) : Option I := by
  classical exact if e : ∃i,p i then some e.choose else none

noncomputable def select (r : Rank I) : Option I :=
  (wf I).fix (fun t f=>by
    classical
    let Miss (i : I) := ∀s,∀h:lt s t, f s h ≠ some i
    exact pickOne Miss) r

theorem select_eq (r : Rank I) : select r = pickOne (fun i=>∀s,lt s r→select s≠some i) := by
  unfold select; rw [WellFounded.fix_eq]

theorem select_surj (i : I) : ∃t : Rank I,select t=some i := by
  classical
  apply Classical.byContradiction; intro never
  let hit (y : I) := ∃t : Rank I,select t=some y
  let stage (j : I) (h : hit j) := h.choose
  let bound : Rank I := .sup hit stage
  have notYet : ∃j,∀s,lt s bound→select s≠some j :=
    ⟨i,fun s _ eq=>never ⟨s,eq⟩⟩
  have picked : select bound=some notYet.choose := by rw [select_eq,pickOne,dif_pos notYet]
  have pickedBefore := notYet.choose_spec
  have good : hit notYet.choose := ⟨bound,picked⟩
  exact pickedBefore _ (child_lt hit stage _ good) good.choose_spec

theorem same_select {s t : Rank I} (st : le s t) (ts : le t s) : select s=select t := by
  classical
  let miss (r : Rank I) (i : I) := ∀k,lt k r→select k≠some i
  have eq : miss s=miss t := funext (fun i=>propext
    ⟨fun a k kt=>a k (lt_le kt ts),fun b k ks=>b k (lt_le ks st)⟩)
  have left : select s=pickOne (miss s) := select_eq s
  have right : select t=pickOne (miss t) := select_eq t
  exact left.trans ((congrArg pickOne eq).trans right.symm)

noncomputable def index (i : I) : Rank I := (select_surj i).choose
theorem index_spec (i : I) : select (index i)=some i := (select_surj i).choose_spec
theorem index_eq {x y : I} (xy : le (index x) (index y)) (yx : le (index y) (index x)) : x=y :=
  Option.some.inj ((index_spec _).symm.trans ((same_select xy yx).trans (index_spec _)))

/-- The well-priority selector used to uniformize positional policies on
an arbitrary union of winning regions. No countable enumeration is presumed. -/
theorem first_of (P : I→Prop) (ex : ∃i,P i) : ∃i,P i ∧ ∀j,P j→le (index i) (index j) := by
  obtain ⟨i,pi⟩ := ex
  obtain ⟨r,⟨j,pj,e⟩,least⟩ := min (fun r=>∃j,P j ∧ index j=r) ⟨index i,i,pi,rfl⟩
  exact ⟨j,pj,fun k pk=>e ▸ least _ ⟨k,pk,rfl⟩⟩

end ATLRabin.Game.Rank
