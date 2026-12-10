import ATLRabin.Coalitions.FiniteEffect

/-! # The finite Pauly game form

Intersect all unanimously successful pledges. The sum of the independently
chosen counters, modulo the size of that intersection, chooses its actual
member. A player outside a proper coalition can hit every surviving index.
-/ 

namespace ATLRabin.OneStep.Effect
variable {k n : Nat} (E : Effect k n)

abbrev Act (i : Fin k) := E.Offer i × Fin n
abbrev Profile := (i : Fin k) → E.Act i
def offers (a : E.Profile) : E.Choices := fun i=>(a i).1
def counters (a : E.Profile) : Fin k → Nat := fun i=>(a i).2.val
def tally (r : Fin k → Nat) := ((List.finRange k).map r).sum
noncomputable def pick (f : E.Choices) (total : Nat) : Fin n :=
  (E.available f)[total % (E.available f).length]'(Nat.mod_lt _ (E.available_pos f))
noncomputable def result (a : E.Profile) : Fin n := E.pick (E.offers a) (tally (E.counters a))
def Guarantees (c : Mask k) (y : Mask n) :=
  ∃ a : E.Profile,∀ b : E.Profile,(∀ i,c i → b i=a i) → y (E.result b)

theorem pick_mem (f : E.Choices) (s) : E.pick f s ∈ E.available f := List.getElem_mem ..

theorem outcome_in (a : E.Profile) {p} (h : E.Unanimous (E.offers a) p) :
    p.2 (E.result a) :=
  (E.mem_available.mp (E.pick_mem ..)) p (E.won_iff.mpr h)

include E in
theorem n_pos : 0<n := by
  obtain ⟨a,_⟩ := E.inhabited (E.full Mask.bot)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt

def zeroCounter (E : Effect k n) : Fin n := ⟨0,E.n_pos⟩
def defaultAct (i : Fin k) : E.Act i := (E.singletonOffer i,E.zeroCounter)

theorem guaranteed_of_eff {c : Mask k} {y : Mask n} (h : E.eff c y) : E.Guarantees c y := by
  classical
  by_cases ne : ∃i,c i
  · let a : E.Profile := fun i=>if hi : c i then (⟨(c,y),hi,h⟩,E.zeroCounter) else E.defaultAct i
    refine ⟨a,fun b extn=>E.outcome_in b (p:=(c,y)) ⟨ne,?_⟩⟩
    intro i hi; change c i at hi; change (b i).1.val=(c,y)
    rw [extn i hi]; simp [a,hi]
  · have c0 : c=Mask.bot := by funext i; apply propext; exact ⟨fun s=>ne ⟨i,s⟩,False.elim⟩
    have yy := (E.empty y).mp (c0 ▸ h)
    exact ⟨E.defaultAct, fun b _ => yy.symm ▸ (show Mask.top (E.result b) from trivial)⟩

noncomputable def facing (c : Mask k) (a : E.Profile) : E.Choices := by
  classical exact fun i=>if c i then (a i).1 else E.singletonOffer i

theorem intrinsic {c : Mask k} (a : E.Profile) {p : Pledge k n}
    (win : E.Unanimous (E.facing c a) p) (nt : p.2≠Mask.top) : Mask.Sub p.1 c := by
  classical
  intro i hi; apply Classical.byContradiction; intro hn
  have eq := win.2 i hi
  have out := congrArg Prod.snd eq
  exact nt (by simpa [facing,hn,singletonOffer] using out.symm)

theorem facing_eff (c : Mask k) (a : E.Profile) : E.eff c (interOut (E.won (E.facing c a))) := by
  classical
  let f := E.facing c a
  let L := (E.won f).filter (fun p=>decide (p.2≠Mask.top))
  have sub {p} (h:p∈L) : p∈E.won f ∧ p.2≠Mask.top := by simpa [L] using h
  have eff := E.joint_eff (L:=L) ((uniq_nodup _).filter _) (fun p h=>E.won_iff.mp (sub h).1)
  apply E.mono _ (E.coalMono (d:=c) _ eff)
  · intro j hj p hp
    by_cases ht : p.2=Mask.top
    · exact ht.symm ▸ True.intro
    · exact hj p (by simp [L,hp,ht,f])
  · rintro i ⟨p,hp,hi⟩
    exact E.intrinsic a (E.won_iff.mp (sub hp).1) (sub hp).2 i hi

theorem add_shift (s h j : Nat) (lo : 0<h) (hi : j<h) :
    ∃ t,t<h ∧ (s+t)%h=j := by
  let b := s%h
  have hb : b<h := Nat.mod_lt s lo
  by_cases le : b≤j
  · refine ⟨j-b,by omega,?_⟩
    rw [←Nat.mod_add_mod]; change (b+(j-b))%h=j
    rw [show b+(j-b)=j by omega,Nat.mod_eq_of_lt hi]
  · refine ⟨h+j-b,by omega,?_⟩
    rw [←Nat.mod_add_mod]; change (b+(h+j-b))%h=j
    rw [show b+(h+j-b)=h+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi]

private theorem sum_replace {i : Fin k} (z : Nat) (s : Fin k→Nat) (zi : s i=0) {l : List (Fin k)}
    (nd : l.Nodup) : (l.map (fun j=>if j=i then z else s j)).sum =
      (l.map s).sum + (if i∈l then z else 0) := by
  classical
  induction l with
  | nil => simp
  | cons j l ih =>
    have hd := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih hd.2]
    by_cases h : j=i
    · subst j; simp [zi,hd.1,Nat.add_comm]
    · simp [h,Ne.symm h,Nat.add_assoc]

theorem hit_outside {c : Mask k} (a : E.Profile) (i : Fin k) (hi : ¬c i) {v : Fin n}
    (vok : v∈E.available (E.facing c a)) :
    ∃ b : E.Profile,(∀ j,c j → b j=a j) ∧ E.result b=v := by
  classical
  let f := E.facing c a
  let s : Fin k→Nat := fun j=>if c j then (a j).2.val else 0
  let L := E.available f
  have idx : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr vok
  obtain ⟨t,ht,shift⟩ := add_shift (tally s) L.length (L.idxOf v) (E.available_pos f) idx
  let off : Fin n := ⟨t,Nat.lt_of_lt_of_le ht (E.available_le f)⟩
  let b : E.Profile := fun j=>(f j,if j=i then off else if c j then (a j).2 else E.zeroCounter)
  refine ⟨b,?_,?_⟩
  · intro j hj
    have ne : j≠i := fun eq=>hi (eq ▸ hj)
    simp [b,f,facing,hj,ne]
  · have cnt : E.counters b = fun j=>if j=i then t else s j := by
      funext j; by_cases h:j=i <;> by_cases hc:c j <;> simp [counters,b,off,s,zeroCounter,h,hc]
    have sum : tally (E.counters b)=tally s+t := by
      rw [cnt]; unfold tally
      rw [sum_replace _ _ (by simp [s,hi]) (List.nodup_finRange _),if_pos (List.mem_finRange _)]
    change E.pick f (tally (E.counters b))=v; rw [sum]
    unfold pick
    have compare {a b : Nat} (ha:a<L.length) (hb:b<L.length) (e:a=b) : L[a]=L[b] := by cases e; rfl
    exact (compare _ idx shift).trans (List.getElem_idxOf idx)

theorem eff_of_guaranteed {c : Mask k} {y : Mask n} (h : E.Guarantees c y) : E.eff c y := by
  classical
  obtain ⟨a,win⟩ := h
  by_cases outside : ∃ i,¬c i
  · obtain ⟨i,hi⟩ := outside
    apply E.mono _ (E.facing_eff c a)
    intro v hv
    obtain ⟨b,hb,hit⟩ := E.hit_outside a i hi (E.mem_available.mpr hv)
    exact hit ▸ win b hb
  · have cg : c=Mask.top := by
      funext i; apply propext; exact ⟨fun _=>trivial,fun _=>Classical.byContradiction (fun h=>outside ⟨i,h⟩)⟩
    rw [cg,E.grand]; exact ⟨E.result a,win a (fun _ _=>rfl)⟩

/-- Exact one-round forcing, with arbitrary simultaneous opponents' actions. -/
theorem represents (c : Mask k) (y : Mask n) : E.eff c y ↔ E.Guarantees c y :=
  ⟨E.guaranteed_of_eff,E.eff_of_guaranteed⟩

end ATLRabin.OneStep.Effect
