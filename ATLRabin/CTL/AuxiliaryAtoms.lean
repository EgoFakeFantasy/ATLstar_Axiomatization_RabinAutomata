import ATLRabin.CTL.LimitClosure

/-! # Soundness of the auxiliary-atoms rule

Take the synchronous product of the original frame and finitely many
deterministic marker states. The test letter is read at the *source*,
so the next marker has the prescribed value at *every* successor.
All original paths lift from any chosen starting marker, including paths
that met previously in the old model.
-/

namespace ATLRabin.CT
open Game
namespace AAData
variable {X : Type} (D : AAData) (M : Model X)
def Old (p : F) := ∀i,D.mark i∉p.atoms

theorem guard_unique (x : X) : ∃ i,M.Truth (D.guard i) x ∧ ∀j,M.Truth (D.guard j) x → i=j := by
  let val (p:F) := M.Truth p x
  obtain ⟨_,hm,ok⟩ := (F.br_any ..).mp ((F.taut_iff ..).mp D.total val)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  have h1 (j) : F.br val (D.guard j) ↔ M.Truth (D.guard j) x := M.sem_br .. 
  refine ⟨i,(h1 i).mp ok,?_⟩
  intro j yes; apply Classical.byContradiction; intro diff
  exact ((F.taut_iff ..).mp (D.exclusive i j diff) val) ⟨ok,(h1 j).mpr yes⟩

noncomputable def letter (x : X) := (D.guard_unique M x).choose
theorem letter_of {x : X} {i} (hit : M.Truth (D.guard i) x) : D.letter M x=i :=
  (D.guard_unique M x).choose_spec.2 i hit

noncomputable def product : Model (X×Fin D.states) where
  edge a b := M.edge a.1 b.1 ∧ b.2=D.delta a.2 (D.letter M a.1)
  serial a := ⟨((M.serial a.1).choose,D.delta a.2 (D.letter M a.1)),(M.serial a.1).choose_spec,rfl⟩
  val p x := (∃j,D.mark j=p ∧ x.2=j) ∨ ((∀j,D.mark j≠p) ∧ M.val p x.1)

theorem bit_correct (q) (w : Stream (X×Fin D.states)) (i) : (D.product M).Sat (D.bit q) w i ↔ (w i).2=q := by
  change ((∃j,D.mark j=D.mark q ∧ _) ∨ ((∀j,D.mark j≠D.mark q) ∧ _)) ↔ _
  constructor
  · rintro (⟨j,h,t⟩|⟨bad,_⟩)
    · exact t.trans (D.distinct j q h)
    · exact (bad q rfl).elim
  · intro h; exact Or.inl ⟨q,rfl,h⟩
noncomputable def run (q : Fin D.states) (v : Stream X) : Stream (Fin D.states)
  | 0=>q | n+1=>D.delta (run q v n) (D.letter M (v n))
noncomputable def liftPath (q : Fin D.states) (v : Stream X) : Stream (X×Fin D.states) := fun n=>(v n,D.run M q v n)
theorem lift_legal (q) (v : Stream X) (leg : M.Legal v) : (D.product M).Legal (D.liftPath M q v) := fun n=>⟨leg n,rfl⟩
theorem project_legal (w : Stream (X×Fin D.states)) (leg : (D.product M).Legal w) : M.Legal (fun n=>(w n).1) :=
  fun n=>(leg n).1

theorem old_truth {f : F} (fresh : D.Old f) (w : Stream (X×Fin D.states)) (i : Nat) :
    (D.product M).Sat f w i ↔ M.Sat f (fun n=>(w n).1) i := by
  induction f generalizing w i with
  | atom p=>
    have ne (j) : D.mark j≠p := by intro h; exact fresh j (List.mem_singleton.mpr h)
    change ((∃j,D.mark j=p ∧ _) ∨ ((∀j,D.mark j≠p) ∧ _)) ↔ _
    exact ⟨fun h=>h.elim (fun ⟨j,e,_⟩=>(ne j e).elim) And.right,fun h=>Or.inr ⟨ne,h⟩⟩
  | top=>rfl
  | neg a ih=>exact not_congr (ih fresh w i)
  | next a ih=>exact ih fresh w (i+1)
  | and a b ia ib=>
    exact and_congr (ia (fun j h=>fresh j (List.mem_append_left _ h)) w i)
      (ib (fun j h=>fresh j (List.mem_append_right _ h)) w i)
  | «until» a b ia ib=>
    have ha := ia (fun j h=>fresh j (List.mem_append_left _ h)) w
    have hb := ib (fun j h=>fresh j (List.mem_append_right _ h)) w
    change (∃j,i≤j ∧ _ ∧ ∀t,i≤t→t<j→_) ↔ (∃j,i≤j ∧ _ ∧ ∀t,i≤t→t<j→_)
    simp only [ha,hb]
  | ex a ih=>
    change (∃v : Stream _,v 0=w i ∧ _ ∧ _) ↔ (∃v : Stream _,v 0=(w i).1 ∧ _ ∧ _)
    constructor
    · rintro ⟨v,st,leg,yes⟩
      exact ⟨fun n=>(v n).1,congrArg Prod.fst st,D.project_legal M v leg,(ih fresh v 0).mp yes⟩
    · rintro ⟨v,st,leg,yes⟩
      exact ⟨D.liftPath M (w i).2 v,Prod.ext st rfl,D.lift_legal M _ v leg,(ih fresh _ 0).mpr yes⟩

theorem arrange (r : Stream (X×Fin D.states)) (q0 : (r 0).2=D.init) :
    (D.product M).Sat D.theta r 0 := by
  let N := D.product M
  refine ⟨(D.bit_correct M ..).mpr q0,?_,?_⟩
  · apply (N.a_sat ..).mpr; intro v _ _
    apply (N.g_sat ..).mpr; intro s _
    apply (N.conj_sat ..).mpr; intro rule mem
    obtain ⟨q,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    apply (N.imp_sat ..).mpr
    rintro ⟨yes,guard⟩; have qm := (D.bit_correct M ..).mp yes
    have g := (D.old_truth M (fun i=>D.fresh i j) v s).mp guard
    have gj := (M.stable (D.stateGuard j) _ s).mp g
    apply (N.a_sat ..).mpr; intro u us legal
    apply (D.bit_correct M ..).mpr
    have next := (legal 0).2; rw [us,qm,D.letter_of M gj] at next; exact next
  · apply (N.a_sat ..).mpr; intro v _ _
    apply (N.g_sat ..).mpr; intro s _
    apply (N.conj_sat ..).mpr; intro rule mem
    obtain ⟨q,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have nq : j≠q := by simpa [List.mem_finRange] using hj
    rintro ⟨yes,no⟩; exact nq (((D.bit_correct M ..).mp no).symm.trans ((D.bit_correct M ..).mp yes))

theorem eliminate {p} (fresh : D.Old p) (premise : (D.product M).ValidAtAll (D.theta.imp p)) : M.ValidAtAll p := by
  intro v legal i
  let w (n : Nat) := v (i+n)
  let u := D.liftPath M D.init w
  have leg := D.lift_legal M D.init w (M.legal_shift v legal i)
  have out := ((D.product M).imp_sat ..).mp (premise u leg 0) (D.arrange M u rfl)
  exact (M.suffix_iff p v w i 0 (fun t=>by simp [w])).mpr ((D.old_truth M fresh u 0).mp out)
end AAData
end ATLRabin.CT
