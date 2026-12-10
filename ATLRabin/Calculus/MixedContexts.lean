import ATLRabin.Calculus.MixedCalculus

/-! # Quotation of finite mixed formulas into Reynolds proof contexts

Each *whole* nonempty ability is a state-valued atom for this operation.
The same ability gets the same atom. Its operand is not declared true
and different abilities are not assigned any extra relationship. -/
namespace ATLRabin.Mixed
namespace F
variable {k A}
def leaves : F k A→List (F k A)
  | p@(.atom _) | p@(.ability _ _)=>[p] | .top=>[]
  | .neg p | .ex p | .next p=>p.leaves | .and p q | .until p q=>p.leaves++q.leaves
theorem leaves_world (p : F k A) (q : F k A) (h : q∈p.leaves) : q.World := by
  induction p with
  | atom | ability=>cases List.mem_singleton.mp h; trivial
  | top=>cases h
  | neg _ ih | ex _ ih | next _ ih => exact ih h
  | and _ _ ih jh | «until» _ _ ih jh=>exact (List.mem_append.mp h).elim ih jh
noncomputable def sk (L : List (F k A)) : F k A→CT.F := by
  classical exact fun
    | p@(.atom _) | p@(.ability _ _)=>.atom (L.idxOf p)
    | .top=>.top | .neg p=>(sk L p).neg | .and p q=>(sk L p).and (sk L q)
    | .ex p=>(sk L p).ex | .next p=>(sk L p).next | .until p q=>(sk L p).until (sk L q)
def read (L : List (F k A)) (i : Nat) : F k A := L[i]?.getD .top
open Classical in
theorem reads (L : List (F k A)) (p) (hp:p∈L) : read L (L.idxOf p)=p := by
  classical simp [read,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hp),List.getElem_idxOf]
theorem readsafe {L : List (F k A)} (h:∀a,a∈L→a.World) (i) : (read L i).World := by
  by_cases v:i<L.length
  · rw [read,List.getElem?_eq_getElem v]; exact h _ (List.getElem_mem v)
  · simp [read,List.getElem?_eq_none (by omega : L.length≤i)]; trivial
theorem unquote {L : List (F k A)} (p) (h:∀a,a∈p.leaves→a∈L) : ctl (read L) (sk L p)=p := by
  classical induction p with
  | atom | ability=>apply reads; exact h _ (.head _)
  | top=>rfl
  | neg p ih | ex p ih | next p ih =>simp only [sk,ctl,ih h]
  | and p q ih jh | «until» p q ih jh=>
    simp only [sk,ctl,ih (fun a m=>h a (List.mem_append_left _ m)),jh (fun a m=>h a (List.mem_append_right _ m))]
def br (v : F k A→Prop) : F k A→Prop
  | .top=>True | .neg a=>¬br v a | .and a b=>br v a ∧ br v b | a=>v a
@[simp] theorem br_i (v) (a b : F k A) : br v (a.imp b) ↔ (br v a→br v b) := by change (¬(_∧¬_)) ↔ _; grind
@[simp] theorem br_a (v) (a b : F k A) : br v (a.and b) ↔ br v a∧br v b := Iff.rfl
@[simp] theorem br_n (v) (a : F k A) : br v a.neg ↔ ¬br v a := Iff.rfl
@[simp] theorem br_b (v) (a b : F k A) : br v (a.iffF b) ↔ (br v a ↔ br v b) := by simp [iffF]; grind
@[simp] theorem br_o (v) (a b : F k A) : br v (a.disj b) ↔ br v a ∨ br v b := by change (¬(¬_∧¬_)) ↔ _; grind
@[simp] theorem br_t (v) : br v (.top : F k A) := trivial
@[simp] theorem br_f (v) : ¬br v (.bot : F k A) := fun h=>h trivial
theorem sk_br (L : List (F k A)) (v : CT.F→Prop) (a) :
    CT.F.br v (sk L a) ↔ br (fun p=>CT.F.br v (sk L p)) a := by
  induction a with
  | atom | top | next | ex | ability | «until»=>rfl
  | neg p ih=>exact not_congr ih
  | and p q ih jh=>exact and_congr ih jh
end F
namespace Deriv
variable {k A} {R : Extras k} {p q r : F k A}
theorem taut {p : F k A} (h : ∀v,F.br v p) : Deriv R p := by
  let L := p.leaves
  have cert := CT.Derives.taut (a:=F.sk L p) (fun v=>(p.sk_br L v).mpr (h _))
  exact F.unquote p (fun _ m=>m) ▸ (ctl cert (F.read L) (F.readsafe (F.leaves_world p)))
theorem lift (h : Deriv R p) (g : ∀v,F.br v p→F.br v q) : Deriv R q :=
  .mp h (taut (fun v=>(F.br_i ..).mpr (g v)))
theorem lift2 (h : Deriv R p) (g : Deriv R q) (t : ∀v,F.br v p→F.br v q→F.br v r) : Deriv R r :=
  .mp g (lift h (fun v hp=>(F.br_i ..).mpr (t v hp)))
theorem agreeP (c : Coalition k) (hp:p.World) (hq:q.World) (h : Deriv R (p.iffF q)) :
    Deriv R ((F.P c p).iffF (F.P c q)) :=
  lift2 (.mono c hp hq (lift h (by simp <;> grind))) (.mono c hq hp (lift h (by simp <;> grind))) (by simp <;> grind)
theorem localMon (c : Coalition k) (hp:p.World) (hq:q.World) :
    Deriv R ((p.imp q).ax.imp ((F.P c p).imp (F.P c q))) := by
  let d := Coalition.empty k
  have a : Team.Apart d c := fun _ hd=>False.elim (Bool.noConfusion hd)
  have e : Team.union d c=c := by funext i; simp [Team.union,d,Coalition.empty]
  have h := Deriv.super (R:=R) d c (p.imp q) p a ⟨hp,hq⟩ hp
  rw [e] at h
  have t := Deriv.mono (R:=R) c (a:=(p.imp q).and p) (b:=q) ⟨⟨hp,hq⟩,hp⟩ hq (taut (by simp <;> grind))
  have eq : F.P d (p.imp q)=(p.imp q).ax := by simp [F.P,d,F.ax]
  rw [eq] at h
  exact lift2 h t (by simp <;> grind)
theorem grand (p : F k A) (hp:p.World) :
    Deriv R ((F.P (Coalition.grand k) p).iffF (F.P (Coalition.empty k) p.neg).neg) := by
  let c := Coalition.grand k; let d := Coalition.empty k
  have a : Team.Apart c d := fun _ _ hd=>Bool.noConfusion hd
  have e : Team.union c d=c := by funext i; simp [Team.union,c,Coalition.grand]
  have h := Deriv.super (R:=R) c d p p.neg a hp hp
  rw [e] at h
  have t := Deriv.mono (R:=R) c (a:=p.and p.neg) (b:=.bot) ⟨hp,hp⟩ trivial (taut (by simp))
  have no := lift2 t (Deriv.live (R:=R) (A:=A) c) (q:=_) (r:=(F.P c (p.and p.neg)).neg) (by simp <;> grind)
  have one := lift2 h no (r:=(F.P c p).imp (F.P d p.neg).neg) (by simp <;> grind)
  exact lift2 one (.maximal p hp) (by simp [c,d]; grind)
end Deriv
end ATLRabin.Mixed
