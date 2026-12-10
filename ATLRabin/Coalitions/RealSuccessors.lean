import ATLRabin.Coalitions.FinitePledges

/-! # Refinement to real Kripke successors

A distinguished player's action additionally chooses one concrete successor
of each realized truth type. The type game cannot change, but every original
edge, including edges between indistinguishable successors, is still present.
-/

namespace ATLRabin.OneStep
def Covered (A : Type) := ∃ l : List A, ∀ a,a ∈ l
namespace Covered
theorem fin (n : Nat) : Covered (Fin n) := ⟨_,List.mem_finRange⟩
theorem prod {A B : Type} (ca : Covered A) (cb : Covered B) : Covered (A×B) := by
  obtain ⟨l,hl⟩ := ca; obtain ⟨r,hr⟩ := cb
  refine ⟨l.flatMap (fun a=>r.map (Prod.mk a)),?_⟩
  rintro ⟨a,b⟩; exact List.mem_flatMap.mpr ⟨a,hl a,List.mem_map.mpr ⟨b,hr b,rfl⟩⟩
theorem image {A B : Type} (h : Covered A) (f : A→B) (onto : ∀ b,∃a,f a=b) : Covered B := by
  obtain ⟨L,hL⟩ := h; refine ⟨L.map f,?_⟩; intro b; obtain ⟨a,ha⟩ := onto b; exact List.mem_map.mpr ⟨a,hL a,ha⟩
theorem subtype {A : Type} (ca : Covered A) (p : A→Prop) : Covered {a // p a} := by
  classical
  obtain ⟨l,hl⟩ := ca
  let F (a : A) : Option {a // p a} := if h:p a then some ⟨a,h⟩ else none
  refine ⟨l.filterMap F,?_⟩; rintro ⟨a,ha⟩; exact List.mem_filterMap.mpr ⟨a,hl a,by simp [F,ha]⟩
theorem maps {A : Type} (h : Covered A) (n : Nat) : Covered (Fin n→A) := by
  induction n with
  | zero => exact ⟨[Fin.elim0],fun a=>List.mem_singleton.mpr (funext (fun i=>Fin.elim0 i))⟩
  | succ n ih =>
    apply image (prod h ih) (fun p=>Fin.cases p.1 p.2)
    intro b; exact ⟨(b 0,fun i=>b i.succ),funext (fun i=>Fin.cases rfl (fun _=>rfl) i)⟩
end Covered

namespace Effect
variable {k n m : Nat} (E : Effect k n)

theorem finite_actions (i : Fin k) : Covered (E.Act i) :=
  Covered.prod (Covered.subtype (Covered.prod ⟨_,Mask.mem_all⟩ ⟨_,Mask.mem_all⟩) _) (Covered.fin n)

structure Refinement (m n : Nat) where
  typeOf : Fin m → Fin n
  onto : ∀ t,∃ v,typeOf v=t
namespace Refinement
variable (R : Refinement m n)
abbrev Selection := {f : Fin n → Fin m // ∀t,R.typeOf (f t)=t}
noncomputable def fallback : R.Selection := ⟨fun t=>Classical.choose (R.onto t),fun t=>Classical.choose_spec (R.onto t)⟩
noncomputable def selecting (s : Fin m) : R.Selection := by
  classical exact ⟨fun t=>if t=R.typeOf s then s else R.fallback.val t,fun t=>by by_cases ht:t=R.typeOf s <;> simp [ht,R.fallback.property]⟩
theorem selects (v : Fin m) : (R.selecting v).val (R.typeOf v)=v := by classical simp [selecting]
theorem finite_selections : Covered R.Selection := Covered.subtype (Covered.maps (Covered.fin m) n) _
end Refinement

variable (R : Refinement m n) (owner : Fin k)
abbrev RefAct (i : Fin k) := E.Act i × ((i=owner)→R.Selection)
abbrev RefProfile := (i : Fin k) → E.RefAct R owner i
def forget (p : E.RefProfile R owner) : E.Profile := fun i=>(p i).1
def liftAct (a : E.Profile) (s : R.Selection) : E.RefProfile R owner := fun i=>(a i,fun _=>s)
noncomputable def actualResult (p : E.RefProfile R owner) : Fin m := ((p owner).2 rfl).val (E.result (E.forget R owner p))
theorem result_type (p : E.RefProfile R owner) :
    R.typeOf (E.actualResult R owner p)=E.result (E.forget R owner p) := ((p owner).2 rfl).property _
theorem finite_refAct (i : Fin k) : Covered (E.RefAct R owner i) := by
  classical
  apply Covered.prod (E.finite_actions i)
  by_cases h:i=owner
  · exact Covered.image R.finite_selections (fun sel _=>sel) (fun g=>⟨g h,funext (fun _=>rfl)⟩)
  · exact ⟨[fun e=>False.elim (h e)],fun _=>List.mem_singleton.mpr (funext (fun e=>False.elim (h e)))⟩

theorem result_onto (t : Fin n) : ∃ a : E.Profile,E.result a=t := by
  have h := E.guaranteed_of_eff ((E.grand (Mask.single t)).mpr ⟨t,rfl⟩)
  obtain ⟨a,win⟩ := h
  exact ⟨a,win a (fun _ _=>rfl)⟩

theorem actual_onto (v : Fin m) : ∃ a : E.RefProfile R owner,E.actualResult R owner a=v := by
  obtain ⟨a,h⟩ := E.result_onto (R.typeOf v)
  refine ⟨E.liftAct R owner a (R.selecting v),?_⟩
  change (R.selecting v).val (E.result a)=v; rw [h,R.selects]

/-- Lifting a type effect yields precisely the old one-step truth; arbitrary
    off-coalition selector functions cannot buy additional power. -/
theorem actual_represents (c : Mask k) (y : Mask n) :
    E.eff c y ↔ ∃ a : E.RefProfile R owner,∀ b : E.RefProfile R owner,
      (∀ i,c i → b i=a i) → y (R.typeOf (E.actualResult R owner b)) := by
  classical
  rw [E.represents]
  constructor
  · rintro ⟨a,h⟩; refine ⟨E.liftAct R owner a R.fallback,?_⟩
    intro b extn; rw [E.result_type]; apply h; intro i hi; exact congrArg Prod.fst (extn i hi)
  · rintro ⟨a,h⟩; refine ⟨E.forget R owner a,?_⟩
    intro b extn
    let g : E.RefProfile R owner := fun i=>(b i,(a i).2)
    have agree : ∀i,c i → g i=a i := by intro i hi; exact Prod.ext (extn i hi) rfl
    have z := h g agree; rw [E.result_type] at z; exact z
end Effect
end ATLRabin.OneStep
