import ATLRabin.Calculus.FixedNames

/-! # Reynolds AA with deeply nested strategic old propositions

A deterministic source-reading marker product is a genuine functional
cover of concurrent games. Its moves are unchanged and copies do not
reveal hidden actions. This validates the original auxiliary-atoms rule
also when its guards or conclusion contain arbitrary strategic subformulas.
-/
namespace ATLRabin.Mixed
open Game
namespace Aux
variable {k A} (D : CT.AAData)
open Classical in
noncomputable def slot (ρ : Nat→F k A) (j : Nat) : F k (Sum A (Fin D.states)) :=
  if h:∃s,D.mark s=j then .atom (.inr h.choose) else (ρ j).ren Sum.inl
theorem slot_world (ρ : Nat→F k A) (ws:∀j,(ρ j).World) (j) : (slot D ρ j).World := by
  unfold slot; split; trivial; exact F.rename_world _ _ (ws j)
noncomputable def guard (ρ : Nat→F k A) := F.ctl (slot D ρ) D.theta
def stamp : Sum Nat (Fin D.states)→Nat | .inl j=>2*j | .inr s=>2*s.val+1
theorem stamp_injective {i j} (h:stamp D i=stamp D j) : i=j := by
  cases i <;> cases j <;> simp [stamp] at * <;> first | omega | apply Fin.ext; omega

variable {X : Type} (g : CGS.{0,0} k X) (V : A→X→Prop) (ρ : Nat→F k A)
abbrev comp := frame g (fun j=>Holds g V (ρ j))
noncomputable def cover : Cover X (X×Fin D.states) where
  project := Prod.fst
  next y x := (x,D.delta y.2 (D.letter (comp g V ρ) y.1))
  right _ _ := rfl
def value : Sum A (Fin D.states)→(X×Fin D.states)→Prop | .inl a,y=>V a y.1 | .inr s,y=>y.2=s
theorem old (p : F k A) (v : Stream (X×Fin D.states)) (i) :
    Sat ((cover D g V ρ).game g) (value D V) (p.ren Sum.inl) v i ↔ Sat g V p (fun j=>(v j).1) i := by
  rw [sat_ren,sat_native,sat_native]
  exact (Witness.path_reduct _ Sum.inl (value D V) p.nativePath v i).symm.trans
    ((cover D g V ρ).path_preserved g Sum.inl V (value D V) (fun _ _=>Iff.rfl) p.nativePath v i)
theorem edge (x y : X×Fin D.states) : ((cover D g V ρ).game g).Step x y ↔
    (D.product (comp g V ρ)).edge x y := by
  constructor
  · rintro ⟨joint,rfl⟩; exact ⟨⟨joint,rfl⟩,rfl⟩
  · rintro ⟨⟨joint,eq⟩,mode⟩; exact ⟨joint,Prod.ext eq mode.symm⟩
theorem valuation (j : Nat) (y : X×Fin D.states) :
    Holds ((cover D g V ρ).game g) (value D V) (slot D ρ j) y ↔ (D.product (comp g V ρ)).val j y := by
  classical unfold slot; split
  · rename_i hit; obtain ⟨s,hs⟩ := hit; subst j
    have ex : ∃t,D.mark t=D.mark s := ⟨s,rfl⟩
    have iden : ex.choose=s := D.distinct _ _ ex.choose_spec
    change y.2=_ ↔ _
    rw [iden]; exact (D.bit_correct (comp g V ρ) s (fun _=>y) 0).symm
  · rename_i absent; have no (i) : D.mark i≠j := fun e=>absent ⟨i,e⟩
    change Holds _ _ ((ρ j).ren Sum.inl) y ↔ (∃i,D.mark i=j ∧ y.2=i) ∨ ((∀i,D.mark i≠j) ∧ Holds g V (ρ j) y.1)
    have h:=old D g V ρ (ρ j) (fun _=>y) 0
    exact ⟨fun t=>Or.inr ⟨no,h.mp t⟩,fun t=>h.mpr (t.elim (fun ⟨i,e,_⟩=>False.elim (no i e)) And.right)⟩
theorem sameModel : frame ((cover D g V ρ).game g) (fun j=>Holds ((cover D g V ρ).game g) (value D V) (slot D ρ j)) =
    D.product (comp g V ρ) := by
  have ext {Y : Type} {a b : CT.Model Y} (e:a.edge=b.edge) (t:a.val=b.val) : a=b := by cases a; cases b; cases e; cases t; rfl
  exact ext (funext (fun x=>funext (fun y=>propext (edge D g V ρ x y))))
    (funext (fun j=>funext (fun x=>propext (valuation D g V ρ j x))))
theorem suffix (p : F k A) (w : Stream X) (i) :
    Sat g V p w i ↔ Sat g V p (fun j=>w (i+j)) 0 := by
  let L := p.leaves; let f := F.sk L p
  have un : F.ctl (F.read L) f=p := F.unquote p (fun _ h=>h)
  rw [←un]; rw [sat_ctl _ _ _ (F.readsafe (F.leaves_world p)),sat_ctl _ _ _ (F.readsafe (F.leaves_world p))]
  apply CT.Model.suffix
theorem eliminate {p : F k A} (ws : ∀j,(ρ j).World)
    (prev : Valid.{0,0} ((guard D ρ).imp (p.ren Sum.inl))) (w : Stream X) (leg : g.PathLegal w) (i) :
    Sat g V p w i := by
  let M := comp g V ρ
  let u := fun j=>w (i+j)
  let r := D.liftPath M D.init u
  have hl := D.lift_legal M D.init u (M.legal_shift w leg i)
  have legal : ((cover D g V ρ).game g).PathLegal r := fun j=>(edge D g V ρ ..).mpr (hl j)
  have h : Sat ((cover D g V ρ).game g) (value D V) (guard D ρ) r 0 := by
    apply (sat_ctl _ _ _ (slot_world D ρ ws) _ _ _).mpr
    rw [sameModel]; exact D.arrange M r rfl
  have got := (sat_imp ..).mp (prev _ (value D V) r legal 0) h
  exact (suffix g V p w i).mpr ((old D g V ρ p r 0).mp got)
end Aux

theorem complete_path {k} (owner : Fin k) {A} (p : F k A) (h : Valid.{0,0} p) : Deriv (Rule.full k) p := by
  have box : Deriv (Rule.full k) p.box := (full_completeness owner p.box trivial).mpr (fun g V w _ i=>(sat_box ..).mpr (fun u _ leg=>h g V u leg 0))
  let q := F.sk p.leaves p
  have h11 := Deriv.ctl (R:=Rule.full k) (CT.Derives.c11 q) (F.read p.leaves) (F.readsafe (F.leaves_world p))
  change Deriv _ ((F.ctl _ q).box.imp (F.ctl _ q)) at h11
  have un : F.ctl (F.read p.leaves) q=p := F.unquote p (fun _ h=>h)
  rw [un] at h11; exact .mp box h11
end ATLRabin.Mixed
