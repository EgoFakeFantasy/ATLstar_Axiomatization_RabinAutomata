import ATLRabin.Calculus.RabinCompleteness

/-! # Capture-free rule instantiation and concrete natural-number coding

Old names use even numbers, distinct signed marks use odd numbers.
Thus changing the signature in a derivation is only an implementation of
finite alpha-renaming, not a stronger object-language proof rule. -/
namespace ATLRabin.Mixed
open Paper Separation
namespace F
variable {k A B D}
theorem ctl_map (q : Nat→F k A) (f : A→F k B) (a : CT.F) :
    (ctl q a).subst f=ctl (fun i=>(q i).subst f) a := by induction a <;> simp_all [ctl,subst]
def liftNames {L : Type} (f : A→F k B) : Sum A L→F k (Sum B L)
  | .inl a=>(f a).ren Sum.inl | .inr m=>.atom (.inr m)
theorem lift_world {L : Type} (f : A→F k B) (h:∀a,(f a).World) : ∀i:Sum A L,(liftNames f i).World
  | .inl a=>rename_world _ _ (h a) | .inr _=>trivial
theorem lift_old {L : Type} (f : A→F k B) (a : F k A) :
    (a.ren (Sum.inl (β:=L))).subst (liftNames f)=(a.subst f).ren Sum.inl := by simp [ren,subst_comp,subst,liftNames]
theorem sub_P (c : Coalition k) (p : F k A) (f : A→F k B) : (P c p).subst f=P c (p.subst f) := subst_C f c p.next
end F
namespace Rule
variable {k n A B} (R : Instance n) (f : A→F k B) (c : Coalition k) (η : F k A) (q : Fin n→F k A)
theorem env_map (j) : (env η q j).subst f=env (η.subst f) (fun i=>(q i).subst f) j := by cases j <;> rfl
theorem G_map : (G R c η q).subst f=G R c (η.subst f) (fun i=>(q i).subst f) := by
  rw [G,G,F.subst_comp]; exact congrArg (fun z=>(state (Schema.G R c eta0 ps0)).subst z) (funext (env_map f η q))
theorem E_map : (E R c η q).subst (F.liftNames f)=E R c (η.subst f) (fun i=>(q i).subst f) := by
  rw [E,E,F.subst_comp]; apply congrArg (fun z=>(state (Schema.E R c eta0 ps0)).subst z); funext j; cases j with
  | inr m=>rfl
  | inl j=>exact (F.lift_old f (env η q j)).trans (congrArg (F.ren Sum.inl) (env_map f η q j))
end Rule
namespace Fixed
open Classical
variable {k n : Nat} {A B D : Type} (R : Instance n)
def markList := (Monitor.vectors (Paper.domain R.yes.clauses).length).map Sum.inl ++
   (Monitor.vectors (Paper.domain R.no.clauses).length).map Sum.inr
theorem allMarks (z : Schema.Marks R) : z∈markList R := by cases z <;> simp [markList,Monitor.vectors_full]
noncomputable def numbering := CT.Numbering.ofCovered (A:=Schema.Marks R) ⟨markList R,allMarks R⟩
noncomputable def code : Schema.Vocabulary R Nat→Nat
  | .inl i=>2*i | .inr m=>2*((numbering R).code m).val+1
theorem injective {a b : Schema.Vocabulary R Nat} (h : code R a=code R b) : a=b := by
  cases a with
  | inl i=>cases b with
           | inl j=>congr 1; change 2*i=2*j at h; omega
           | inr m=>change 2*i=2*_+1 at h; omega
  | inr m=>cases b with
           | inl j=>change 2*_+1=2*j at h; omega
           | inr t=>
             change 2*((numbering R).code m).val+1=2*((numbering R).code t).val+1 at h
             have eq : ((numbering R).code m).val=((numbering R).code t).val := by omega
             have e := congrArg (numbering R).elem (Fin.ext eq)
             exact congrArg Sum.inr (by simpa [CT.Numbering.decode] using e)
noncomputable def decode (f : A→B) (v : A→F k D) (b : B) : F k D :=
  if h:∃a,f a=b then v h.choose else .top
theorem decode_at (f : A→B) (inj:∀{a b},f a=f b→a=b) (v : A→F k D) (j) : decode f v (f j)=v j := by
  unfold decode; split
  · rename_i h; exact congrArg v (inj h.choose_spec)
  · rename_i h; exact False.elim (h ⟨j,rfl⟩)
theorem decode_world (f : A→B) (v : A→F k D) (ws:∀a,(v a).World) (b) : (decode f v b).World := by
  unfold decode; split; exact ws _; trivial
end Fixed
end ATLRabin.Mixed
