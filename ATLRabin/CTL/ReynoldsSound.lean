import ATLRabin.CTL.AuxiliaryAtoms

/-! # Kripke soundness of the exact C0–C15, LC, AA calculus -/
namespace ATLRabin.CT
open Game
namespace Model
variable {X : Type} (M : Model X)
@[simp] theorem neg_sat (a) (w : Stream X) (i) : M.Sat (.neg a) w i ↔ ¬M.Sat a w i := Iff.rfl
@[simp] theorem and_sat (a b) (w : Stream X) (i) : M.Sat (.and a b) w i ↔ M.Sat a w i ∧ M.Sat b w i := Iff.rfl
@[simp] theorem x_sat (a) (w : Stream X) (i) : M.Sat (.next a) w i ↔ M.Sat a w (i+1) := Iff.rfl
@[simp] theorem iff_sat (a b) (w : Stream X) (i) : M.Sat (.iffF a b) w i ↔ (M.Sat a w i ↔ M.Sat b w i) := by simp [F.iffF]; grind
@[simp] theorem or_sat (a b) (w : Stream X) (i) : M.Sat (.disj a b) w i ↔ M.Sat a w i ∨ M.Sat b w i := by simp [F.disj]; grind
@[simp] theorem ev_sat (a) (w : Stream X) (i) : M.Sat a.ev w i ↔ ∃j,i≤j ∧ M.Sat a w j :=
  ⟨fun ⟨j,l,b,_⟩=>⟨j,l,b⟩,fun ⟨j,l,b⟩=>⟨j,l,b,fun _ _ _=>trivial⟩⟩
theorem u_sat (a b) (w : Stream X) (i) :
    M.Sat (.until a b) w i ↔ M.Sat b w i ∨ (M.Sat a w i ∧ M.Sat (.until a b) w (i+1)) := by
  constructor
  · rintro ⟨j,hj,yes,pre⟩; by_cases eq:i=j
    · exact Or.inl (eq ▸ yes)
    · exact Or.inr ⟨pre i (Nat.le_refl _) (by omega),j,by omega,yes,fun k h l=>pre k (by omega) l⟩
  · rintro (yes|⟨p,j,h,q,pre⟩)
    · exact ⟨i,Nat.le_refl _,yes,fun _ h l=>by omega⟩
    · exact ⟨j,by omega,q,fun k h l=>by by_cases eq:i=k; exact eq ▸ p; exact pre k (by omega) l⟩

theorem suffix (p) (v : Stream X) (i) : M.Sat p v i ↔ M.Sat p (fun n=>v (i+n)) 0 :=
  M.suffix_iff p _ _ i 0 (fun _=>by simp)
end Model

def Valid (p : F) := ∀{X : Type} (M : Model X),M.ValidAtAll p

theorem sound {p : F} (der : Derives p) : Valid p := by
  induction der with
  | c0 a h=>intro X M w _ i; exact (M.sem_br ..).mp (a.taut_iff.mp h _)
  | c1 a=>intro X M w _ i; simp
  | c2 a b=>intro X M w _ i; simp; grind
  | c3 a=>intro X M w _ i; simp; grind
  | c4 a=>intro X M w _ i; simp
  | c5 a b=>intro X M w _ i; simp
  | c6 a=>
    intro X M w _ n; simp only [Model.imp_sat,Model.g_sat,Model.x_sat]
    intro step now j le; induction le with | refl=>exact now | step h ih=>exact step _ h ih
  | c7 a b=>intro X M w _ i; simpa only [Model.iff_sat,Model.or_sat,Model.and_sat,Model.x_sat] using M.u_sat a b w i
  | c8 a b=>intro X M w _ i; simp; exact fun ⟨j,l,b,_⟩=>⟨j,l,b⟩
  | c9 a b=>intro X M w _ i; simp; grind
  | c10 a=>intro X M w _ i; simp; grind
  | c11 a=>
    intro X M w leg i; simp only [Model.imp_sat,Model.a_sat]
    intro h; exact (M.suffix a w i).mpr (h _ rfl (M.legal_shift _ leg i))
  | c12 a=>
    intro X M w leg i; simp only [Model.imp_sat,Model.a_sat]
    intro here v st _; exact ⟨fun n=>w (i+n),st.symm,M.legal_shift _ leg i,(M.suffix ..).mp here⟩
  | c13 a=>
    intro X M w _ i; simp only [Model.iff_sat,Model.a_sat,Model.neg_sat]
    change (∀v,v 0=w i → M.Legal v → ¬_) ↔ (¬∃v,v 0=w i ∧ M.Legal v ∧ _); grind
  | c14 a=>intro X M w _ i; simp only [Model.imp_sat,Model.a_sat]; intro here v st _; change M.val a (v 0); rw [st]; exact here
  | c15 a=>
    intro X M w legal i; simp only [Model.imp_sat,Model.a_sat,Model.x_sat]
    intro all v st leg; let u := Model.pre (w i) v
    have hu : M.Legal u := M.prepend (st.symm ▸ legal i) leg
    exact (M.suffix_iff a u v 1 0 (fun n=>by simp [u,Nat.add_comm,Model.pre])).mp (all u rfl hu)
  | lc a b=>exact fun M=>M.lc_valid a b
  | mp _ _ i j=>intro X M w legal n; exact (M.imp_sat ..).mp (j M w legal n) (i M w legal n)
  | genG _ ih=>intro X M w legal n; exact (M.g_sat ..).mpr (fun j _=>ih M w legal j)
  | genA _ ih=>intro X M w _ n; exact (M.a_sat ..).mpr (fun v _ leg=>ih M v leg 0)
  | aa D fresh _ ih=>intro X M; exact D.eliminate M fresh (ih (D.product M))

/-- Arbitrary universe validity follows without silently fixing a size of
    the class of original models: a counterexample compresses to Type 0. -/
theorem sound_all {p : F} (der : Derives p) {X : Type u} (M : Model X)
    (v : Stream X) (leg : M.Legal v) (n : Nat) : M.Sat p v n := by
  apply Classical.byContradiction; intro fail
  have eq := M.suffix_iff p v (fun i=>v (n+i)) n 0 (fun _=>by simp)
  obtain ⟨_,N,_,w,legal,out⟩ := finite_model_property p.neg M _ (M.legal_shift v leg n) (fun yes=>fail (eq.mpr yes))
  exact out (sound der N w legal 0)

end ATLRabin.CT
