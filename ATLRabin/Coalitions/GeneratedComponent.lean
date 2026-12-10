import ATLRabin.Coalitions.CoalitionReduction

/-! # Generated submodels and global local constraints

A rootwise AG constraint is not incorrectly assumed true at
unreachable worlds. Restriction to the generated submodel preserves
every actual path from every generated world. -/
namespace ATLRabin.CT.Model
open Game
variable {X : Type} (M : CT.Model X) (root : X)
abbrev Carrier := {x : X // M.Reach root x}
def generated : CT.Model (M.Carrier root) where
  edge x y := M.edge x.val y.val
  serial x := let z:=(M.serial x.val).choose; let e:=(M.serial x.val).choose_spec
              ⟨⟨z,M.trans x.property (.left e (.refl z))⟩,e⟩
  val p x := M.val p x.val
def lift (w : Stream X) (leg : M.Legal w) (initial : M.Reach root (w 0)) : Stream (M.Carrier root) :=
  fun i=>⟨w i,M.trans initial (M.reaches leg i)⟩
theorem generated_truth (a : CT.F) (w : Stream (M.Carrier root)) (i) :
    (M.generated root).Sat a w i ↔ M.Sat a (fun j=>(w j).val) i := by
  induction a generalizing w i with
  | atom | top=>rfl
  | neg a ih=>exact not_congr (ih w i)
  | and a b ih jh=>exact and_congr (ih w i) (jh w i)
  | next a ih=>exact ih w (i+1)
  | «until» a b ih jh=>
    change (∃t,i≤t ∧ _ ∧ ∀j,i≤j→j<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀j,i≤j→j<t→_); simp only [ih,jh]
  | ex a ih=>
    constructor
    · rintro ⟨y,st,leg,sat⟩; exact ⟨fun j=>(y j).val,congrArg Subtype.val st,leg,(ih y 0).mp sat⟩
    · rintro ⟨y,st,leg,sat⟩
      let t := M.lift root y leg (st ▸ (w i).property)
      exact ⟨t,Subtype.ext st,leg,(ih t 0).mpr sat⟩
theorem finite_global {p q : CT.F} (sq : q.StateLike) (h : CT.FinSat (p.and q.ag)) :
    ∃ (Y : Type) (N : CT.Model Y),OneStep.Covered Y ∧ (∀y,N.Truth q y) ∧
       ∃w : Stream Y,N.Legal w ∧ N.Sat p w 0 := by
  obtain ⟨X,M,fin,w,leg,holds,global⟩:=h
  let x := w 0
  let t := M.lift x w leg (.refl x)
  refine ⟨M.Carrier x,M.generated x,OneStep.Covered.subtype fin _,?_,t,leg,(M.generated_truth x p t 0).mpr holds⟩
  intro y; exact (M.generated_truth x q (fun _=>y) 0).mpr ((M.ag_state sq w 0).mp global y.val y.property)

theorem ax_state {p : CT.F} (ws:p.StateLike) (x : X) :
    M.Truth p.ax x ↔ ∀y,M.edge x y→M.Truth p y := by
  change M.Sat p.next.box (fun _=>x) 0 ↔ _; rw [M.a_sat]
  constructor
  · intro h z e; obtain ⟨w,st,leg⟩:=M.has_path z
    let y:=pre x w
    have hl : M.Legal y:=M.prepend (st.symm ▸ e) leg
    exact st ▸ (M.stable ws y 1).mp (h y rfl hl)
  · intro h v st legal; exact (M.stable ws v 1).mpr (h _ (st ▸ legal 0))
end ATLRabin.CT.Model
