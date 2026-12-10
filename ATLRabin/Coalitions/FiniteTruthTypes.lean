import ATLRabin.Calculus.MixedContexts

/-! # Boolean truth types and finite effect tables

Boolean generators are treated as formally independent. Actual successor
types will be selected only after obtaining the finite Kripke model. -/
namespace ATLRabin.Mixed
open Separation
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Test (n : Nat) := Bits n→Prop
namespace Table
def proj (i : Fin n) : Test n := fun t=>t i=true
def neg (b : Test n) : Test n := fun t=>¬b t
def meet (b d : Test n) : Test n := fun t=>b t ∧ d t
def tt : Test n := fun _=>True
def ff : Test n := fun _=>False
theorem covered (n : Nat) : OneStep.Covered (Test n) := by
  classical
  let T := CT.Numbering.ofCovered (A:=Bits n) ⟨_,Monitor.vectors_full⟩
  apply OneStep.Covered.image (A:=OneStep.Mask T.size) ⟨_,OneStep.Mask.mem_all⟩ (fun b t=>b (T.code t))
  exact fun b=>⟨fun i=>b (T.elem i),funext (fun t=>congrArg b (T.decode t))⟩
noncomputable def all (n : Nat) := (covered n).choose
theorem in_all (b : Test n) : b∈all n := (covered n).choose_spec b
open Classical in
noncomputable def rows (b : Test n) := (Monitor.vectors n).filter (fun r=>decide (b r))
@[simp] theorem in_rows (b : Test n) (r : Bits n) : r∈rows b ↔ b r := by classical simp [rows,Monitor.vectors_full]
noncomputable def ctl (q : Fin n→CT.F) (b : Test n) := CT.F.any ((rows b).map (CT.Cube.rect q))
theorem ctl_world {q : Fin n→CT.F} (h : ∀i,(q i).StateLike) (b : Test n) : (ctl q b).StateLike := by
  apply CT.F.any_state; intro p hp; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp; exact CT.Cube.state h t
theorem ctl_br (q : Fin n→CT.F) (b : Test n) (v : CT.F→Prop) :
    CT.F.br v (ctl q b) ↔ b (CT.Cube.bits q v) := by
  rw [ctl,CT.F.br_any]; constructor
  · rintro ⟨_,m,yes⟩; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    exact (CT.Cube.br_iff ..).mp yes ▸ (in_rows ..).mp hr
  · intro h; exact ⟨_,List.mem_map.mpr ⟨_,(in_rows ..).mpr h,rfl⟩,(CT.Cube.br_iff ..).mpr rfl⟩
theorem ctl_sat {X : Type} (M : CT.Model X) (q : Fin n→CT.F) (b : Test n) (w : Game.Stream X) (i) :
    M.Sat (ctl q b) w i ↔ b (by classical exact fun j=>decide (M.Sat (q j) w i)) := by
  rw [←M.sem_br,ctl_br]; apply Iff.of_eq; apply congrArg b; funext j
  apply Bool.eq_iff_iff.mpr; simp only [CT.Cube.bits,decide_eq_true_eq,M.sem_br]
end Table
namespace F
variable {k A}
def conj : List (F k A)→F k A | []=>.top | a::l=>a.and (conj l)
def any : List (F k A)→F k A | []=>.bot | a::l=>a.disj (any l)
@[simp] theorem br_conj (v) (L : List (F k A)) : br v (conj L) ↔ ∀p,p∈L→br v p := by
  induction L with | nil=>simp [conj] | cons _ _ ih=>simp [conj,ih]
@[simp] theorem br_any (v) (L : List (F k A)) : br v (any L) ↔ ∃p,p∈L ∧ br v p := by
  induction L with | nil=>simp [any] | cons _ _ ih=>simp [any,ih]
theorem world_conj {L : List (F k A)} (h:∀p,p∈L→p.World) : (conj L).World := by
  induction L with | nil=>trivial | cons p L ih=>exact ⟨h p (.head _),ih fun _ m=>h _ (.tail _ m)⟩
theorem world_any {L : List (F k A)} (h:∀p,p∈L→p.World) : (any L).World := by
  induction L with | nil=>trivial | cons p L ih=>exact ⟨h p (.head _),ih fun _ m=>h _ (.tail _ m)⟩
theorem ctl_conj (ρ : Nat→F k A) (L : List CT.F) : ctl ρ (CT.F.conj L)=conj (L.map (ctl ρ)) := by
  induction L with | nil=>rfl | cons p L ih=>exact congrArg (and (ctl ρ p)) ih
theorem ctl_any (ρ : Nat→F k A) (L : List CT.F) : ctl ρ (CT.F.any L)=any (L.map (ctl ρ)) := by
  induction L with | nil=>rfl | cons p L ih=>exact congrArg (disj (ctl ρ p)) ih
end F
namespace Table
open F
variable {k A}
def rect (q : Fin n→F k A) (r : Bits n) := F.conj ((List.finRange n).map (fun i=>if r i then q i else (q i).neg))
noncomputable def mixed (q : Fin n→F k A) (b : Test n) := F.any ((rows b).map (rect q))
noncomputable def bits (q : Fin n→F k A) (v : F k A→Prop) : Bits n := by classical exact fun j=>decide (F.br v (q j))
theorem mixed_br (q : Fin n→F k A) (b : Test n) (v : F k A→Prop) :
    F.br v (mixed q b) ↔ b (bits q v) := by
  classical
  have r_eq (r : Bits n) : F.br v (rect q r) ↔ r=bits q v := by
    rw [rect,F.br_conj]; constructor
    · intro h; funext i; have rule := h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
      cases e:r i <;> simp_all [bits]
    · rintro rfl p hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp; by_cases h:F.br v (q j) <;> simp [bits,h]
  rw [mixed,F.br_any]; constructor
  · rintro ⟨_,m,yes⟩; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m; exact (r_eq _).mp yes ▸ (in_rows ..).mp hr
  · intro h; exact ⟨_,List.mem_map.mpr ⟨_,(in_rows ..).mpr h,rfl⟩,(r_eq _).mpr rfl⟩
theorem mixed_world {q : Fin n→F k A} (h:∀i,(q i).World) (b : Test n) : (mixed q b).World := by
  apply F.world_any; intro _ hm; obtain ⟨r,_,rfl⟩:=List.mem_map.mp hm
  apply F.world_conj; intro _ hm; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm; split <;> exact h i
theorem subst_ctl (ρ : Nat→F k A) (q : Fin n→CT.F) (b : Test n) :
    F.ctl ρ (ctl q b)=mixed (fun i=>F.ctl ρ (q i)) b := by
  rw [ctl,F.ctl_any,mixed,List.map_map]; apply congrArg F.any; apply List.map_congr_left
  intro r _; change F.ctl ρ (CT.Cube.rect q r)=rect _ r
  rw [CT.Cube.rect,F.ctl_conj,rect,List.map_map]; apply congrArg F.conj; apply List.map_congr_left
  intro i _; cases h:r i <;> simp [h,F.ctl]
end Table
namespace Deriv
theorem conjunction {R : Extras k} (L : List (F k A)) (h:∀a,a∈L→Deriv R a) : Deriv R (F.conj L) := by
  induction L with
  | nil=>exact taut (fun _=>trivial)
  | cons a L ih=>exact lift2 (h _ (.head _)) (ih fun _ m=>h _ (.tail _ m)) (fun _ p q=>⟨p,q⟩)
end Deriv
end ATLRabin.Mixed
