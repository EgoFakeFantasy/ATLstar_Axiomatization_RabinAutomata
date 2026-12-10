import ATLRabin.Calculus.StrategicAuxiliary

/-! # Finite substitution data for the fixed-alphabet proof calculus

A finite list interprets the atoms below its length; outside it, the
substitution returns truth. Restricting a world substitution to the
atoms actually inspected leaves the substituted formula unchanged. -/
namespace ATLRabin.Mixed.Fixed
namespace FinSub
variable {k : Nat}
def bound : F k Nat → Nat
  | .atom j => j+1 | .top => 0
  | .neg p | .next p | .ex p | .ability _ p => bound p
  | .and p q | .until p q => max (bound p) (bound q)
def ctBound : CT.F → Nat
  | .atom j => j+1 | .top => 0
  | .neg p | .next p | .ex p => ctBound p
  | .and p q | .until p q => max (ctBound p) (ctBound q)
theorem subst_ext (p : F k Nat) {f h : Nat → F k Nat}
    (eq : ∀ j, j < bound p → f j=h j) : p.subst f=p.subst h := by
  induction p with
  | atom j => exact eq j (Nat.lt_succ_self j)
  | top => rfl
  | neg p ih | next p ih | ex p ih | ability _ p ih => simp only [F.subst,ih eq]
  | and p q ih jh | «until» p q ih jh =>
    have l := ih (fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_left ..)))
    have r := jh (fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_right ..)))
    simp only [F.subst,l,r]
theorem ctl_ext {A : Type} (p : CT.F) {f h : Nat → F k A}
    (eq : ∀ j, j < ctBound p → f j=h j) : F.ctl f p=F.ctl h p := by
  induction p with
  | atom j => exact eq j (Nat.lt_succ_self j)
  | top => rfl
  | neg p ih | next p ih | ex p ih => simp only [F.ctl,ih eq]
  | and p q ih jh | «until» p q ih jh =>
    have l := ih (fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_left ..)))
    have r := jh (fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_right ..)))
    simp only [F.ctl,l,r]
def crop (n : Nat) (f : Nat → F k Nat) := List.ofFn fun i : Fin n => f i.val
theorem read_crop (f : Nat→F k Nat) {n j} (below : j<n) : F.read (crop n f) j=f j := by
  simp [crop,F.read,below]
theorem world_crop {f : Nat → F k Nat} (h : ∀j,(f j).World) (n) :
    ∀u,u∈crop n f → u.World := by
  intro u hu; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hu; exact h _
/-- The auxiliary-automaton guard reads only finitely many old names;
fresh marks stand for the very same states before and after restriction. -/
theorem guard_crop (D : CT.AAData) (f : Nat → F k Nat) :
    Aux.guard D (F.read (crop (ctBound D.theta) f))=Aux.guard D f := by
  apply ctl_ext
  intro j below; unfold Aux.slot
  split
  · rfl
  · rw [read_crop f below]
end FinSub
end ATLRabin.Mixed.Fixed
