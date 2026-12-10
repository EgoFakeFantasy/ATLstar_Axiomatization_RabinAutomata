import ATLRabin.Calculus.FixedCalculus

/-! # Main theorems: Rabin-automata axiomatization of original future ATL*

The user-facing endpoint has precisely the original two sorts, alphabet
`Nat`, a finite nonempty player set `Fin (players + 1)`, arbitrary
nonempty local action sets, deterministic simultaneous transition, and
pure full world-history strategies. A pointed game is nonempty because
it has a root. Finiteness of an action domain is not assumed in validity.
-/
namespace ATLRabin.Paper
open Game Mixed

/-- A finite derivation; the alphabet remains Nat also inside GE and AA. -/
abbrev Provable (s : State (players+1) Nat) := Fixed.Proof (players+1) true (Mixed.state s)

/-- Original semantic validity on all pointed games at the displayed
universe levels. Path truth is delegated to the original strategic syntax. -/
def Valid.{u,v} (s : State (players+1) Nat) := ∀{X : Type u} (g : CGS.{u,v} (players+1) X)
  (V : Nat→X→Prop) (atWorld : X),g.StateSat V s atWorld

def FiniteModel (s : State (players+1) Nat) := ∃ (X : Type) (g : CGS.{0,0} (players+1) X)
  (V : Nat→X→Prop) (root : X),CGS.FiniteWorlds (X:=X) ∧ g.FiniteActions ∧ g.StateSat V s root

/-- Soundness is universe-polymorphic, including infinite worlds/actions. -/
theorem soundness (s : State (players+1) Nat) (d : Provable s) : Valid.{u,v} s := by
  have hd : Mixed.Valid.{u,v} (Mixed.state s) := Mixed.sound (Rule.reliable (players+1)) (Fixed.Proof.toMixed (0:Fin (players+1)) d)
  intro X g V x; obtain ⟨w,st,legal⟩:=g.has_path x
  exact st ▸ (original_state g V s w 0).mp (hd g V w legal 0)

/-- Theorem 7, finite model form. No hypothesis about a table, compiler,
certificate, game solution, witness, or other completeness result. -/
theorem finite_model_of_consistent (s : State (players+1) Nat) (consistent : ¬Provable s.neg) : FiniteModel s := by
  have h : ¬Deriv (Rule.full (players+1)) (Mixed.state s).neg := fun proof=>
    consistent ((Fixed.Proof.iff_mixed (0:Fin (players+1))).mpr proof)
  obtain ⟨X,g,V,worlds,actions,w,_,holds⟩:=Mixed.finite_full (0:Fin (players+1)) (Mixed.state s) (state_world s) h
  exact ⟨X,g,V,w 0,worlds,actions,(original_state g V s w 0).mp holds⟩

/-- Every ordinary finite or infinite pointed game in Type 0 suffices to
test validity; any failure in *any* universe already has a small finite
countermodel, by the two adjacent theorems. -/
theorem completeness (s : State (players+1) Nat) : Provable s ↔ Valid.{0,0} s := by
  refine ⟨soundness s,?_⟩; intro valid
  apply (Fixed.Proof.iff_mixed (0:Fin (players+1))).mpr
  apply (full_completeness (0:Fin (players+1)) _ (state_world s)).mpr
  exact fun g V w _ i=>(original_state g V s w i).mpr (valid g V (w i))

/-- Conversely to finite model existence: consistency has no hidden
relative assumptions. -/
theorem consistent_iff_finite (s : State (players+1) Nat) : (¬Provable s.neg) ↔ FiniteModel s := by
  refine ⟨finite_model_of_consistent s,?_⟩; rintro ⟨_,g,V,x,_,_,sat⟩ pr
  exact soundness s.neg pr g V x sat
theorem finite_countermodel (s : State (players+1) Nat) (fails : ¬Valid.{u,v} s) : FiniteModel s.neg := by
  apply finite_model_of_consistent; intro d
  have proof := Fixed.Proof.toMixed (0:Fin (players+1)) d
  have ds : Deriv (Rule.full (players+1)) (Mixed.state s) := Deriv.lift proof (by change ∀v,¬¬F.br v (Mixed.state s)→F.br v (Mixed.state s); simp)
  exact fails (soundness s ((Fixed.Proof.iff_mixed (0:Fin (players+1))).mpr ds))

/-- Theorem 5 in the *fixed* natural-number alphabet; the input may even
be a path formula when only CTL* and one-step abilities are used. -/
theorem next_completeness {players : Nat} (p : Mixed.F (players+1) Nat) (next : p.NextOnly) :
    Fixed.Proof (players+1) false p ↔ Mixed.Valid.{0,0} p :=
  (Fixed.Proof.iff_mixed (0:Fin (players+1))).trans (Mixed.next_completeness (0:Fin (players+1)) p next)

end ATLRabin.Paper
