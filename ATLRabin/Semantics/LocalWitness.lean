import ATLRabin.Semantics.MarkForcing

/-! # Reading a native witness formula

This is an iff for arbitrary interpretations of all old and fresh atoms,
including interpretations in which the witness formula fails. The two
signs have distinct modes and marks; every reachable origin resets them.
-/

namespace ATLRabin.Witness
open Game Separation
universe u v
variable {k : Nat} {A L : Type} [DecidableEq L] {X : Type u}

def combine {J B : Type} (ps : L→State k B) (mark : J→State k B) : Sum L J → State k B
  | .inl i => ps i | .inr m => mark m

noncomputable def enter (d : Dir L) (g : CGS.{u,v} k X) {B : Type} (ps : L→State k B) (V : B→X→Prop) :=
  fun x => Monitor.init (Monitor.closure d.pairs) (letter g ps V x)
noncomputable def delta (d : Dir L) (g : CGS.{u,v} k X) {B : Type} (ps : L→State k B) (V : B→X→Prop) :=
  fun m x => Monitor.update (Monitor.closure d.pairs) m (letter g ps V x)

theorem running (d : Dir L) (g : CGS.{u,v} k X) {B} (ps : L→State k B) (V : B→X→Prop) (xs : Stream X) :
    Reaction.memory (delta d g ps V) (enter d g ps V) xs =
      Monitor.run (Monitor.closure d.pairs) (fun n=>letter g ps V (xs n)) := by
  funext n; induction n with | zero => rfl | succ n ih => exact congrArg (fun m=>delta d g ps V m (xs (n+1))) ih

theorem kappa_path (d : Dir L) (g : CGS.{u,v} k X) {B} (ps : L→State k B) (V : B→X→Prop)
    (mark : Pos d → State k B) (xs : Stream X) :
    g.PathSat V (pathOf (combine ps mark) (Monitor.kappa d)) xs 0 ↔
      ∀ n,g.StateSat V (mark (Reaction.memory (delta d g ps V) (enter d g ps V) xs n)) (xs (n+1)) := by
  let w := fun n=>letter g ps V (xs n)
  let q := fun m n=>g.StateSat V (mark m) (xs n)
  rw [pathOf_iff,running]
  apply Iff.trans _ (Monitor.kappa_correct d w q)
  apply Iff.of_eq; apply congrFun; apply Dir.valuation_congr
  intro i n; cases i with
  | inl i => change g.StateSat V (ps i) (xs n) ↔ letter g ps V (xs n) i =true; simp [letter]
  | inr => rfl

variable (f : Dir L) (g : CGS.{u,v} k X) (c : Coalition k) (eta : State k A) (ps : L→State k A)

def Original (V : A→X→Prop) (x : X) := g.StateSat V (G f c eta ps) x
abbrev ν (i : L) : State k (Vocabulary f A) := embed f (ps i)

structure Local (V : Vocabulary f A → X → Prop) (root : X) : Prop where
  positive : ∀ y,g.Reach root y → ∀ m,∃ a : g.Move c.members y,∀ z,g.Realizes c.members a z → V (.inr (.inl m)) z
  negative : ∀ y,g.Reach root y → ∀ m,∀ a : g.Move c.members y,∃ z,g.Realizes c.members a z ∧ V (.inr (.inr m)) z
  whenTrue : ∀ y,g.Reach root y → g.StateSat V (embed f eta) y →
    ∀ xs,xs 0=y → g.PathLegal xs →
    (∀ n,V (.inr (.inl (Reaction.memory (delta f g (ν f ps) V) (enter f g (ν f ps) V) xs n))) (xs (n+1))) →
    g.PathSat V (pathOf (ν f ps) f) xs 0
  whenFalse : ∀ y,g.Reach root y → ¬g.StateSat V (embed f eta) y →
    ∀ xs,xs 0=y → g.PathLegal xs →
    (∀ n,V (.inr (.inr (Reaction.memory (delta f.neg g (ν f ps) V) (enter f.neg g (ν f ps) V) xs n))) (xs (n+1))) →
    ¬g.PathSat V (pathOf (ν f ps) f) xs 0

theorem E_iff (V : Vocabulary f A → X → Prop) (x : X) :
    g.StateSat V (E f c eta ps) x ↔ Local f g c eta ps V x := by
  let pp := (Monitor.vectors (Monitor.closure f.pairs).length).map (fun m => State.P c (plus f (A:=A) m))
  let nn := (Monitor.vectors (Monitor.closure f.neg.pairs).length).map (fun m => State.D c (minus f (A:=A) m))
  let psi := pathOf (ν f ps) f
  let kp := pathOf (posParams f ps) (Monitor.kappa f)
  let km := pathOf (negParams f ps) (Monitor.kappa f.neg)
  have ep : posParams f ps = combine (ν f ps) (plus f) := by funext i; cases i <;> rfl
  have en : negParams f ps = combine (ν f ps) (minus f) := by funext i; cases i <;> rfl
  have pk (xs : Stream X) := kappa_path f g (ν f ps) V (plus f) xs
  have mk (xs : Stream X) := kappa_path f.neg g (ν f ps) V (minus f) xs
  simp only [←ep] at pk; simp only [←en] at mk
  let pos := (embed f eta).imp (State.all (kp.imp psi))
  let neg := (embed f eta).neg.imp (State.all (km.imp psi.neg))
  change (g.StateSat V (CGS.AG (conjunction pp)) x ∧ g.StateSat V (CGS.AG (conjunction nn)) x ∧
    g.StateSat V (CGS.AG (pos.and neg)) x) ↔ _
  rw [g.sat_AG,g.sat_AG,g.sat_AG]
  constructor
  · rintro ⟨p,n,side⟩
    constructor
    · intro y reach m
      apply (g.sat_P V c (plus f m) y).mp
      exact (conjunction_iff g ..).mp (p y reach) _ (List.mem_map.mpr ⟨m,Monitor.vectors_full _,rfl⟩)
    · intro y reach m
      apply (g.sat_D V c (minus f m) y).mp
      exact (conjunction_iff g ..).mp (n y reach) _ (List.mem_map.mpr ⟨m,Monitor.vectors_full _,rfl⟩)
    · intro y reach et xs st leg all
      have imp := (g.state_imp ..).mp (side y reach).1 et
      have path := (g.all_iff ..).mp imp xs st leg
      exact (g.path_imp ..).mp path ((pk xs).mpr all)
    · intro y reach et xs st leg all
      have imp := (g.state_imp ..).mp (side y reach).2 et
      have path := (g.all_iff ..).mp imp xs st leg
      exact (g.path_imp ..).mp path ((mk xs).mpr all)
  · intro L
    refine ⟨?_,?_,?_⟩
    · intro y reach; apply (conjunction_iff g ..).mpr; intro a mem
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem; exact (g.sat_P ..).mpr (L.positive y reach m)
    · intro y reach; apply (conjunction_iff g ..).mpr; intro a mem
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem; exact (g.sat_D ..).mpr (L.negative y reach m)
    · intro y reach
      constructor
      · apply (g.state_imp ..).mpr; intro et; apply (g.all_iff ..).mpr; intro xs st leg
        apply (g.path_imp ..).mpr; intro applicable
        exact L.whenTrue y reach et xs st leg ((pk xs).mp applicable)
      · apply (g.state_imp ..).mpr; intro et; apply (g.all_iff ..).mpr; intro xs st leg
        apply (g.path_imp ..).mpr; intro applicable
        exact L.whenFalse y reach et xs st leg ((mk xs).mp applicable)

end ATLRabin.Witness
