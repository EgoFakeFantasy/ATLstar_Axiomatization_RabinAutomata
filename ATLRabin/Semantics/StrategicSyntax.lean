import ATLRabin.Games.ConcurrentRabin

/-! # The two syntactic sorts and original ATL* truth

`StateSat` gives the ordinary future language with pure perfect-information
strategies, and `PathSat` interprets U inclusively on the right. Each
nested strategic subformula starts its own strategy at its current world;
there is no strategy context or auxiliary proposition in the language. -/

namespace ATLRabin
open Game
abbrev Coalition (k : Nat) := Fin k → Bool
namespace Coalition
def members {k} (c : Coalition k) (i : Fin k) := c i = true
def empty (k) : Coalition k := fun _ => false
def grand (k) : Coalition k := fun _ => true
instance decEq (k : Nat) : DecidableEq (Coalition k) := fun a b =>
  if h : ∀ i,a i=b i then isTrue (funext h) else isFalse (fun e=>h (fun i=>congrFun e i))
end Coalition

mutual
  inductive State (k : Nat) (A : Type) where
    | atom : A → State k A
    | top : State k A
    | neg : State k A → State k A
    | and : State k A → State k A → State k A
    | can : Coalition k → Path k A → State k A
  inductive Path (k : Nat) (A : Type) where
    | state : State k A → Path k A
    | neg : Path k A → Path k A
    | and : Path k A → Path k A → Path k A
    | next : Path k A → Path k A
    | until : Path k A → Path k A → Path k A
end

mutual
  def State.rename {k A B} (map : A → B) : State k A → State k B
    | .atom p => .atom (map p) | .top => .top | .neg a => .neg (State.rename map a)
    | .and a b => .and (State.rename map a) (State.rename map b)
    | .can c a => .can c (Path.rename map a)
  def Path.rename {k A B} (map : A → B) : Path k A → Path k B
    | .state a => .state (State.rename map a) | .neg a => .neg (Path.rename map a)
    | .and a b => .and (Path.rename map a) (Path.rename map b)
    | .next a => .next (Path.rename map a) | .until a b => .until (Path.rename map a) (Path.rename map b)
end

namespace State
def imp {k A} (a b : State k A) := (a.and b.neg).neg
def iffF {k A} (a b : State k A) := (a.imp b).and (b.imp a)
def all {k A} (p : Path k A) := can (Coalition.empty k) p
def P {k A} (c : Coalition k) (s : State k A) := can c (.next (.state s))
def D {k A} (c : Coalition k) (s : State k A) := (P c s.neg).neg
end State
namespace Path
def imp {k A} (a b : Path k A) := (a.and b.neg).neg
def always {k A} (a : Path k A) := (Path.until (.state .top) a.neg).neg
end Path

namespace CGS
universe u v
variable {k : Nat} {X : Type u} (G : CGS.{u,v} k X)
def Step (x y : X) : Prop := ∃ a, G.delta x a=y
def PathLegal (xs : Stream X) : Prop := ∀ n,G.Step (xs n) (xs (n+1))

theorem outcome_legal (C : Fin k → Prop) {p : G.Strategy C} {w : Stream X} (h : G.Outcomes C p w) :
    G.PathLegal w := by intro n; obtain ⟨a,_,z⟩ := h n; exact ⟨a,z⟩

theorem strategy_extends (C : Fin k → Prop) (x : X) (p : G.Strategy C) :
    ∃ xs : Stream X,xs 0=x ∧ G.Outcomes C p xs := by
  let next (v : X) (h : List X) := G.delta v (G.fill C v (p h v))
  let data : Nat → X × List X := Nat.rec (x,[]) (fun _ d=>(next d.1 d.2,d.1::d.2))
  let xs (n : Nat) := (data n).1
  have hist (n) : (data n).2=past [] xs n := by
    induction n with | zero => rfl | succ n ih => exact congrArg (List.cons (xs n)) ih
  refine ⟨xs,rfl,fun n => ?_⟩
  have eq : xs (n+1)=next (xs n) (past [] xs n) := congrArg (next (xs n)) (hist n)
  exact eq ▸ G.fill_realizes C _ _

mutual
  def StateSat (G : CGS.{u,v} k X) {A} (V : A → X → Prop) : State k A → X → Prop
    | .atom p,x => V p x | .top,_ => True | .neg a,x => ¬G.StateSat V a x
    | .and a b,x => G.StateSat V a x ∧ G.StateSat V b x
    | .can c a,x => G.Can c.members (fun xs => G.PathSat V a xs 0) x
  def PathSat (G : CGS.{u,v} k X) {A} (V : A → X → Prop) : Path k A → Stream X → Nat → Prop
    | .state f,xs,n => G.StateSat V f (xs n)
    | .neg a,xs,n => ¬G.PathSat V a xs n
    | .and a b,xs,n => G.PathSat V a xs n ∧ G.PathSat V b xs n
    | .next a,xs,n => G.PathSat V a xs (n+1)
    | .until a b,xs,n => ∃ j,n≤j ∧ G.PathSat V b xs j ∧ ∀ i,n≤i→i<j→G.PathSat V a xs i
end

theorem empty_iff (P : Stream X → Prop) (x : X) :
    G.Can (Coalition.empty k).members P x ↔ ∀ xs,xs 0=x→G.PathLegal xs→P xs := by
  let q : G.Strategy (Coalition.empty k).members := fun _ _ i => Bool.noConfusion i.property
  have all (p : G.Strategy (Coalition.empty k).members) {xs} (path : G.PathLegal xs) : G.Outcomes _ p xs := by
    intro n; obtain ⟨a,z⟩ := path n; exact ⟨a,fun i => Bool.noConfusion i.property,z⟩
  constructor
  · rintro ⟨p,win⟩ xs st legal; exact win xs st (all p legal)
  · intro every; exact ⟨q,fun xs st h=>every xs st (G.outcome_legal _ h)⟩

theorem all_iff {A} (V : A → X → Prop) (p : Path k A) (x : X) :
    G.StateSat V (State.all p) x ↔ ∀ xs,xs 0=x→G.PathLegal xs→G.PathSat V p xs 0 := G.empty_iff _ x

theorem state_imp {A} (V : A → X → Prop) (a b : State k A) (x : X) :
    G.StateSat V (a.imp b) x ↔ (G.StateSat V a x → G.StateSat V b x) := by
  change ¬(_ ∧ ¬_) ↔ _; grind
theorem path_imp {A} (V : A → X → Prop) (a b : Path k A) (xs : Stream X) (n) :
    G.PathSat V (a.imp b) xs n ↔ (G.PathSat V a xs n → G.PathSat V b xs n) := by
  change ¬(_ ∧ ¬_) ↔ _; grind
theorem state_iff {A} (V : A → X → Prop) (a b : State k A) (x : X) :
    G.StateSat V (a.iffF b) x ↔ (G.StateSat V a x ↔ G.StateSat V b x) := by
  change (_ ∧ _) ↔ _; rw [G.state_imp V a b x,G.state_imp V b a x]; grind

end CGS
end ATLRabin
