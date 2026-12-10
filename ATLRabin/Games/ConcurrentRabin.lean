import ATLRabin.Games.HistoryTransport

/-! # Positive and negative reaction games

The positive monitor is won by a coalition; the *independent negative*
monitor is won by the responding side. `negative_game` never replaces
a contingent response by a precommitted opposing coalition move. -/

namespace ATLRabin.Reaction
open Game
universe u v t
variable {X : Type u} {C : Type v} {M : Type t}
variable (D : Reaction X C) (τ : M → X → M) (ι : X → M) (R : Rabin M)

theorem often_double {p : Nat → Prop} : Often (fun n => p (n/2)) ↔ Often p := by
  constructor
  · intro h k; obtain ⟨n,le,hit⟩ := h (2*k); exact ⟨n/2,by omega,hit⟩
  · intro h k; obtain ⟨n,le,hit⟩ := h k; exact ⟨2*n,by omega,by simpa using hit⟩

theorem encode_mode (xs : Stream X) (ms : Stream M) (cs : Stream C) (n : Nat) :
    (encode xs ms cs n).mode = ms (n/2) := by
  rcases parity_cases n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [encode_even,show 2*k/2=k by omega]; rfl
  · rw [encode_odd,show (2*k+1)/2=k by omega]; rfl

theorem encode_accepts (xs : Stream X) (ms : Stream M) (cs : Stream C) :
    R.Accepts Vertex.mode (encode xs ms cs) ↔ R.Accepts id ms := by
  unfold Rabin.Accepts; simp only [encode_mode,id_eq]
  apply exists_congr; intro i; apply and_congr
  · exact often_double (p := fun n => R.hit i (ms n))
  · exact not_congr (often_double (p := fun n => R.avoid i (ms n)))

/-- Exact world-history equivalence for the monitor's acceptance language. -/
theorem positive_game (x : X) :
    D.Can (fun xs => R.Accepts id (memory τ ι xs)) x ↔
      (D.arena τ true).Wins true (R.objective Vertex.mode) (.pick x (ι x)) :=
  D.world_game τ ι true _ _ (fun xs cs => encode_accepts R xs (memory τ ι xs) cs) x

theorem negative_game (palette : List M) (allModes : ∀ m : M, m ∈ palette) (x : X) :
    (¬D.Can (fun xs => ¬R.Accepts id (memory τ ι xs)) x) ↔
      (D.arena τ false).Wins true (R.objective Vertex.mode) (.pick x (ι x)) := by
  have transfer : D.Can (fun xs => ¬R.Accepts id (memory τ ι xs)) x ↔
      (D.arena τ false).Wins false (R.objective Vertex.mode) (.pick x (ι x)) :=
    D.world_game τ ι false _ _ (fun xs cs => not_congr (encode_accepts R xs (memory τ ι xs) cs)) x
  have det := (R.positional_determinacy Vertex.mode (D.arena τ false) palette (fun v _ => allModes v.mode)).1
    (.pick x (ι x)) trivial
  exact (not_congr transfer).trans det.symm

end ATLRabin.Reaction

namespace ATLRabin
open Game
universe u v
/-- Concurrent game form, with an arbitrary, nonempty dependent action
type at every agent and world. The coalition chooses a simultaneous
partial joint move, not an order of individual commitments. -/
structure CGS (k : Nat) (X : Type u) where
  Act : X → Fin k → Type v
  action : ∀ x i, Nonempty (Act x i)
  delta : (x : X) → ((i : Fin k) → Act x i) → X

namespace CGS
variable {k : Nat} {X : Type u} (G : CGS.{u,v} k X) (C : Fin k → Prop)
abbrev Move (x : X) := (i : {i : Fin k // C i}) → G.Act x i.val
abbrev Strategy := (h : List X) → (x : X) → G.Move C x

def Realizes {x : X} (c : G.Move C x) (z : X) : Prop :=
  ∃ a : (i : Fin k) → G.Act x i, (∀ i : {j : Fin k // C j}, a i.val = c i) ∧ G.delta x a = z

def Outcomes (p : G.Strategy C) (xs : Stream X) : Prop :=
  ∀ n, G.Realizes C (p (past [] xs n) (xs n)) (xs (n+1))

def Can (P : Stream X → Prop) (x : X) : Prop :=
  ∃ p : G.Strategy C, ∀ xs, xs 0=x → G.Outcomes C p xs → P xs

noncomputable def fill (x : X) (c : G.Move C x) : (i : Fin k) → G.Act x i := by
  classical exact fun i => if h : C i then c ⟨i,h⟩ else Classical.choice (G.action x i)

theorem fill_realizes (x : X) (c : G.Move C x) : G.Realizes C c (G.delta x (G.fill C x c)) := by
  refine ⟨_,?_,rfl⟩; intro ⟨i,h⟩; simp [fill,h]

abbrev Tagged := (x : X) × G.Move C x

/-- The first component of a tagged action is forced to equal the
current world; no inactive-world action tables are visible to the rival. -/
def reactions : Reaction X (G.Tagged C) where
  available x c := c.1 = x
  post x c z := ∃ eq : c.1 = x, G.Realizes C (eq ▸ c.2) z
  hasAction x := ⟨⟨x,fun i => Classical.choice (G.action x i.val)⟩,rfl⟩
  hasReply x c eq := ⟨_,eq,G.fill_realizes C x (eq ▸ c.2)⟩

/-- This identification accounts for *all* joint profile completions,
including mutually indistinguishable actions leading to the same world. -/
theorem reaction_can (P : Stream X → Prop) (x : X) : G.Can C P x ↔ (G.reactions C).Can P x := by
  constructor
  · rintro ⟨q,win⟩
    let p : Reaction.WorldPolicy X (G.Tagged C) := fun h y => ⟨y,q h y⟩
    refine ⟨p,fun _ _ => rfl,?_⟩
    intro xs start outcome; apply win xs start; intro n
    obtain ⟨eq,step⟩ := outcome n
    exact step
  · rintro ⟨p,legal,win⟩
    let q : G.Strategy C := fun h y => (legal h y : (p h y).1=y) ▸ (p h y).2
    refine ⟨q,?_⟩
    intro xs start outcome; apply win xs start; intro n
    exact ⟨legal _ _,outcome n⟩

theorem positive_Rabin_game {M : Type} (τ : M → X → M) (ι : X → M) (R : Rabin M) (x : X) :
    G.Can C (fun xs => R.Accepts id (Reaction.memory τ ι xs)) x ↔
      ((G.reactions C).arena τ true).Wins true (R.objective Reaction.Vertex.mode) (.pick x (ι x)) :=
  (G.reaction_can C _ x).trans ((G.reactions C).positive_game τ ι R x)

theorem negative_Rabin_game {M : Type} (τ : M → X → M) (ι : X → M) (R : Rabin M)
    (palette : List M) (full : ∀ m, m ∈ palette) (x : X) :
    (¬G.Can C (fun xs => ¬R.Accepts id (Reaction.memory τ ι xs)) x) ↔
      ((G.reactions C).arena τ false).Wins true (R.objective Reaction.Vertex.mode) (.pick x (ι x)) :=
  (not_congr (G.reaction_can C _ x)).trans ((G.reactions C).negative_game τ ι R palette full x)

end CGS
end ATLRabin
