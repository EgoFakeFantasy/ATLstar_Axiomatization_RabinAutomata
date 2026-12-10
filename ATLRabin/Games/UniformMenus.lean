import ATLRabin.Games.ConcurrentRabin

/-! # Uniform local successor menus (manuscript equations 5 and 6)

The positive menu is the entire outcome set of one available coalition
action. The negative menu is the union of one contingent response for
each available coalition action. Every infinite path through that union
is certified by a single positional responding policy. -/

namespace ATLRabin.Reaction
open Game
universe u v t
variable {X : Type u} {C : Type v} {M : Type t}
variable (D : Reaction X C) (τ : M → X → M) (ι : X → M) (R : Rabin M)

def Follows (S : X → M → X → Prop) (xs : Stream X) : Prop :=
  ∀ n, S (xs n) (memory τ ι xs n) (xs (n+1))

theorem positive_menus (palette : List M) (full : ∀ m, m ∈ palette) :
    ∃ choose : X → M → C, (∀ x m, D.available x (choose x m)) ∧
      ∀ x, D.Can (fun xs => R.Accepts id (memory τ ι xs)) x →
        ∀ xs, xs 0 = x → Follows τ ι (fun a m z => D.post a (choose a m) z) xs →
          R.Accepts id (memory τ ι xs) := by
  let A := D.arena τ true
  let W := R.objective (Vertex.mode : Vertex X C M → M)
  obtain ⟨f,leg,safe⟩ := (R.positional_determinacy Vertex.mode A palette (fun y _ => full y.mode)).2
  let c (x : X) (m : M) := (f (.pick x m)).action D
  have selected (x m) : f (.pick x m) = .reply x m (c x m) ∧ D.available x (c x m) :=
    D.selected τ (p := fun _ => f) leg [] x m
  refine ⟨c,fun x m => (selected x m).2,?_⟩
  intro x wins xs start path
  let ms := memory τ ι xs
  let cs (n) := c (xs n) (ms n)
  let w := encode xs ms cs
  have win := (D.positive_game τ ι R x).mp wins
  have initial : w 0 = .pick x (ι x) := by change Vertex.pick (C:=C) (xs 0) (ι (xs 0)) = _; rw [start]
  have legal := D.encode_play τ true (xs:=xs) (ms:=ms) (cs:=cs) (fun n => (selected _ _).2) path (fun _ => rfl)
  apply (encode_accepts R xs ms cs).mp
  apply (safe (.pick x (ι x)) trivial win).2 w initial legal
  intro n own; rcases parity_cases n with ⟨i,rfl⟩|⟨i,rfl⟩
  · change encode xs ms cs (2*i+1) = f (encode xs ms cs (2*i))
    rw [encode_odd,encode_even]; exact (selected _ _).1.symm
  · change (D.arena τ true).owns true (encode xs ms cs (2*i+1)) at own
    rw [encode_odd] at own; exact (D.reply_not_owns τ true _ _ _ own).elim

theorem negative_menus (palette : List M) (full : ∀ m, m ∈ palette) :
    ∃ respond : X → M → C → X,
      (∀ x m c, D.available x c → D.post x c (respond x m c)) ∧
      ∀ x, (¬D.Can (fun xs => ¬R.Accepts id (memory τ ι xs)) x) →
        ∀ xs, xs 0 = x →
          Follows τ ι (fun a m z => ∃ c, D.available a c ∧ respond a m c = z) xs →
          R.Accepts id (memory τ ι xs) := by
  classical
  let A := D.arena τ false
  let W := R.objective (Vertex.mode : Vertex X C M → M)
  obtain ⟨f,leg,safe⟩ := (R.positional_determinacy Vertex.mode A palette (fun y _ => full y.mode)).2
  let respond (x : X) (m : M) (c : C) := (f (.reply x m c)).world
  have selected (x m c) (ok : D.available x c) :
      f (.reply x m c) = .pick (respond x m c) (τ m (respond x m c)) ∧ D.post x c (respond x m c) := by
    obtain ⟨z,eq,post⟩ := D.from_reply τ (leg [] (.reply x m c) ok rfl)
    have vz : respond x m c = z := congrArg Vertex.world eq
    rw [vz]; exact ⟨eq,post⟩
  refine ⟨respond,fun x m c ok => (selected x m c ok).2,?_⟩
  intro x loses xs start path
  let ms := memory τ ι xs
  let cs (n) := (path n).choose
  have flags (n) : D.available (xs n) (cs n) ∧ respond (xs n) (ms n) (cs n) = xs (n+1) :=
    (path n).choose_spec
  have edges (n) : D.post (xs n) (cs n) (xs (n+1)) := (flags n).2 ▸ (selected _ _ _ (flags n).1).2
  let w := encode xs ms cs
  have win := (D.negative_game τ ι R palette full x).mp loses
  have initial : w 0 = .pick x (ι x) := by change Vertex.pick (C:=C) (xs 0) (ι (xs 0)) = _; rw [start]
  have legal := D.encode_play τ false (xs:=xs) (ms:=ms) (cs:=cs) (fun n => (flags n).1) edges (fun _ => rfl)
  apply (encode_accepts R xs ms cs).mp
  apply (safe (.pick x (ι x)) trivial win).2 w initial legal
  intro n own; rcases parity_cases n with ⟨i,rfl⟩|⟨i,rfl⟩
  · change A.owns true (encode xs ms cs (2*i)) at own
    rw [encode_even] at own; exact Bool.noConfusion own
  · change encode xs ms cs (2*i+1+1) = f (encode xs ms cs (2*i+1))
    rw [show 2*i+1+1=2*(i+1) by omega,encode_even,encode_odd]
    exact ((flags i).2 ▸ (selected _ _ _ (flags i).1).1).symm

end ATLRabin.Reaction
