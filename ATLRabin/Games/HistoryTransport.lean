import ATLRabin.Games.ReactionGame

/-! # Strategy transport on finite histories (manuscript Lemma 6.1)

Read `Reaction.world_game`: pure strategies depend on world histories on
one side and the full visible pick/reply history on the other. In the
reverse direction we reconstruct the coalition's *own* previous moves.
Projecting away this information before reconstruction would be invalid. -/

namespace ATLRabin.Reaction
open Game
universe u v t
variable {X : Type u} {C : Type v} {M : Type t}
variable (D : Reaction X C) (τ : M → X → M) (ι : X → M)

theorem history_succ (xs : Stream X) (ms : Stream M) (cs : Stream C) (n : Nat) :
    past [] (encode xs ms cs) (2*(n+1)) =
      .reply (xs n) (ms n) (cs n) :: .pick (xs n) (ms n) :: past [] (encode xs ms cs) (2*n) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,past,past,encode_odd,encode_even]

theorem strip_history (xs : Stream X) (ms : Stream M) (cs : Stream C) (n : Nat) :
    Vertex.strip (past [] (encode xs ms cs) (2*n)) = past [] xs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ]; exact congrArg (List.cons (xs n)) ih

theorem pick_owns (coal : Bool) (x : X) (m : M) : (D.arena τ coal).owns coal (.pick x m) := rfl

theorem reply_not_owns (coal : Bool) (x : X) (m : M) (c : C) :
    ¬ (D.arena τ coal).owns coal (.reply x m c) := by
  change ¬ (!coal) = coal; cases coal <;> decide

def fromWorld (p : WorldPolicy X C) : Policy (Vertex X C M) :=
  fun h v => match v with
  | .pick x m => .reply x m (p (Vertex.strip h) x)
  | .reply x m _ => .pick x m

theorem fromWorld_legal (coal : Bool) {p : WorldPolicy X C} (hp : D.Legal p) :
    (D.arena τ coal).Legal coal (fromWorld p) := by
  intro h z _ own; cases z with
  | pick x m => exact ⟨hp _ _,rfl,rfl,hp _ _⟩
  | reply x m c => exact (D.reply_not_owns τ coal x m c own).elim

/-- This history transformer is defined even for off-strategy histories.
Actions are read from the globally legal graph policy on pick vertices. -/
noncomputable def rebuild (p : Policy (Vertex X C M)) :
    List X → X → M × List (Vertex X C M)
  | [], x => (ι x,[])
  | y::h, x =>
    let (m,l) := rebuild p h y
    let c := (p l (.pick y m)).action D
    (τ m x, .reply y m c :: .pick y m :: l)

noncomputable def toWorld (p : Policy (Vertex X C M)) : WorldPolicy X C :=
  fun h x =>
    let (m,l) := D.rebuild τ ι p h x
    (p l (.pick x m)).action D

theorem selected {coal} {p : Policy (Vertex X C M)} (hp : (D.arena τ coal).Legal coal p) (l x m) :
    p l (.pick x m) = .reply x m ((p l (.pick x m)).action D) ∧
      D.available x ((p l (.pick x m)).action D) := by
  obtain ⟨c,eq,leg⟩ := D.from_pick τ (hp l (.pick x m) trivial rfl)
  rw [eq]; exact ⟨rfl,leg⟩

theorem toWorld_legal {coal} {p : Policy (Vertex X C M)} (hp : (D.arena τ coal).Legal coal p) :
    D.Legal (D.toWorld τ ι p) := by
  intro h x
  exact (D.selected τ hp _ x _).2

theorem rebuild_history (p : Policy (Vertex X C M)) (xs : Stream X) :
    let ms := memory τ ι xs
    let cs := fun n => D.toWorld τ ι p (past [] xs n) (xs n)
    ∀ n, D.rebuild τ ι p (past [] xs n) (xs n) = (ms n,past [] (encode xs ms cs) (2*n)) := by
  dsimp only
  let ms := memory τ ι xs
  let cs := fun n => D.toWorld τ ι p (past [] xs n) (xs n)
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    change D.rebuild τ ι p (xs n :: past [] xs n) (xs (n+1)) =
      (ms (n+1),past [] (encode xs ms cs) (2*(n+1)))
    rw [rebuild,ih,history_succ]
    have act : cs n = (p (past [] (encode xs ms cs) (2*n)) (.pick (xs n) (ms n))).action D := by
      dsimp only [cs,toWorld]; rw [ih]; rfl
    rw [act]; rfl

theorem toWorld_follows {coal} {p : Policy (Vertex X C M)} (hp : (D.arena τ coal).Legal coal p)
    (xs : Stream X) :
    let ms := memory τ ι xs
    let cs := fun n => D.toWorld τ ι p (past [] xs n) (xs n)
    (D.arena τ coal).Uses coal p [] (encode xs ms cs) := by
  dsimp only
  let ms := memory τ ι xs
  let cs := fun n => D.toWorld τ ι p (past [] xs n) (xs n)
  let w := encode xs ms cs
  change (D.arena τ coal).Uses coal p [] w
  intro j own; rcases parity_cases j with ⟨n,rfl⟩|⟨n,rfl⟩
  · change encode xs ms cs (2*n+1) = p (past [] w (2*n)) (encode xs ms cs (2*n))
    rw [encode_even,encode_odd]
    have eq : cs n = (p (past [] w (2*n)) (.pick (xs n) (ms n))).action D := by
      dsimp only [cs,toWorld]; rw [D.rebuild_history τ ι p xs n]
    rw [eq]; exact (D.selected τ hp _ _ _).1.symm
  · have z : w (2*n+1) = .reply (xs n) (ms n) (cs n) := encode_odd .. 
    exact (D.reply_not_owns τ coal _ _ _ (z ▸ own)).elim

def GameCan (coal : Bool) (J : Stream (Vertex X C M) → Prop) (x : X) : Prop :=
  ∃ p, (D.arena τ coal).Legal coal p ∧ ∀ w, w 0=.pick x (ι x) →
    (D.arena τ coal).Play w → (D.arena τ coal).Uses coal p [] w → J w

/-- A payoff compatible with the deterministic monitor is won from exactly
the same initial world in the two presentations. No game determinacy is
assumed, and no positional restriction is imposed on either policy. -/
theorem world_game (coal : Bool) (P : Stream X → Prop) (J : Stream (Vertex X C M) → Prop)
    (trace : ∀ xs cs, J (encode xs (memory τ ι xs) cs) ↔ P xs) (x : X) :
    D.Can P x ↔ D.GameCan τ ι coal J x := by
  constructor
  · rintro ⟨q,legal,win⟩
    refine ⟨fromWorld q,D.fromWorld_legal τ coal legal,?_⟩
    intro w start play uses
    obtain ⟨xs,ms,cs,sx,sm,ew,_,post,upd⟩ := D.decompose τ start play
    subst w
    have modes : ms = memory τ ι xs := by
      funext n; induction n with
      | zero => simpa [memory,sx] using sm
      | succ n ih => rw [upd,ih]; rfl
    subst ms
    apply (trace xs cs).mpr
    apply win xs sx; intro n
    have use := uses (2*n) (show (D.arena τ coal).owns coal
      (encode xs (memory τ ι xs) cs (2*n)) by rw [encode_even]; rfl)
    rw [encode_odd,encode_even] at use
    have cv := congrArg (Vertex.action D) use
    change cs n = q (Vertex.strip (past [] (encode xs (memory τ ι xs) cs) (2*n))) (xs n) at cv
    rw [strip_history] at cv; rw [←cv]; exact post n
  · rintro ⟨p,legal,win⟩
    let q := D.toWorld τ ι p
    refine ⟨q,D.toWorld_legal τ ι legal,?_⟩
    intro xs start outcome
    let cs (n : Nat) := q (past [] xs n) (xs n)
    let ms := memory τ ι xs
    apply (trace xs cs).mp; apply win
    · change encode xs ms cs (2*0) = _
      rw [encode_even]; change Vertex.pick (C:=C) (xs 0) (ι (xs 0)) = _; rw [start]
    · exact D.encode_play τ coal (fun _ => D.toWorld_legal τ ι legal _ _) outcome (fun _ => rfl)
    · exact D.toWorld_follows τ ι legal xs

end ATLRabin.Reaction
