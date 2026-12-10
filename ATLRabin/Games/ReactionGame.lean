import ATLRabin.Games.PositionalDetermination

/-! # Turn-based presentation of coalition reactions

A coalition first selects an available action, then the responder selects
an allowed successor. These choices are not both visible in the original
world history. The monitor is reinitialised at each local starting world. -/

namespace ATLRabin

open Game
universe u v t
structure Reaction (X : Type u) (C : Type v) where
  available : X → C → Prop
  post : X → C → X → Prop
  hasAction : ∀ x, ∃ c, available x c
  hasReply : ∀ x c, available x c → ∃ z, post x c z

namespace Reaction
variable {X : Type u} {C : Type v} {M : Type t}

inductive Vertex (X : Type u) (C : Type v) (M : Type t)
  | pick : X → M → Vertex X C M
  | reply : X → M → C → Vertex X C M

namespace Vertex

def world : Vertex X C M → X | .pick x _ | .reply x _ _ => x
def mode : Vertex X C M → M | .pick _ m | .reply _ m _ => m
noncomputable def action (D : Reaction X C) : Vertex X C M → C
  | .reply _ _ c => c
  | .pick x _ => (D.hasAction x).choose

def strip : List (Vertex X C M) → List X
  | [] => []
  | .pick x _ :: h => x :: strip h
  | .reply _ _ _ :: h => strip h

end Vertex
variable (D : Reaction X C) (τ : M → X → M)

def step : Vertex X C M → Vertex X C M → Prop
  | .pick x m, .reply y n c => y = x ∧ n = m ∧ D.available x c
  | .reply x m c, .pick z n => D.post x c z ∧ n = τ m z
  | _, _ => False

def active : Vertex X C M → Prop
  | .pick _ _ => True | .reply x _ c => D.available x c

/-- `coal` is the label of the coalition player; it is false when the
Rabin-accepting player is the responder of the negative monitor game. -/
def arena (coal : Bool) : Arena (Vertex X C M) where
  dom := D.active
  turn | .pick _ _ => coal | .reply _ _ _ => !coal
  step := D.step τ
  serial p := by
    cases p with
    | pick x m => intro _; obtain ⟨c,h⟩ := D.hasAction x; exact ⟨.reply x m c,h,rfl,rfl,h⟩
    | reply x m c => intro hc; obtain ⟨z,h⟩ := D.hasReply x c hc; exact ⟨.pick z (τ m z),trivial,h,rfl⟩

theorem from_pick {coal x m y} (h : (D.arena τ coal).next (.pick x m) y) :
    ∃ c, y = .reply x m c ∧ D.available x c := by
  cases y with
  | pick => exact h.2.elim
  | reply z n c =>
    obtain ⟨eq,eq',ok⟩ := h.2
    exact ⟨c,by rw [eq,eq'],ok⟩

theorem from_reply {coal x m c y} (h : (D.arena τ coal).next (.reply x m c) y) :
    ∃ z, y = .pick z (τ m z) ∧ D.post x c z := by
  cases y with
  | reply => exact h.2.elim
  | pick z n => exact ⟨z,congrArg (Vertex.pick z) h.2.2,h.2.1⟩

abbrev WorldPolicy (X : Type u) (C : Type v) := List X → X → C
def Legal (p : WorldPolicy X C) := ∀ h x, D.available x (p h x)
def Outcome (p : WorldPolicy X C) (w : Stream X) :=
  ∀ n, D.post (w n) (p (past [] w n) (w n)) (w (n+1))
def Can (P : Stream X → Prop) (x : X) :=
  ∃ p, D.Legal p ∧ ∀ w, w 0 = x → D.Outcome p w → P w

def memory (ι : X → M) (xs : Stream X) : Nat → M
  | 0 => ι (xs 0) | n+1 => τ (memory ι xs n) (xs (n+1))

def weave {T : Type u} (a b : Stream T) (n : Nat) : T :=
  if n%2=0 then a (n/2) else b (n/2)

@[simp] theorem weave_even {T : Type u} (a b : Stream T) (n : Nat) :
    weave a b (2*n) = a n := by
  rw [weave,if_pos (by omega),show 2*n/2=n by omega]

@[simp] theorem weave_odd {T : Type u} (a b : Stream T) (n : Nat) :
    weave a b (2*n+1) = b n := by
  rw [weave,if_neg (by omega),show (2*n+1)/2=n by omega]

theorem parity_cases (n : Nat) : (∃ k,n=2*k) ∨ ∃ k,n=2*k+1 := by
  by_cases z : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨n/2,by omega⟩

def encode (xs : Stream X) (ms : Stream M) (cs : Stream C) : Stream (Vertex X C M) :=
  weave (fun n => .pick (xs n) (ms n)) (fun n => .reply (xs n) (ms n) (cs n))

@[simp] theorem encode_even (xs : Stream X) (ms : Stream M) (cs : Stream C) (n : Nat) :
    encode xs ms cs (2*n) = .pick (xs n) (ms n) := weave_even .. 
@[simp] theorem encode_odd (xs : Stream X) (ms : Stream M) (cs : Stream C) (n : Nat) :
    encode xs ms cs (2*n+1) = .reply (xs n) (ms n) (cs n) := weave_odd ..

theorem encode_play (coal : Bool) {xs : Stream X} {ms : Stream M} {cs : Stream C}
    (act : ∀n,D.available (xs n) (cs n)) (step : ∀n,D.post (xs n) (cs n) (xs (n+1)))
    (upd : ∀n,ms (n+1)=τ (ms n) (xs (n+1))) : (D.arena τ coal).Play (encode xs ms cs) := by
  intro n; rcases parity_cases n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [encode_even,encode_odd]; exact ⟨act k,rfl,rfl,act k⟩
  · rw [show 2*k+1+1=2*(k+1) by omega,encode_odd,encode_even]; exact ⟨trivial,step k,upd k⟩

/-- Any infinite arena play beginning at a pick vertex decomposes into
successive world, mode and chosen action streams, and conversely. -/
theorem decompose {coal : Bool} {w : Stream (Vertex X C M)} {x m}
    (start : w 0 = .pick x m) (play : (D.arena τ coal).Play w) :
    ∃ xs ms cs, xs 0 = x ∧ ms 0 = m ∧ w = encode xs ms cs ∧
      (∀ n,D.available (xs n) (cs n)) ∧ (∀ n,D.post (xs n) (cs n) (xs (n+1))) ∧
      ∀ n,ms (n+1)=τ (ms n) (xs (n+1)) := by
  let xs (n : Nat) := (w (2*n)).world
  let ms (n : Nat) := (w (2*n)).mode
  let cs (n : Nat) := (w (2*n+1)).action D
  have next (n) (e : w (2*n) = .pick (xs n) (ms n)) :
      w (2*n+1)=.reply (xs n) (ms n) (cs n) ∧ D.available (xs n) (cs n) ∧
      w (2*(n+1))=.pick (xs (n+1)) (ms (n+1)) ∧ D.post (xs n) (cs n) (xs (n+1)) ∧
      ms (n+1)=τ (ms n) (xs (n+1)) := by
    have a := play (2*n); rw [e] at a
    obtain ⟨c,ac,legal⟩ := D.from_pick τ a
    have cf : cs n = c := by simp [cs,ac,Vertex.action]
    have b := play (2*n+1); rw [ac,show 2*n+1+1=2*(n+1) by omega] at b
    obtain ⟨z,zp,post⟩ := D.from_reply τ b
    have xf : xs (n+1) = z := by simp [xs,zp,Vertex.world]
    have mf : ms (n+1) = τ (ms n) z := by change (w (2*(n+1))).mode=_; rw [zp]; rfl
    rw [cf,xf,mf]
    exact ⟨ac,legal,zp,post,rfl⟩
  have e0 : w (2*0)=.pick (xs 0) (ms 0) := by simp [xs,ms,start,Vertex.world,Vertex.mode]
  have ev (n) : w (2*n)=.pick (xs n) (ms n) := by
    induction n with | zero => exact e0 | succ n h => exact (next n h).2.2.1
  refine ⟨xs,ms,cs,by simpa [xs,Vertex.world] using congrArg Vertex.world start,
    by simpa [ms,Vertex.mode] using congrArg Vertex.mode start,?_,
    fun n => (next n (ev n)).2.1,fun n => (next n (ev n)).2.2.2.1,fun n => (next n (ev n)).2.2.2.2⟩
  funext n; rcases parity_cases n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [encode_even]; exact ev k
  · rw [encode_odd]; exact (next k (ev k)).1

end Reaction
end ATLRabin
