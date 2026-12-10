import ATLRabin.Games.RabinDet

/-! # Rabin determinacy with unrestricted strategies

Start at `Rabin.positional_determinacy`. A strategy is legal on all finite
vertex histories. Both the vertex set and the branching degree can be
infinite. The positional conclusion is only for the Rabin-accepting side. -/

namespace ATLRabin.Game
universe u v
namespace Arena
variable {V : Type u} (A : Arena V)

def Legal (side : Bool) (p : Policy V) : Prop :=
  ∀ h x, A.dom x → A.owns side x → A.next x (p h x)

def Secures (s : Bool) (W : Goal V) (x : V) (p : Policy V) : Prop :=
  A.Legal s p ∧ ∀ w : Stream V, w 0 = x → A.Play w → A.Uses s p [] w → W.good s w

def Wins (s : Bool) (W : Goal V) (x : V) : Prop := ∃ p, A.Secures s W x p

/-- Independently chosen legal policies determine the same play for both
participants. Histories record vertices, not occult actions or an index. -/
theorem joint_play {s : Bool} {p q : Policy V} (hp : A.Legal s p) (hq : A.Legal (!s) q)
    {x : V} (hx : A.dom x) :
    ∃ w : Stream V, w 0 = x ∧ A.Play w ∧ A.Uses s p [] w ∧ A.Uses (!s) q [] w := by
  classical
  let choose (h : List V) (y : V) := if A.owns s y then p h y else q h y
  let state : Nat → V × List V := Nat.rec (x, []) (fun _ a => (choose a.2 a.1, a.1 :: a.2))
  let w (n : Nat) := (state n).1
  have hist (n) : (state n).2 = past [] w n := by
    induction n with | zero => rfl | succ n ih => exact congrArg (List.cons (w n)) ih
  have step (n) : w (n+1) = choose (past [] w n) (w n) := congrArg (fun h => choose h (w n)) (hist n)
  have plays (n) (d : A.dom (w n)) : A.next (w n) (w (n+1)) := by
    rw [step]; dsimp [choose]; split
    next yes => exact hp _ _ d yes
    next no => exact hq _ _ d (other_owns.mp no)
  have in_dom (n) : A.dom (w n) := by
    induction n with | zero => exact hx | succ n ih => exact (plays n ih).1
  exact ⟨w,rfl,fun n => plays n (in_dom n),
    fun n yes => by simpa [choose,yes] using step n,
    fun n yes => by simpa [choose,other_owns.mpr yes] using step n⟩

theorem incompatible {s : Bool} {W : Goal V} {x : V} (hx : A.dom x)
    (wins : A.Wins s W x) (loses : A.Wins (!s) W x) : False := by
  obtain ⟨_,hp,sp⟩ := wins
  obtain ⟨_,hq,sq⟩ := loses
  obtain ⟨w,st,play,up,uq⟩ := A.joint_play hp hq hx
  exact (W.dual s w).mp (sq w st play uq) (sp w st play up)

namespace Dom
variable {A} {s : Bool} {W : Goal V}
noncomputable def totalPolicy (D : A.Dom s W) : Policy V := by
  classical exact fun h x => if D.zone x then D.policy h x else A.defaultMove x

theorem total_legal (D : A.Dom s W) : A.Legal s D.totalPolicy := by
  classical
  intro h x hx own
  by_cases hz : D.zone x
  · simpa [totalPolicy,hz] using (D.own x hz own h).1
  · simpa [totalPolicy,hz] using A.default_legal hx

theorem total_positional (D : A.Dom true W) : Positional D.totalPolicy := by
  classical
  intro h k v; unfold totalPolicy; split; exact D.positional rfl h k v; rfl

theorem total_secures (D : A.Dom s W) {x : V} (hx : D.zone x) :
    A.Secures s W x D.totalPolicy := by
  classical
  refine ⟨D.total_legal,?_⟩
  intro w start play uses
  have inside : D.zone (w 0) := start ▸ hx
  have all (n) : D.zone (w n) := by
    induction n with
    | zero => exact inside
    | succ n ih => exact D.stay_one ih (play n) (fun own => by
        simpa [totalPolicy,ih] using uses n own)
  exact D.win _ inside play [] (fun i own => by simpa [totalPolicy,all i] using uses i own)

end Dom
end Arena

namespace Rabin
variable {V : Type u} {K : Type v} (D : Rabin K) (col : V → K) (A : Arena V)

/-- Formula-independent, unrestricted-arena determinacy and simultaneous
positional uniformization for every accepting winning start. -/
theorem positional_determinacy (colors : List K) (cover : ∀ x, A.dom x → col x ∈ colors) :
    (∀ x, A.dom x → (A.Wins true (D.objective col) x ↔ ¬A.Wins false (D.objective col) x)) ∧
    (∃ move : V → V, A.Legal true (fun _ => move) ∧
      ∀ x, A.dom x → A.Wins true (D.objective col) x → A.Secures true (D.objective col) x (fun _ => move)) := by
  classical
  let W := D.objective col
  have solved := D.solve col A colors cover
  let M := Arena.Dom.maximal A true W
  let Q := Arena.Dom.maximal A false W
  have dich (x) (hx : A.dom x) : M.zone x ∨ Q.zone x := solved x hx
  have winsM {x} (hx : A.dom x) (h : A.Wins true W x) : M.zone x := by
    rcases dich x hx with z|z
    · exact z
    · exact (A.incompatible hx h ⟨_,Q.total_secures z⟩).elim
  constructor
  · intro x hx
    refine ⟨fun h g => A.incompatible hx h g,?_⟩
    intro no; rcases dich x hx with z|z
    · exact ⟨_,M.total_secures z⟩
    · exact (no ⟨_,Q.total_secures z⟩).elim
  · let move := M.totalPolicy []
    have eq : (fun _ : List V => move) = M.totalPolicy := funext (fun h => funext (fun x => M.total_positional [] h x))
    exact ⟨move,eq ▸ M.total_legal,fun x hx win => eq ▸ M.total_secures (winsM hx win)⟩

/-- Formal Rabin infinitary semantics, expressed in the GF/FG convention
of the manuscript rather than a parity encoding. -/
theorem accepts_iff_GF_FG (w : Stream V) :
    D.Accepts col w ↔ ∃ i, (∀ k, ∃ n, k ≤ n ∧ D.hit i (col (w n))) ∧
      ∃ k, ∀ n, k ≤ n → ¬D.avoid i (col (w n)) := by
  classical
  unfold Accepts Often
  apply exists_congr; intro i; apply and_congr_right; intro _
  constructor
  · intro h; apply Classical.byContradiction; intro no
    apply h; intro k; apply Classical.byContradiction; intro missing
    exact no ⟨k,fun n le avoid => missing ⟨n,le,avoid⟩⟩
  · rintro ⟨k,never⟩ often; obtain ⟨n,le,yes⟩ := often k; exact never n le yes

end Rabin
end ATLRabin.Game
