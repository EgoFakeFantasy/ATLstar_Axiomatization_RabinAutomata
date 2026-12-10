import ATLRabin.Games.Attractor

namespace ATLRabin.Game
universe u
abbrev Stream (V : Type u) := Nat→V
def shift {V : Type u} (w : Stream V) (n : Nat) : Stream V := fun i=>w (n+i)
def past {V : Type u} (pre : List V) (w : Stream V) : Nat→List V
  | 0=>pre | n+1=>w n :: past pre w n

theorem past_shift {V : Type u} (pre : List V) (w : Stream V) (n i) :
    past (past pre w n) (shift w n) i=past pre w (n+i) := by
  induction i with | zero=>rfl | succ i ih=>simp only [past,shift,ih] <;> rfl

structure Goal (V : Type u) where
  good : Bool→Stream V→Prop
  dual : ∀s w,good (!s) w ↔ ¬good s w
  tail : ∀s w n,good s (shift w n) ↔ good s w

abbrev Policy (V : Type u) := List V→V→V
def Positional {V : Type u} (p : Policy V) := ∀h k v,p h v=p k v

namespace Arena
variable {V : Type u} (A : Arena V)
def Play (w : Stream V) := ∀n,A.next (w n) (w (n+1))
def Uses (side : Bool) (p : Policy V) (l : List V) (w : Stream V) :=
  ∀n,A.owns side (w n)→w (n+1)=p (past l w n) (w n)

theorem play_shift {w : Stream V} (p : A.Play w) (k) : A.Play (shift w k) := fun i=>p (k+i)
theorem uses_shift {side f l w} (p : A.Uses side f l w) (k) :
    A.Uses side f (past l w k) (shift w k) := by
  intro n own; rw [past_shift]; exact p (k+n) own

/-- A closed winning region with ONE uniform policy for all its starts.
Its proof works even with an arbitrary synthetic past; this makes pasting
strategies honest under a change of arena. The Rabin side is true. -/
structure Dom (side : Bool) (W : Goal V) where
  zone : V→Prop
  inside : ∀x,zone x→A.dom x
  policy : Policy V
  positional : side=true→Positional policy
  own : ∀x,zone x→A.owns side x→∀l,A.next x (policy l x) ∧ zone (policy l x)
  other : ∀x,zone x→¬A.owns side x→∀y,A.next x y→zone y
  win : ∀w,zone (w 0)→A.Play w→∀l,A.Uses side policy l w→W.good side w

namespace Dom
variable {A} {side : Bool} {W : Goal V}
theorem stay_one (D : A.Dom side W) {x y} (z : D.zone x) (xy : A.next x y) {l}
    (u : A.owns side x→y=D.policy l x) : D.zone y := by
  by_cases own : A.owns side x
  · rw [u own]; exact (D.own x z own l).2
  · exact D.other x z own y xy

theorem stay (D : A.Dom side W) {w} (z : D.zone (w 0)) (p : A.Play w) {l}
    (u : A.Uses side D.policy l w) (n) : D.zone (w n) := by
  induction n with |zero=>exact z |succ n ih=>exact D.stay_one ih (p n) (u n)

noncomputable def empty (A : Arena V) (s : Bool) (W : Goal V) : A.Dom s W where
  zone _:=False
  inside _ f:=f.elim
  policy _:=A.defaultMove
  positional _ _ _ _:=rfl
  own _ f:=f.elim
  other _ f:=f.elim
  win _ f:=f.elim

def Union (A : Arena V) (s : Bool) (W : Goal V) (x : V) := ∃D : A.Dom s W,D.zone x
noncomputable def chosen (A : Arena V) (s : Bool) (W : Goal V) (x : V) : A.Dom s W := by
  classical exact if h : Union A s W x then (Rank.first_of (fun D : A.Dom s W=>D.zone x) h).choose
    else empty A s W

theorem chosen_spec {x} (z : Union A side W x) :
    (chosen A side W x).zone x ∧ ∀D : A.Dom side W,D.zone x→Rank.le (Rank.index (chosen A side W x)) (Rank.index D) := by
  unfold chosen; rw [dif_pos z]; exact (Rank.first_of _ z).choose_spec

/-- Union of an arbitrary SET of potentially incompatible positional
policies. The priority of the currently applied policy never increases.
The least priority actually seen on one play is attained and is permanent
from that stage; no finite arena or countable palette of policies is used. -/
noncomputable def maximal (A : Arena V) (side : Bool) (W : Goal V) : A.Dom side W where
  zone := Union A side W
  inside x z := (chosen A side W x).inside x (chosen_spec z).1
  policy l x := (chosen A side W x).policy l x
  positional s h k x := (chosen A side W x).positional s h k x
  own x hx own l := by
    let D := chosen A side W x
    obtain ⟨ok,z⟩ := D.own x (chosen_spec hx).1 own l
    exact ⟨ok,D,z⟩
  other x hx no y xy := ⟨_,(chosen A side W x).other x (chosen_spec hx).1 no y xy⟩
  win w start play l uses := by
    let D (n : Nat) := chosen A side W (w n)
    have step (i : Nat) (z : Union A side W (w i)) : (D i).zone (w (i+1)) :=
      (D i).stay_one (chosen_spec z).1 (play i) (uses i)
    have all (i) : Union A side W (w i) := by
      induction i with |zero=>exact start |succ n ih=>exact ⟨D n,step n ih⟩
    have down (i) : Rank.le (Rank.index (D (i+1))) (Rank.index (D i)) := (chosen_spec (all _)).2 _ (step i (all _))
    have desc (n k) : Rank.le (Rank.index (D (n+k))) (Rank.index (D n)) := by
      induction k with |zero=>exact Rank.refl _ |succ k ih=>exact Rank.trans (down _) ih
    obtain ⟨d,⟨k,ek⟩,min⟩ := Rank.first_of (fun d=>∃i,D i=d) ⟨D 0,0,rfl⟩
    have stable (i) : D (k+i)=D k := Rank.index_eq (desc k i) (ek ▸ min _ ⟨k+i,rfl⟩)
    apply (W.tail side w k).1
    apply (D k).win _ (chosen_spec (all k)).1 (A.play_shift play k) (past l w k)
    intro i own
    rw [past_shift]; change w (k+i+1)=(D k).policy (past l w (k+i)) (w (k+i))
    rw [←stable i]; exact uses (k+i) own

noncomputable def attract (D : A.Dom side W) : A.Dom side W := by
  classical
  let T := D.zone
  let f : Policy V := fun l x=>if T x then D.policy l x else A.towards side T x
  have stable {w : Stream V} {l} (ok : A.Play w) (use : A.Uses side f l w) {k}
      (base : T (w k)) : ∀i,T (w (k+i)) := by
    intro i; induction i with
    |zero=>exact base
    |succ i ih=>
      exact D.stay_one ih (ok _) (fun own=>by simpa only [f,if_pos ih,Nat.add_assoc] using use (k+i) own)
  refine ⟨A.Attr side T,fun _ z=>z.1,f,?_,?_,?_,?_⟩
  · intro s a b x; dsimp [f]; split; exact D.positional s _ _ _; rfl
  · intro x hx own l; by_cases t : T x
    · rw [show f l x=D.policy l x by simp [f,t]]
      obtain ⟨xy,dy⟩ := D.own _ t own l
      exact ⟨xy,A.target xy.1 dy⟩
    · rw [show f l x=A.towards side T x by simp [f,t]]
      have legal := A.towards_legal side T hx.1
      exact ⟨legal,(A.towards_progress hx t legal (fun _=>rfl)).1⟩
  · intro x hx own y xy; by_cases t : T x
    · exact A.target xy.1 (D.other _ t own _ xy)
    · exact ((A.decrease hx t).2 own y xy).1
  · intro w st ok l use
    obtain ⟨k,hit,_⟩ := A.reaches w st ok (fun n _ nt own=>by simpa [f,nt] using use n own)
    apply (W.tail side w k).1
    apply D.win _ hit (A.play_shift ok k) (past l w k)
    intro i own; rw [past_shift]
    simpa only [f,if_pos (stable ok use hit i),shift,Nat.add_assoc] using use (k+i) own

theorem maximal_closed {x} (h : A.Attr side (Union A side W) x) : Union A side W x :=
  ⟨(maximal A side W).attract,h⟩

end Dom
end Arena
end ATLRabin.Game
