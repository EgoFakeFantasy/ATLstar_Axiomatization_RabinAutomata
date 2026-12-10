import ATLRabin.Games.Dominions

namespace ATLRabin.Game.Arena
universe u
variable {V : Type u} {A : Arena V} {W : Goal V} {s : Bool}

theorem other_owns {x : V} : ¬A.owns s x ↔ A.owns (!s) x := by
  unfold owns; cases s <;> cases A.turn x <;> decide
theorem opp_other {x : V} : ¬A.owns (!s) x ↔ A.owns s x := by rw [other_owns]; simp

namespace Dom

/-- Outside a rival attractor, the rival's own moves cannot leave.
Thus a winning subarena policy for the other player lifts unchanged. -/
noncomputable def liftTrap {t : Bool} {T : V→Prop} (D : (A.outside t T).Dom (!t) W) : A.Dom (!t) W := by
  let B := A.outside t T
  have other {x y : V} (hx : D.zone x) (foe : ¬A.owns (!t) x) (xy : A.next x y) : B.next x y :=
    ⟨⟨xy.1,((A.escape (D.inside x hx).1 (D.inside x hx).2).1 (opp_other.1 foe) y xy)⟩,xy.2⟩
  refine ⟨D.zone,fun x hx=>(D.inside x hx).1,D.policy,D.positional,?_,?_,?_⟩
  · intro x dx own l; obtain ⟨xy,z⟩ := D.own x dx own l; exact ⟨⟨xy.1.1,xy.2⟩,z⟩
  · intro x dx no y xy; exact D.other x dx no y (other dx no xy)
  · intro w start play l uses
    have trace (i) : D.zone (w i) := by
      induction i with
      | zero=>exact start
      | succ n ih=>by_cases own : A.owns (!t) (w n)
                   · rw [uses n own]; exact (D.own _ ih own _).2
                   · exact D.other _ ih own _ (other ih own (play n))
    exact D.win _ start (fun i=>⟨D.inside _ (trace (i+1)),(play i).2⟩) l uses

/-- A winning part of the complement of one's own already closed
attractor can be pasted onto that attractor. If the opponent exits
the residual game, it enters the old winning region permanently. -/
noncomputable def paste (Z : A.Dom s W) (closed : ∀x,A.Attr s Z.zone x→Z.zone x)
    (D : (A.outside s Z.zone).Dom s W) : A.Dom s W := by
  classical
  let P : Policy V := fun l x=>if Z.zone x then Z.policy l x else D.policy l x
  have toB {x y} (xy : A.next x y) (nz : ¬Z.zone y) : (A.outside s Z.zone).next x y :=
    ⟨⟨xy.1,fun k=>nz (closed y k)⟩,xy.2⟩
  refine ⟨fun x=>Z.zone x ∨ D.zone x,fun x h=>h.elim (Z.inside x) (fun d=>(D.inside x d).1),P,?_,?_,?_,?_⟩
  · intro eq h1 h2 x; dsimp [P]; split; exact Z.positional eq _ _ _; exact D.positional eq _ _ _
  · intro x h own l; by_cases z : Z.zone x
    · dsimp [P]; rw [if_pos z]; obtain ⟨ok,next⟩ := Z.own x z own l; exact ⟨ok,Or.inl next⟩
    · dsimp [P]; rw [if_neg z]; obtain ⟨ok,next⟩ := D.own x (h.resolve_left z) own l
      exact ⟨⟨ok.1.1,ok.2⟩,Or.inr next⟩
  · intro x d oth y xy; rcases d with z|d
    · exact Or.inl (Z.other x z oth y xy)
    · by_cases zy : Z.zone y
      · exact .inl zy
      · exact .inr (D.other x d oth y (toB xy zy))
  · intro w st play l uses
    by_cases hits : ∃k,Z.zone (w k)
    · obtain ⟨k,hit⟩ := hits
      have all (j) : Z.zone (w (k+j)) := by
        induction j with
        | zero=>exact hit
        | succ j ih=>exact Z.stay_one ih (play _) (fun own=>by simpa [P,ih,Nat.add_assoc] using uses (k+j) own)
      apply (W.tail s w k).1
      apply Z.win _ hit (A.play_shift play k) (past l w k)
      intro i own; rw [past_shift]; simpa only [P,if_pos (all i),shift,Nat.add_assoc] using uses (k+i) own
    · have n (k) : ¬Z.zone (w k) := fun h=>hits ⟨k,h⟩
      exact D.win _ (st.resolve_left (n 0)) (fun i=>toB (play i) (n _)) l (fun i own=>by
        simpa only [P,if_neg (n i)] using uses i own)

theorem residual_empty (D : (A.outside s (Union A s W)).Dom s W) {x} (dx : D.zone x) : False := by
  let M := maximal A s W
  let joined := paste M (fun _=>maximal_closed) D
  have yes : Union A s W x := ⟨joined,Or.inr dx⟩
  exact (D.inside _ dx).2 (A.target (D.inside _ dx).1 yes)

/-- Two opponents playing deterministic policies have a common path;
the dichotomy is exclusive and identifies the unrestricted winning regions
when compared with arbitrary competing history strategies. -/
theorem disjoint (D : A.Dom s W) (Q : A.Dom (!s) W) {x} (dx : D.zone x) (qx : Q.zone x) : False := by
  classical
  let turn (l : List V) (v : V) := if A.owns s v then D.policy l v else Q.policy l v
  let state : Nat→V × List V := Nat.rec (x,[]) (fun _ m=>(turn m.2 m.1,m.1::m.2))
  let w (n : Nat) := (state n).1
  have pastEq (n) : (state n).2=past [] w n := by
    induction n with | zero=>rfl | succ n ih=>exact congrArg (List.cons (w n)) ih
  have recur (n) : w (n+1)=turn (past [] w n) (w n) := congrArg (fun l=>turn l (w n)) (pastEq n)
  have useD : A.Uses s D.policy [] w := fun n own=>by simpa [turn,own] using recur n
  have useQ : A.Uses (!s) Q.policy [] w := fun n own=>by simpa [turn,other_owns.2 own] using recur n
  have all (n) : D.zone (w n) ∧ Q.zone (w n) := by
    induction n with
    | zero=>exact ⟨dx,qx⟩
    | succ n ih=>
      by_cases own : A.owns s (w n)
      · have h := D.own _ ih.1 own (past [] w n)
        have xy : A.next (w n) (w (n+1)) := useD n own ▸ h.1
        exact ⟨useD n own ▸ h.2,Q.other _ ih.2 (opp_other.2 own) _ xy⟩
      · have h := Q.own _ ih.2 (other_owns.1 own) (past [] w n)
        have xy : A.next (w n) (w (n+1)) := useQ n (other_owns.1 own) ▸ h.1
        exact ⟨D.other _ ih.1 own _ xy,useQ n (other_owns.1 own) ▸ h.2⟩
  have play : A.Play w := by
    intro n; by_cases own : A.owns s (w n)
    · rw [useD n own]; exact (D.own _ (all n).1 own _).1
    · rw [useQ n (other_owns.1 own)]; exact (Q.own _ (all n).2 (other_owns.1 own) _).1
  exact (W.dual s w).1 (Q.win _ qx play [] useQ) (D.win _ dx play [] useD)

end Dom
end ATLRabin.Game.Arena
