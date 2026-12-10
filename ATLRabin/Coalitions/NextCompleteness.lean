import ATLRabin.Coalitions.ObservedGames

/-! # Theorem 5: finite concurrent completeness of the one-step fragment -/
namespace ATLRabin.Mixed
open Game OneStep
namespace Lower
open Classical
variable {k A} (p : F k A) (okay : p.NextOnly) {X : Type} (M : CT.Model X)
include okay in
theorem validated (i : Fin (n p)) : ((shape p).q i).StateLike := F.sk_world _ (good p okay i).1
noncomputable def table (all : ∀x,M.Truth (shape p).rules x) := (shape p).observe M (validated p okay) all
noncomputable def V (j : A) := M.val (p.refs.idxOf (.atom j))
variable (all : ∀x,M.Truth (shape p).rules x) (fin : Covered X) (owner : Fin k)
noncomputable abbrev realization := (table p okay M all).build fin owner
theorem samePaths (w : Stream X) : (realization p okay M all fin owner).game.PathLegal w ↔ M.Legal w := by
  constructor <;> intro h i
  · exact ((table p okay M all).edges fin owner ..).mp (h i)
  · exact ((table p okay M all).edges fin owner ..).mpr (h i)
theorem truth (a : F k A) (hn : a.NextOnly) (closed : ∀r,r∈a.requests→r∈p.requests) (w : Stream X) (i) :
    Sat (realization p okay M all fin owner).game (V p M) a w i ↔ M.Sat (F.sk p.refs a) w i := by
  let G := (realization p okay M all fin owner).game
  induction a generalizing w i with
  | atom | top=>rfl
  | neg a ih=>exact not_congr (ih hn closed w i)
  | next a ih=>exact ih hn closed w (i+1)
  | and a b ih jh=>
    exact and_congr (ih hn.1 (fun r hr=>closed r (List.mem_append_left _ hr)) w i)
      (jh hn.2 (fun r hr=>closed r (List.mem_append_right _ hr)) w i)
  | «until» a b ih jh=>
    have l:=ih hn.1 (fun r hr=>closed r (List.mem_append_left _ hr)) w
    have r:=jh hn.2 (fun r hr=>closed r (List.mem_append_right _ hr)) w
    change (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_); simp only [l,r]
  | ex a ih=>
    change (∃v,v 0=w i ∧ G.PathLegal v ∧ _) ↔ (∃v,v 0=w i ∧ M.Legal v ∧ _)
    simp only [G,samePaths,ih hn closed]
  | ability coal a ih=>
    obtain ⟨b,rfl,ws,bn⟩:=F.next_payload hn
    let s : F.Request k A := (coal,b)
    have ms : s∈p.requests := closed s (.head _)
    let t : Fin (n p) := ⟨p.requests.idxOf s,List.idxOf_lt_length_iff.mpr ms⟩
    have eq : req p t=s := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ms)
    have qc : q p t=b := congrArg Prod.snd eq
    have cc : c p t=coal := congrArg Prod.fst eq
    have ih' := ih bn (fun r m=>closed r (.tail _ m))
    let color := (shape p).color M
    have agrees (x : X) : Holds G (V p M) b x ↔ Table.proj t (color x) := by
      have h : Sat G (V p M) b (fun _=>x) 1 ↔ M.Sat (F.sk p.refs b) (fun _=>x) 1 := ih' (fun _=>x) 0
      change Holds G (V p M) b x ↔ decide (M.Truth (F.sk p.refs (q p t)) x)=true
      rw [qc,decide_eq_true_eq]
      exact ((isWorld G (V p M) ws (fun _=>x) 1).symm.trans h).trans (M.stable (F.sk_world _ ws) (fun _=>x) 1)
    have mark := (table p okay M all).realizes fin owner (w i) coal.val.members (Table.proj t)
    change G.Can coal.val.members (fun v=>Table.proj t (color (v 1))) (w i) ↔
      M.Truth ((shape p).label (Shape.ofMask coal.val.members) (Table.proj t)) (w i) at mark
    rw [Shape.team_members] at mark
    have rule := (M.iff_sat ..).mp ((shape p).use_clause M (all (w i)) (.link t))
    change M.Truth (F.sk p.refs (.ability (c p t) (q p t).next)) (w i) ↔
      M.Truth ((shape p).label (c p t).val (Table.proj t)) (w i) at rule
    rw [cc,qc] at rule
    have pf : F.P coal.val b=.ability coal b.next := by simp [F.P,F.C,coal.property]
    rw [←pf,sat_P _ _ _ ws]
    have pred : (Holds G (V p M) b)=(fun x=>Table.proj t (color x)) := funext (fun x=>propext (agrees x))
    change G.Can coal.val.members (fun v=>Holds G (V p M) b (v 1)) (w i) ↔ _
    rw [pred,pf]
    exact mark.trans rule.symm

end Lower
def FinSat {k A} (f : F k A) := ∃ (X : Type) (G : CGS.{0,0} k X) (V : A→X→Prop),CGS.FiniteWorlds (X:=X) ∧
  G.FiniteActions ∧ ∃w : Stream X,G.PathLegal w ∧ Sat G V f w 0
theorem finite_next {k A} (owner : Fin k) (p : F k A) (hn:p.NextOnly) (co : ¬Deriv (base k) p.neg) : FinSat p := by
  have step:= Lower.finite_ctl_of_consistent p hn co
  have state : (Lower.shape p).rules.StateLike := (Lower.shape p).rules_world (fun _ _=>trivial) (fun _=>trivial)
  obtain ⟨X,M,finite,all,w,leg,yes⟩:=CT.Model.finite_global state step
  let T := Lower.realization p hn M all finite owner
  exact ⟨X,T.game,Lower.V p M,finite,T.has_finite_actions,w,
    (Lower.samePaths p hn M all finite owner w).mpr leg,
    (Lower.truth p hn M all finite owner p hn (fun _ m=>m) w 0).mpr yes⟩
theorem next_completeness {k A} (owner : Fin k) (p : F k A) (hn:p.NextOnly) :
    Deriv (base k) p ↔ Valid.{0,0} p := by
  refine ⟨sound (base_reliable k),?_⟩
  intro val; apply Classical.byContradiction; intro no
  have consistent : ¬Deriv (base k) p.neg.neg := fun h=>no (Deriv.lift h (by simp))
  obtain ⟨_,G,V,_,_,w,leg,fail⟩:=finite_next owner p.neg hn consistent
  exact fail (val G V w leg 0)
end ATLRabin.Mixed
