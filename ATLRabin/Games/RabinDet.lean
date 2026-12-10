import ATLRabin.Games.CycleGame

namespace ATLRabin.Game
universe u v
namespace Arena
variable {V : Type u} {A : Arena V} {W : Goal V}

def Solved (A : Arena V) (W : Goal V) := ∀x,A.dom x→Dom.Union A true W x ∨ Dom.Union A false W x

theorem sides (s : Bool) {x} (p : Dom.Union A true W x ∨ Dom.Union A false W x) :
    Dom.Union A s W x ∨ Dom.Union A (!s) W x := by cases s; exact p.symm; exact p

theorem split_solve (s : Bool) {N : Nat} (visit : Fin N→V→Prop) (single : s=true→N=1)
    (ifOften : ∀w : Stream V,A.dom (w 0)→A.Play w→(∀i,Often (fun n=>visit i (w n)))→W.good s w)
    (solveChild : ∀i (B : Arena V),(∀x,B.dom x→A.dom x ∧ ¬visit i x)→B.Solved W) :
    A.Solved W := by
  classical
  let O := Dom.Union A (!s) W
  let R := A.outside (!s) O
  let C (i : Fin N) := R.outside s (visit i)
  let sub (i : Fin N) := Dom.maximal (C i) s W
  have cover (i : Fin N) (x : V) (hx : (C i).dom x) : (sub i).zone x := by
    have dec := solveChild i (C i) (fun v h=>⟨h.1.1,fun yes=>h.2 (R.target h.1 yes)⟩)
    rcases sides s (dec x hx) with yes|⟨bad,bx⟩
    · exact yes
    · let badR : R.Dom (!s) W := bad.liftTrap
      exact (Dom.residual_empty badR bx).elim
  have when (w : Stream V) (hx : R.dom (w 0)) (p : R.Play w) :=
    ifOften w hx.1 (fun i=>⟨(p i).1.1,(p i).2⟩)
  have core : ∃ D : R.Dom s W, ∀ v,R.dom v→D.zone v := by
    by_cases pos : 0<N
    · exact ⟨Dom.cycleWin pos visit single sub cover when,fun _ h=>h⟩
    · exact ⟨Dom.trivialWin R s W (fun w dx p=>when w dx p (fun i=>(False.elim (pos (Nat.zero_lt_of_lt i.isLt))))),fun _ h=>h⟩
  obtain ⟨D,whole⟩ := core
  have lift {s : Bool} {T : V→Prop} (d : (A.outside (!s) T).Dom s W) {v} (h : d.zone v) : Dom.Union A s W v := by
    cases s <;> exact ⟨d.liftTrap,h⟩
  intro x dx
  have decided : O x ∨ Dom.Union A s W x := by
    by_cases out : A.Attr (!s) O x
    · exact Or.inl (Dom.maximal_closed out)
    · -- The positive part constructed above is *all* of the residual game.
      exact Or.inr (lift D (whole x ⟨dx,out⟩))
  cases s; exact decided; exact decided.symm

end Arena

theorem often_shift {p : Nat→Prop} (n) : Often (fun j=>p (n+j)) ↔ Often p := by
  constructor
  · intro h k; obtain ⟨j,kj,pj⟩ := h k; exact ⟨n+j,by omega,pj⟩
  · intro h k; obtain ⟨j,b,pj⟩ := h (n+k); exact ⟨j-n,by omega,by simpa [Nat.add_sub_of_le (show n≤j by omega)] using pj⟩

structure Rabin (K : Type v) where
  count : Nat
  hit : Fin count → K→Prop
  avoid : Fin count → K→Prop

namespace Rabin
variable {V : Type u} {K : Type v} (D : Rabin K) (col : V→K)
def Accepts (w : Stream V) := ∃i,Often (fun n=>D.hit i (col (w n))) ∧ ¬Often (fun n=>D.avoid i (col (w n)))

def objective : Goal V where
  good b w := if b then D.Accepts col w else ¬D.Accepts col w
  dual b _ := by cases b <;> simp
  tail b w k := by
    have sh : D.Accepts col (shift w k) ↔ D.Accepts col w := by
      unfold Accepts; apply exists_congr; intro i; apply and_congr
      · exact often_shift (p:=fun n=>D.hit i (col (w n))) k
      · exact not_congr (often_shift (p:=fun n=>D.avoid i (col (w n))) k)
    cases b; exact not_congr sh; exact sh

/-- Finite-colour Rabin games on arbitrary sets of vertices with arbitrary
nonempty (including infinite) branching. Both sides uniformly win their
own regions; the Rabin-accepting side uses a memoryless policy. No parity
automaton, external solver, finiteness of vertices, or determinacy axiom. -/
theorem solve (A : Arena V) (palette : List K) (real : ∀x,A.dom x→col x∈palette) :
    A.Solved (D.objective col) := by
  classical
  have go (n : Nat) : ∀(B : Arena V) (colors : List K), colors.length=n →
      (∀x,B.dom x→col x∈colors) → B.Solved (D.objective col) := by
    induction n using Nat.strongRecOn with |ind n ih=>
      intro B colors size covers
      let usable (i : Fin D.count) := ∃c,c∈colors ∧ D.hit i c
      let bad (i : Fin D.count) := ∃c,c∈colors ∧ D.avoid i c
      have color_on {w : Stream V} (d : B.dom (w 0)) (play : B.Play w) (j) : col (w j)∈colors := by
        cases j; exact covers _ d; exact covers _ (play _).1
      have subSolve (mark : K→Prop) (nonempty : ∃c,c∈colors ∧ mark c) (C : Arena V)
          (smaller : ∀x,C.dom x→B.dom x ∧ ¬mark (col x)) : C.Solved (D.objective col) := by
        let reduced := colors.filter (fun k=>decide (¬mark k))
        have less : reduced.length<colors.length := by
          obtain ⟨c,cm,mc⟩ := nonempty
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨c,cm,by simp [mc]⟩
        exact ih reduced.length (size ▸ less) C reduced rfl
          (fun x hx=>List.mem_filter.mpr ⟨covers x (smaller x hx).1,decide_eq_true (smaller x hx).2⟩)
      by_cases pos : ∃i,usable i ∧ ¬bad i
      · obtain ⟨i,iu,ib⟩ := pos
        apply Arena.split_solve true (N:=1) (fun _ x=>D.hit i (col x)) (fun _=>rfl)
        · intro w dw play often
          refine ⟨i,often ⟨0,by decide⟩,?_⟩
          intro occur; obtain ⟨j,_,hit⟩ := occur 0; exact ib ⟨_,color_on dw play j,hit⟩
        · exact fun _=>subSolve _ iu
      · let js := (List.finRange D.count).filter (fun i=>decide (usable i))
        let ix (j : Fin js.length) := js[j]
        have good (j : Fin js.length) : usable (ix j) :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l:=js) j.isLt)).2
        have onto {i} (h : usable i) : ∃j : Fin js.length,ix j=i := by
          have mem : i∈js := List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩
          obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp mem
          exact ⟨⟨j,lt⟩,eq⟩
        apply Arena.split_solve false (N:=js.length) (fun j x=>D.avoid (ix j) (col x)) (fun e=>by cases e)
        · intro w dw play visit
          rintro ⟨i,hit,remove⟩
          obtain ⟨j,_,hj⟩ := hit 0
          obtain ⟨d,eq⟩ := onto (show usable i from ⟨_,color_on dw play j,hj⟩)
          exact remove (eq ▸ visit d)
        · intro j
          have b : bad (ix j) := Classical.byContradiction (fun no=>pos ⟨ix j,good j,no⟩)
          exact subSolve _ b
  exact go palette.length A palette rfl real

end Rabin
end ATLRabin.Game
