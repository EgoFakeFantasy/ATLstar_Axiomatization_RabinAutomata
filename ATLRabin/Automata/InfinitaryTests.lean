import ATLRabin.Automata.ResetSegments

/-! # Boolean combinations of infinitely recurring past tests

Each primitive observation in `InfExpr` is a pure-past expression.
The reset transformations below cover a future X register and an
arbitrary least-fixpoint U register, including a reset-free tail. -/

namespace ATLRabin.Separation
open Dir
universe u
inductive InfExpr (A : Type u)
  | gf : Dir A → InfExpr A
  | neg : InfExpr A → InfExpr A
  | and : InfExpr A → InfExpr A → InfExpr A
deriving Repr, DecidableEq

namespace InfExpr
variable {A B : Type u}
def disj (a b : InfExpr A) := neg (and (neg a) (neg b))
def sem (e : Val A) : InfExpr A → Prop
  | .gf d => Inf (Past e d)
  | .neg b => ¬sem e b
  | .and b c => sem e b ∧ sem e c
theorem sem_disj (e : Val A) (a b : InfExpr A) : sem e (disj a b) ↔ sem e a ∨ sem e b := by
  change (¬(¬_∧¬_))↔_; grind

def bind (f : Dir A → InfExpr B) : InfExpr A → InfExpr B
  | .gf x => f x | .and a b => .and (bind f a) (bind f b) | .neg a => .neg (bind f a)
theorem bind_correct {e : Val A} {d : Val B} (f : Dir A → InfExpr B)
    (h : ∀ q, sem d (f q) ↔ Inf (Past e q)) (z : InfExpr A) : sem d (bind f z) ↔ sem e z := by
  induction z with
  | gf p => exact h p
  | neg a ih => exact not_congr ih
  | and a b ia ib => exact and_congr ia ib

end InfExpr
namespace Dir
variable {A : Type u}

theorem split_bit (e : Val A) (q : Dir (Option A)) (cut force : Dir A) (r : Nat → Prop)
    (rule : ∀ n, (Past e cut (n+1) → (r n ↔ Past e force (n+1))) ∧ (¬Past e cut (n+1) → (r n ↔ r (n+1)))) :
    Inf (Past (consVal r e) q) ↔
      Inf (fun n => Past e (erase cut force q true) n ∧ r n) ∨
      Inf (fun n => Past e (erase cut force q false) n ∧ ¬r n) := by
  classical
  let reg n := decide (r n); let pick n := decide (Past e force n)
  have env : extra e reg = consVal r e := by funext i n; cases i <;> simp [extra,consVal,reg]
  apply Iff.trans _ inf_or
  apply inf_congr; intro n
  have corr := erase_correct previous e cut force reg pick (by simp [pick])
    (fun i j edge => by
      cases i with
      | zero => cases edge
      | succ k =>
        obtain rfl := Option.some.inj edge
        exact ⟨fun c => by simp [reg,pick,propext ((rule k).1 c)],fun c => by simp [reg,propext ((rule k).2 c)]⟩) q n
  rw [env] at corr
  by_cases h : r n <;> simpa [reg,h] using corr

/-- A one-position future shift can be read at its successor by
remembering whether the past-tested signal held just before it. -/
theorem shifted_often {p a : Nat → Prop} :
    Inf (fun n => p n ∧ a (n+1)) ↔ Inf (fun n => Step previous p n ∧ a n) := by
  constructor
  · intro h k; obtain ⟨j,kj,pos,yes⟩ := h k; exact ⟨j+1,by omega,(step_succ _ _).mpr pos,yes⟩
  · intro h k; obtain ⟨j,kj,pos,yes⟩ := h (k+1)
    cases j with | zero => omega | succ j => exact ⟨j,by omega,(step_succ _ _).mp pos,yes⟩

def stepInf (a : Dir A) (q : Dir (Option A)) : InfExpr A :=
  let e := erase .top a q
  .disj (.gf (.and (.step (e true)) a)) (.gf (.and (.step (e false)) (.neg a)))

theorem stepInf_correct (e : Val A) (a : Dir A) (q : Dir (Option A)) :
    (stepInf a q).sem e ↔ Inf (Past (consVal (fun n => Past e a (n+1)) e) q) := by
  rw [stepInf,InfExpr.sem_disj,split_bit e q .top a _ (fun _ => ⟨fun _ => Iff.rfl,fun h => (h trivial).elim⟩)]
  exact or_congr shifted_often.symm shifted_often.symm

def windowTerm (cut sig : Dir A) := Dir.until (.neg (.step cut)) sig

def untilInf (a b : Dir A) (q : Dir (Option A)) : InfExpr A :=
  let cut := Dir.disj b (.neg a)
  let z := erase (.step cut) (.step b) q
  let hit (flag sig : Dir A) := InfExpr.gf (A:=A) (.and cut (.and flag (windowTerm cut sig)))
  .disj (hit b (z true))
    (.disj (hit (.neg b) (z false)) (.and (.gf (z false)) (.neg (.gf cut))))

theorem untilInf_correct (e : Val A) (a b : Dir A) (q : Dir (Option A)) :
    (untilInf a b q).sem e ↔ Inf (Past (consVal (Until future (Past e a) (Past e b)) e) q) := by
  let cut := Dir.disj b (.neg a)
  let aa := Past e a; let bb := Past e b; let r := Until future aa bb
  have eq : Past e cut = Reset aa bb := by funext n; exact propext (denote_disj ..)
  have rule (n) : (Past e (.step cut) (n+1) → (r n ↔ Past e (.step b) (n+1))) ∧
      (¬Past e (.step cut) (n+1) → (r n ↔ r (n+1))) := by
    change (Step previous (Past e cut) (n+1) → (r n ↔ Step previous bb (n+1))) ∧ _
    have ur : r n ↔ bb n ∨ aa n ∧ r (n+1) := by
      change Until future aa bb n ↔ _; rw [until_unroll,step_fut]
    rw [step_succ,step_succ,eq,ur]
    change (Reset aa bb n → (_ ↔ _)) ∧ (¬Step previous (Past e cut) (n+1) → _)
    rw [step_succ,eq]; unfold Reset; grind
  rw [split_bit e q (.step cut) (.step b) _ rule]
  rw [untilInf,InfExpr.sem_disj,InfExpr.sem_disj]
  let z := erase (.step cut) (.step b) q
  change
    (Inf (fun n => Past e cut n ∧ bb n ∧ Window (Past e cut) (Past e (z true)) n) ∨
      Inf (fun n => Past e cut n ∧ ¬bb n ∧ Window (Past e cut) (Past e (z false)) n) ∨
      (Inf (Past e (z false)) ∧ ¬Inf (Past e cut))) ↔ _
  rw [eq]
  exact or_congr positive_segments.symm negative_segments.symm

end Dir
end ATLRabin.Separation
