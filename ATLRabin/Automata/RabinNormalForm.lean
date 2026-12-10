import ATLRabin.Automata.Reactivity

/-! # The original pure-past Rabin normal form

The public compiler `Dir.pairs` produces a finite list of pure-past
(hit, avoid) formulas. In each disjunct the two conditions must be met
by the same pair. `Dir.compatibility` returns a future-only formula that
tests the mark on the next edge for the current history descriptor. -/

namespace ATLRabin.Separation
open Dir
universe u
variable {A : Type u}

theorem two_visits {a b : Nat → Prop} :
    Inf (fun j => b j ∧ Window b a j) ↔ (Inf a ∧ Inf b) := by
  have eq := first_often (cut:=b) (mark:=fun _ => True) (sig:=a)
  have strip : Inf (fun j => b j ∧ True ∧ Window b a j) ↔ Inf (fun j => b j ∧ Window b a j) :=
    inf_congr (fun _ => by simp)
  constructor
  · intro h
    have both := eq.mpr (strip.mpr h)
    exact ⟨fun k => by obtain ⟨n,kn,s,_⟩ := both k; exact ⟨n,kn,s⟩,
      fun k => by obtain ⟨j,kj,yes,_⟩ := h k; exact ⟨j,kj,yes⟩⟩
  · rintro ⟨ia,ib⟩
    apply strip.mp; apply eq.mp; intro k
    obtain ⟨n,kn,sig⟩ := ia k
    obtain ⟨j,le,bj,q⟩ := first_exists (ib n)
    exact ⟨n,kn,sig,j,le,bj,trivial,q⟩

structure Pair (A : Type u) where
  hit : Dir A
  avoid : Dir A
deriving Repr, DecidableEq

namespace Pair

def Good (e : Val A) (p : Pair A) := Inf (Past e p.hit) ∧ ¬Inf (Past e p.avoid)
def accepts (e : Val A) (ps : List (Pair A)) := ∃ p, p ∈ ps ∧ p.Good e

def meet (a b : Pair A) : Pair A :=
  ⟨.and b.hit (windowTerm b.hit a.hit),Dir.disj a.avoid b.avoid⟩

theorem meet_correct (e : Val A) (a b : Pair A) : (meet a b).Good e ↔ a.Good e ∧ b.Good e := by
  have h := @two_visits (Past e a.hit) (Past e b.hit)
  have av : Inf (Past e (Dir.disj a.avoid b.avoid)) ↔ Inf (Past e a.avoid) ∨ Inf (Past e b.avoid) :=
    (inf_congr (fun n => denote_disj previous e _ _ n)).trans inf_or
  change (_ ∧ ¬Inf (Past e (Dir.disj a.avoid b.avoid))) ↔ (_ ∧ _) ∧ (_ ∧ _)
  rw [av]; exact (and_congr h Iff.rfl).trans (by grind)

def product (ps qs : List (Pair A)) := ps.flatMap (fun p => qs.map (meet p))

theorem product_correct (e : Val A) (ps qs : List (Pair A)) :
    accepts e (product ps qs) ↔ accepts e ps ∧ accepts e qs := by
  constructor
  · rintro ⟨z,zmem,good⟩
    obtain ⟨p,pin,mem⟩ := List.mem_flatMap.mp zmem
    obtain ⟨q,qin,rfl⟩ := List.mem_map.mp mem
    exact ⟨⟨p,pin,((meet_correct e p q).mp good).1⟩,⟨q,qin,((meet_correct e p q).mp good).2⟩⟩
  · rintro ⟨⟨p,pin,gp⟩,⟨q,qin,gq⟩⟩
    exact ⟨meet p q,List.mem_flatMap.mpr ⟨p,pin,List.mem_map.mpr ⟨q,qin,rfl⟩⟩,(meet_correct e p q).mpr ⟨gp,gq⟩⟩

theorem append_correct (e : Val A) (ps qs : List (Pair A)) :
    accepts e (ps ++ qs) ↔ accepts e ps ∨ accepts e qs := by
  simp only [accepts,List.mem_append]; grind

theorem singleton_correct (e : Val A) (p : Pair A) : accepts e [p] ↔ p.Good e := by simp [accepts]

end Pair

namespace InfExpr
def toPairs : InfExpr A → Bool → List (Pair A)
  | .gf a,true => [⟨a,Dir.bot⟩]
  | .gf a,false => [⟨.top,a⟩]
  | .neg a,b => toPairs a (!b)
  | .and a b,true => Pair.product (toPairs a true) (toPairs b true)
  | .and a b,false => toPairs a false ++ toPairs b false

theorem pairs_correct (e : Val A) (a : InfExpr A) (b : Bool) :
    Pair.accepts e (toPairs a b) ↔ if b then sem e a else ¬sem e a := by
  have yes : Inf (Past e .top) := fun n => ⟨n,Nat.le_refl _,trivial⟩
  have no : ¬Inf (Past e Dir.bot) := fun h => by obtain ⟨_,_,v⟩ := h 0; exact v trivial
  induction a generalizing b with
  | gf f =>
    cases b <;> rw [toPairs,Pair.singleton_correct]
    · exact (and_iff_right yes)
    · exact (and_iff_left no)
  | neg f ih =>
    cases b <;> simp [toPairs,ih,sem]
  | and f g ih jh =>
    cases b <;> simp only [toPairs,Pair.append_correct,Pair.product_correct,ih,jh,Bool.false_eq_true,
      ↓reduceIte,sem]; grind

end InfExpr
namespace Dir

def pairs (a : Dir A) := a.toInf.toPairs true

/-- Finite pure-past formulas produced from syntax alone. `avoid` means
the negation of the allowed formula β of the usual GF α ∧ FG β form. -/
theorem rabin_normal_form (a : Dir A) (e : Val A) :
    Pair.accepts e (pairs a) ↔ Fut e a 0 :=
  (InfExpr.pairs_correct e a.toInf true).trans (toInf_correct a e)

def allTime (f : Dir A) : Dir A := .neg (Dir.until .top (.neg f))
theorem allTime_future (e : Val A) (f : Dir A) (n : Nat) : Fut e (allTime f) n ↔ ∀ j,n≤j→Fut e f j := by
  change ¬ Until future (fun _=>True) (fun k=>¬Fut e f k) n ↔ _
  rw [future_interval]; grind

theorem imp_correct (e : Val A) (a b : Dir A) (n : Nat) :
    Fut e (Dir.imp a b) n ↔ (Fut e a n → Fut e b n) := by
  change denote future e (disj (.neg a) b) n ↔ _; rw [denote_disj]; change (¬_ ∨ _) ↔ (_→_); grind

def compatibility (d : Dir A) (q : A) : Dir A :=
  pastErase d id (allTime (imp head (.step (.atom (some q)))))

theorem compatibility_correct (e : Val A) (d : Dir A) (q : A) :
    Fut e (compatibility d q) 0 ↔ ∀ n,Past e d n → e q (n+1) := by
  rw [compatibility,pastErase_correct,allTime_future]
  constructor
  · intro h n pn
    exact (step_fut _ n).mp ((imp_correct _ _ _ n).mp (h n (Nat.zero_le n)) pn)
  · intro h n _; apply (imp_correct _ _ _ n).mpr; intro pn
    exact (step_fut _ n).mpr (h n pn)

end Dir
end ATLRabin.Separation
