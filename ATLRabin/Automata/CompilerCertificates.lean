import ATLRabin.Automata.CheckedObligations

/-! # Checked NF and PE certificates

`nf_certificate` and `pe_certificate` concern actual syntax trees checked
by the fixed C1–C8 Hilbert verifier. In the NF assertion “infinitely many”
and “eventually always” refer to the same pair. The PE assertion is a
finite conjunction, not a constraint on a single preferred history. -/

namespace ATLRabin.Separation
namespace Guard
open Dir
variable {A : Type}

def AnyList : List (Dir A) → Dir A | [] => Dir.bot | x::xs => Dir.disj x (AnyList xs)
theorem anyList_iff (e : Val A) (xs : List (Dir A)) (n : Nat) :
    Fut e (AnyList xs) n ↔ ∃ x,x∈xs ∧ Fut e x n := by
  induction xs with
  | nil => simp [AnyList,Dir.bot,denote]
  | cons x xs ih =>
    change denote future e (Dir.disj _ _) n ↔ _
    rw [denote_disj]; change (_ ∨ Fut e (AnyList xs) n) ↔ _
    rw [ih]; simp

def often (d : Dir A) := allTime (Dir.until .top d)
theorem often_iff (e : Val A) (d : Dir A) : Fut e (often d) 0 ↔ Inf (Fut e d) := by
  rw [often,allTime_future]
  constructor
  · intro h k; obtain ⟨j,l,b,_⟩ := future_interval.mp (h k (Nat.zero_le k)); exact ⟨j,l,b⟩
  · intro h k _; obtain ⟨j,l,b⟩ := h k; exact future_interval.mpr ⟨j,l,b,fun _ _ _ => trivial⟩

def readFuture (t : Dir A) : Dir (Dir A) := t.ren Dir.atom
theorem readFuture_iff (e : Val A) (t : Dir A) : Fut (Past e) (readFuture t) = Fut e t :=
  denote_ren future (Past e) Dir.atom t

def pairTest (p : Pair A) : Dir (Dir A) :=
  .and (often (.atom p.hit)) (.neg (often (.atom p.avoid)))
def nf (f : Dir A) : Dir (Dir A) := equivF (readFuture f) (AnyList (f.pairs.map pairTest))

theorem pairTest_iff (e : Val A) (p : Pair A) : Fut (Past e) (pairTest p) 0 ↔ p.Good e :=
  and_congr (often_iff ..) (not_congr (often_iff ..))

theorem nf_valid (f : Dir A) : Valid (nf f) := by
  intro e; apply (equivF_iff ..).mpr
  rw [readFuture_iff,anyList_iff]
  apply (rabin_normal_form f e).symm.trans
  constructor
  · rintro ⟨p,mem,ok⟩; exact ⟨_,List.mem_map.mpr ⟨p,mem,rfl⟩,(pairTest_iff e p).mpr ok⟩
  · rintro ⟨d,oldMem,ok⟩; obtain ⟨p,mem,rfl⟩ := List.mem_map.mp oldMem
    exact ⟨p,mem,(pairTest_iff e p).mp ok⟩

theorem nf_certificate [DecidableEq A] (f : Dir A) :
    ∃ proof : Linear.Tree, proof.conclusion = some (obligation (nf f)).numbered :=
  (finite_certificate_iff _).mp (nf_valid f)

def compatibilityAll (rows : List (Dir A × A)) :=
  AndList (rows.map (fun (d,q) => compatibility d q))

def mixedMark (row : Dir A × A) : Dir (Dir A) :=
  Dir.imp (.atom row.1) (.step (.atom (.atom row.2)))

def pe (rows : List (Dir A × A)) : Dir (Dir A) :=
  equivF (readFuture (compatibilityAll rows)) (allTime (AndList (rows.map mixedMark)))

theorem compatibilityAll_iff (rows : List (Dir A × A)) (e : Val A) :
    Fut e (compatibilityAll rows) 0 ↔ ∀ r,r∈rows → ∀ n,Past e r.1 n → e r.2 (n+1) := by
  rw [compatibilityAll,andList_iff]
  constructor
  · intro h r hr; exact (compatibility_correct ..).mp (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro h f hf; obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hf; exact (compatibility_correct ..).mpr (h r mem)

theorem pe_valid (rows : List (Dir A × A)) : Valid (pe rows) := by
  intro e; apply (equivF_iff ..).mpr
  rw [readFuture_iff,compatibilityAll_iff,allTime_future]
  constructor
  · intro h n _; apply (andList_iff ..).mpr; intro d oldMem; obtain ⟨r,mem,rfl⟩ := List.mem_map.mp oldMem
    apply (imp_correct ..).mpr; intro past; exact (step_fut ..).mpr (h r mem n past)
  · intro h r hr n past
    have q := (andList_iff ..).mp (h n (Nat.zero_le n)) _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    exact (step_fut ..).mp ((imp_correct ..).mp q past)

theorem pe_certificate [DecidableEq A] (rows : List (Dir A × A)) :
    ∃ proof : Linear.Tree, proof.conclusion = some (obligation (pe rows)).numbered :=
  (finite_certificate_iff _).mp (pe_valid rows)

end Guard
end ATLRabin.Separation
