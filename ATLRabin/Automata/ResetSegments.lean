import ATLRabin.Automata.InitialPast

/-! # Infinite visits to reset segments

All endpoints in `window_iff` are intentional: a signal on the current
reset counts, whereas a signal on the preceding reset cannot be reused.
This prevents one old hit from licensing infinitely many later successes. -/

namespace ATLRabin.Separation
open Dir
def Inf (p : Nat → Prop) := ∀ k, ∃ n, k ≤ n ∧ p n

theorem future_interval {a b : Nat → Prop} {n : Nat} :
    Until future a b n ↔ ∃ j, n ≤ j ∧ b j ∧ ∀ k, n ≤ k → k < j → a k := by
  constructor
  · intro h; induction h with
    | @stop x hx => exact ⟨x,Nat.le_refl _,hx,fun k l t => by omega⟩
    | @more x y ax edge _ ih =>
      obtain rfl := Option.some.inj edge
      obtain ⟨j,le,bj,seq⟩ := ih
      exact ⟨j,by omega,bj,fun k hk lt => by by_cases e : k=x; exact e ▸ ax; exact seq k (by omega) lt⟩
  · rintro ⟨j,le,bj,all⟩
    induction d : j-n generalizing n with
    | zero => have eq : j=n := by omega
              exact .stop (eq ▸ bj)
    | succ d ih =>
      exact .more (all n (Nat.le_refl _) (by omega)) rfl
        (ih (by omega) (fun k nk kj => all k (by omega) kj) (by omega))

theorem previous_interval {a b : Nat → Prop} {n : Nat} :
    Until previous a b n ↔ ∃ j, j ≤ n ∧ b j ∧ ∀ k, j < k → k ≤ n → a k := by
  constructor
  · intro h; induction h with
    | @stop x hx => exact ⟨x,Nat.le_refl _,hx,fun k l t => by omega⟩
    | @more x y ax edge _ ih =>
      cases x with
      | zero => cases edge
      | succ t =>
        obtain rfl := Option.some.inj edge
        obtain ⟨j,le,bj,seq⟩ := ih
        exact ⟨j,by omega,bj,fun k lt hk => by by_cases e : k=t+1; exact e ▸ ax; exact seq k lt (by omega)⟩
  · rintro ⟨j,le,bj,all⟩
    induction n with
    | zero => have eq : j=0 := by omega
              exact .stop (eq ▸ bj)
    | succ n ih =>
      by_cases eq : j=n+1
      · exact .stop (eq ▸ bj)
      · exact .more (all _ (by omega) (Nat.le_refl _)) rfl (ih (by omega) (fun k lt hk => all k lt (by omega)))

def Quiet (cut : Nat → Prop) (l r : Nat) := ∀ k,l ≤ k → k < r → ¬cut k
def First (cut mark : Nat → Prop) (n : Nat) := ∃ j,n ≤ j ∧ cut j ∧ mark j ∧ Quiet cut n j
def Window (cut sig : Nat → Prop) := Until previous (fun j => ¬Step previous cut j) sig

theorem window_iff {cut sig n} :
    Window cut sig n ↔ ∃ j, j ≤ n ∧ sig j ∧ Quiet cut j n := by
  rw [Window,previous_interval]; apply exists_congr; intro j
  apply and_congr_right; intro _; apply and_congr_right; intro _
  constructor
  · intro f k lk kr; exact fun ck => f (k+1) (by omega) (by omega) ((step_succ _ _).mpr ck)
  · intro q k jk kn; cases k with
    | zero => omega
    | succ k => intro prev; exact q k (by omega) (by omega) ((step_succ _ _).mp prev)

theorem first_exists {cut : Nat → Prop} {n} (h : ∃ j,n ≤ j ∧ cut j) :
    ∃ j,n ≤ j ∧ cut j ∧ Quiet cut n j := by
  obtain ⟨j,nj,hit⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases stays : Quiet cut n j
    · exact ⟨j,nj,hit,stays⟩
    · have some : ∃ k,n ≤ k ∧ k < j ∧ cut k := by
        apply Classical.byContradiction; intro no; exact stays (fun k low lt c => no ⟨k,low,lt,c⟩)
      obtain ⟨k,lo,lt,c⟩ := some; exact ih _ lt lo c

theorem first_unique {cut : Nat → Prop} {n j k} (cj : cut j) (ck : cut k) (nj : n≤j) (nk : n≤k)
    (a : Quiet cut n j) (b : Quiet cut n k) : j=k := by
  by_cases l : j < k
  · exact (b j nj l cj).elim
  · by_cases m : k < j
    · exact (a k nk m ck).elim
    · omega

theorem inf_congr {p q : Nat → Prop} (eq : ∀ n,p n ↔ q n) : Inf p ↔ Inf q := by
  constructor <;> intro h k <;> obtain ⟨n,l,good⟩ := h k
  · exact ⟨n,l,(eq n).mp good⟩
  · exact ⟨n,l,(eq n).mpr good⟩

theorem not_inf {p : Nat → Prop} : ¬Inf p ↔ ∃ k,∀ n,k≤n → ¬p n := by
  classical simp [Inf]

theorem inf_or {p q : Nat → Prop} : Inf (fun n => p n ∨ q n) ↔ Inf p ∨ Inf q := by
  classical
  constructor
  · intro h; by_cases hp : Inf p
    · exact Or.inl hp
    · right; obtain ⟨k,never⟩ := not_inf.mp hp; intro t
      obtain ⟨j,le,hit⟩ := h (max t k); exact ⟨j,by omega,hit.resolve_left (never j (by omega))⟩
  · rintro (h|h) k <;> obtain ⟨j,le,yes⟩ := h k
    · exact ⟨j,le,Or.inl yes⟩
    · exact ⟨j,le,Or.inr yes⟩

theorem first_often {cut mark sig : Nat → Prop} :
    Inf (fun n => sig n ∧ First cut mark n) ↔ Inf (fun j => cut j ∧ mark j ∧ Window cut sig j) := by
  constructor
  · intro h k; obtain ⟨n,kn,s,j,nj,c,m,q⟩ := h k
    exact ⟨j,by omega,c,m,window_iff.mpr ⟨n,nj,s,q⟩⟩
  · intro h k
    obtain ⟨a,ka,ca,_⟩ := h k
    obtain ⟨j,aj,c,m,w⟩ := h (a+1)
    obtain ⟨n,nj,s,q⟩ := window_iff.mp w
    have an : a<n := by apply Classical.byContradiction; intro no; exact q a (by omega) (by omega) ca
    exact ⟨n,by omega,s,j,nj,c,m,q⟩

def Reset (a b : Nat → Prop) (n : Nat) := b n ∨ ¬a n

theorem until_first {a b : Nat → Prop} {n} :
    Until future a b n ↔ First (Reset a b) b n := by
  classical
  constructor
  · intro h; obtain ⟨j,nj,bj,all⟩ := future_interval.mp h
    obtain ⟨p,np,rp,q⟩ := first_exists (cut := Reset a b) ⟨j,nj,Or.inl bj⟩
    have pj : p≤j := by apply Classical.byContradiction; intro no; exact q j nj (by omega) (Or.inl bj)
    have bp : b p := by
      by_cases e : p=j
      · exact e ▸ bj
      · exact rp.resolve_right (not_not_intro (all p np (by omega)))
    exact ⟨p,np,rp,bp,q⟩
  · rintro ⟨j,nj,_,bj,q⟩
    exact future_interval.mpr ⟨j,nj,bj,fun k nk kj => Classical.byContradiction (fun no => q k nk kj (Or.inr no))⟩

theorem no_until_first {a b : Nat → Prop} {n} :
    ¬Until future a b n ↔ First (Reset a b) (fun j => ¬b j) n ∨ (∀ j, n≤j → ¬Reset a b j) := by
  classical
  rw [until_first]; constructor
  · intro none
    by_cases hits : ∃ j,n≤j ∧ Reset a b j
    · obtain ⟨j,nj,c,q⟩ := first_exists hits
      exact Or.inl ⟨j,nj,c,fun bj => none ⟨j,nj,c,bj,q⟩,q⟩
    · exact Or.inr (fun j l h => hits ⟨j,l,h⟩)
  · rintro (⟨j,nj,c,nob,q⟩|never) ⟨k,nk,ck,bk,quiet⟩
    · obtain rfl := first_unique c ck nj nk q quiet; exact nob bk
    · exact never k nk ck

theorem no_reset_tail {cut sig : Nat → Prop} :
    Inf (fun n => sig n ∧ ∀ j,n≤j → ¬cut j) ↔ (Inf sig ∧ ¬Inf cut) := by
  constructor
  · intro h
    obtain ⟨n,_,_,q⟩ := h 0
    exact ⟨fun k => by obtain ⟨j,l,s,_⟩ := h k; exact ⟨j,l,s⟩,not_inf.mpr ⟨n,q⟩⟩
  · rintro ⟨s,no⟩; obtain ⟨k,bound⟩ := not_inf.mp no; intro t
    obtain ⟨n,le,h⟩ := s (max t k)
    exact ⟨n,by omega,h,fun j nj => bound j (by omega)⟩

theorem positive_segments {a b sig : Nat → Prop} :
    Inf (fun n => sig n ∧ Until future a b n) ↔
      Inf (fun j => Reset a b j ∧ b j ∧ Window (Reset a b) sig j) := by
  exact (inf_congr (fun _ => and_congr Iff.rfl until_first)).trans first_often

theorem negative_segments {a b sig : Nat → Prop} :
    Inf (fun n => sig n ∧ ¬Until future a b n) ↔
      Inf (fun j => Reset a b j ∧ ¬b j ∧ Window (Reset a b) sig j) ∨ (Inf sig ∧ ¬Inf (Reset a b)) := by
  have e := inf_congr (p:=fun n => sig n ∧ ¬Until future a b n)
    (q:=fun n => (sig n ∧ First (Reset a b) (fun j => ¬b j) n) ∨ (sig n ∧ ∀j,n≤j→¬Reset a b j))
    (fun n => by rw [no_until_first]; grind)
  exact e.trans (inf_or.trans (or_congr first_often no_reset_tail))

end ATLRabin.Separation
