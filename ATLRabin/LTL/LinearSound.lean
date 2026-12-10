import ATLRabin.LTL.LinearComplete

namespace ATLRabin.Linear
open F

@[simp] theorem word_neg (w) (a : F) (n : Nat) : Holds w a.neg n ↔ ¬Holds w a n := Iff.rfl
@[simp] theorem word_and (w) (a b : F) (n : Nat) : Holds w (a.and b) n ↔ Holds w a n ∧ Holds w b n := Iff.rfl
@[simp] theorem word_imp (w) (a b : F) (n : Nat) : Holds w (a.imp b) n ↔ (Holds w a n→Holds w b n) := by
  change (¬(Holds w a n ∧ ¬Holds w b n)) ↔ _; grind
@[simp] theorem word_disj (w) (a b : F) (n : Nat) : Holds w (a.disj b) n ↔ (Holds w a n ∨ Holds w b n) := by
  change (¬(¬Holds w a n ∧ ¬Holds w b n)) ↔ _; grind
@[simp] theorem word_iff (w) (a b : F) (n : Nat) : Holds w (a.iff' b) n ↔ (Holds w a n ↔ Holds w b n) := by simp [F.iff']; grind
@[simp] theorem word_x (w) (a : F) (n : Nat) : Holds w a.next n ↔ Holds w a (n+1) := Iff.rfl
@[simp] theorem word_ev (w) (a : F) (n : Nat) : Holds w a.ev n ↔ ∃j,n≤j ∧ Holds w a j :=
  ⟨fun ⟨j,l,b,_⟩=>⟨j,l,b⟩,fun ⟨j,l,b⟩=>⟨j,l,b,fun _ _ _=>trivial⟩⟩
@[simp] theorem word_g (w) (a : F) (n : Nat) : Holds w a.always n ↔ ∀j,n≤j→Holds w a j := by
  simp [always]

theorem semantic_br (w) (i : Nat) (a : F) : F.br (fun z=>Holds w z i) a ↔ Holds w a i := by
  induction a with
  | atom _ | next _ _ | «until» _ _ _ _ | top =>rfl
  | neg a ih=>exact not_congr ih
  | and a b ia ib=>exact and_congr ia ib
theorem word_until (w : Word) (a b : F) (n : Nat) :
    Holds w (a.until b) n ↔ (Holds w b n ∨ (Holds w a n ∧ Holds w (a.until b) (n+1))) := by
  constructor
  · rintro ⟨j,nj,bj,bef⟩; by_cases e : n=j
    · exact .inl (e ▸ bj)
    · exact .inr ⟨bef n (Nat.le_refl _) (by omega),j,by omega,bj,fun k h l=>bef k (by omega) l⟩
  · rintro (bn|⟨an,j,le,bj,bef⟩)
    · exact ⟨n,Nat.le_refl _,bn,fun _ h l=>by omega⟩
    · exact ⟨j,by omega,bj,fun k h l=>by by_cases e : n=k; exact e ▸ an; exact bef k (by omega) l⟩

theorem sound {a : F} (p : HL a) : ∀w : Word,∀n,Holds w a n := by
  induction p with
  | taut a ok =>
    intro w n; classical
    let v : F→Bool := fun z=>decide (Holds w z n)
    have ht := (test_spec v a).1 (check_sound ok v)
    have e : (fun z=>v z=true)=(fun z=>Holds w z n) := funext (fun z=>propext (by simp [v]))
    exact (semantic_br w n a).1 (e ▸ ht)
  | c1 a => intro w n; simp
  | c2 a b => intro w n; simp; grind
  | c3 a =>
    intro w n; simp only [word_iff,word_and,word_x,word_g]
    constructor
    · intro h; exact ⟨h n (by omega),h (n+1) (by omega),fun j hj=>h j (by omega)⟩
    · rintro ⟨pn,_,tail⟩ j le; by_cases eq : j=n; exact eq ▸ pn; exact tail j (by omega)
  | c4 a => intro w n; simp
  | c5 a b => intro w n; simp
  | c6 a =>
    intro w n; simp only [word_imp,word_g,word_x]
    intro step now j le; induction le with
    | refl=> exact now
    | step h ih=>exact step _ h ih
  | c7 a b => intro w n; simpa only [word_iff,word_disj,word_and,word_x] using word_until w a b n
  | c8 a b=> intro w n; simp only [word_imp,word_ev]; exact fun ⟨j,l,b,_⟩=>⟨j,l,b⟩
  | mp _ _ ih ij=>exact fun w n=>(word_imp _ _ _ _).1 (ij w n) (ih w n)
  | gen _ ih=>exact fun w n=>(word_g _ _ _).2 (fun j _=>ih w j)

theorem linear_certificate_calculus (a : F) : HL a ↔ ∀w : Word,Holds w a 0 :=
  ⟨fun h w=>sound h w 0,weak_complete a⟩

end ATLRabin.Linear
