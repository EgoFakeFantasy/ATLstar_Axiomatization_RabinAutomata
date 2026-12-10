import Std

/-! The exact eight-scheme linear certificate calculus in the manuscript §3.8.
The Boolean scheme has a finite truth-table check, not a validity oracle. -/
namespace ATLRabin.Linear

inductive F where
  | atom (n : Nat) | top | neg (a : F) | and (a b : F) | next (a : F) | until (a b : F)
deriving DecidableEq, Repr
namespace F
def bot := top.neg
def imp (a b : F) := (a.and b.neg).neg
def disj (a b : F) := (a.neg.and b.neg).neg
def iff' (a b : F) := (a.imp b).and (b.imp a)
def ev (a : F) := top.until a
def always (a : F) := a.neg.ev.neg
def all : List F → F | []=>top | f::s=>f.and (all s)
def any : List F → F | []=>bot | f::s=>f.disj (any s)
def leaves : F → List F
  | .top=>[] | .neg a=>a.leaves | .and a b=>a.leaves++b.leaves | a=>[a]
def br (v : F→Prop) : F→Prop
  | .top=>True | .neg a=>¬br v a | .and a b=>br v a ∧ br v b | a=>v a
def test (v : F→Bool) : F→Bool
  | .top=>true | .neg a=> !test v a | .and a b=>test v a && test v b | a=>v a
def trials (a : F) : List F → (F→Bool) → Bool
  | [],v=>test v a
  | k::ks,v => trials a ks (fun i=>if i=k then false else v i) &&
               trials a ks (fun i=>if i=k then true else v i)
def check (a : F) := trials a a.leaves (fun _=>false)
theorem test_eq {v w : F→Bool} (a : F) (eq : ∀k,k∈a.leaves→v k=w k) : test v a=test w a := by
  induction a with
  | top=>rfl
  | atom _ | next _ _ | «until» _ _ _ _ =>exact eq _ (.head _)
  | neg _ ih => exact congrArg (!·) (ih eq)
  | and a b ia ib => simp only [test, ia (fun k hk=>eq k (List.mem_append_left _ hk)),ib (fun k hk=>eq k (List.mem_append_right _ hk))]
theorem test_spec (v : F→Bool) (a : F) : test v a=true ↔ br (fun i=>v i=true) a := by
  induction a with
  | atom _ | top | next _ _ | «until» _ _ _ _ => simp [test,br]
  | neg _ ih => simp [test,br,←ih]
  | and _ _ ia ib => simp [test,br,ia,ib]

theorem check_complete {a : F} (ok : ∀v,br v a) : a.check=true := by
  have all (xs : List F) (v : F→Bool) : trials a xs v=true := by
    induction xs generalizing v with
    | nil=>exact (test_spec v a).2 (ok _)
    | cons k ks ih=>simp [trials,ih]
  exact all _ _
theorem check_sound {a : F} (ok : a.check=true) (v : F→Bool) : test v a=true := by
  have aux (xs : List F) (u : F→Bool) (yes : trials a xs u=true)
      (rest : ∀k,k∈a.leaves→k∉xs→u k=v k) : test v a=true := by
    induction xs generalizing u with
    | nil=>exact (test_eq a (fun k hk=>rest k hk (by simp))) ▸ yes
    | cons k ks ih=>
      obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp yes
      cases h : v k with
      | false=>
        apply ih _ lo
        intro i ina notin; by_cases e : i=k
        · simp [e,h]
        · simp [e,rest _ ina (by simp [e,notin])]
      | true=>
        apply ih _ hi
        intro i ina notin; by_cases e : i=k
        · simp [e,h]
        · simp [e,rest _ ina (by simp [e,notin])]
  exact aux _ _ ok (fun _ h n=>(n h).elim)

@[simp] theorem br_imp (v) (a b : F) : br v (a.imp b) ↔ (br v a → br v b) := by
  change (¬(br v a ∧ ¬br v b)) ↔ _; grind
@[simp] theorem br_and (v) (a b : F) : br v (a.and b) ↔ br v a ∧ br v b := Iff.rfl
@[simp] theorem br_neg (v) (a : F) : br v a.neg ↔ ¬br v a := Iff.rfl
@[simp] theorem br_disj (v) (a b : F) : br v (a.disj b) ↔ br v a ∨ br v b := by
  change (¬(¬br v a ∧ ¬br v b)) ↔ _; grind
@[simp] theorem br_iff (v) (a b : F) : br v (a.iff' b) ↔ (br v a ↔ br v b) := by simp [iff']; grind
@[simp] theorem br_top (v) : br v top := trivial
@[simp] theorem br_bot (v) : ¬br v bot := fun h=>h trivial
@[simp] theorem br_all (v) (s : List F) : br v (all s) ↔ ∀f,f∈s→br v f := by
  induction s with | nil=>simp [all] | cons a s ih=>simp [all,ih]
@[simp] theorem br_any (v) (s : List F) : br v (any s) ↔ ∃f,f∈s ∧ br v f := by
  induction s with | nil=>simp [any] | cons a s ih=>simp [any,ih]

end F
inductive HL : F→Prop
  | taut (a : F) (ok : a.check=true) : HL a
  | c1 (a : F) : HL (a.neg.neg.ev.iff' a.ev)
  | c2 (a b : F) : HL ((a.imp b).always.imp (a.always.imp b.always))
  | c3 (a : F) : HL (a.always.iff' (a.and (a.next.and a.always.next)))
  | c4 (a : F) : HL (a.neg.next.iff' a.next.neg)
  | c5 (a b : F) : HL ((a.imp b).next.imp (a.next.imp b.next))
  | c6 (a : F) : HL ((a.imp a.next).always.imp (a.imp a.always))
  | c7 (a b : F) : HL ((a.until b).iff' (b.disj (a.and (a.until b).next)))
  | c8 (a b : F) : HL ((a.until b).imp b.ev)
  | mp {a b} : HL a → HL (a.imp b) → HL b
  | gen {a} : HL a → HL a.always

abbrev Ent (a b : F) := HL (a.imp b)
def Cons (a : F) := ¬HL a.neg

theorem taut {a} (p : ∀v,F.br v a) : HL a := .taut _ (F.check_complete p)
theorem lift1 {a b} (h : HL a) (p : ∀v,F.br v a→F.br v b) : HL b :=
  .mp h (taut (fun v=>(F.br_imp _ _ _).2 (p v)))
theorem lift2 {a b c} (h : HL a) (k : HL b) (p : ∀v,F.br v a→F.br v b→F.br v c) : HL c :=
  .mp k (lift1 h (fun v h=>(F.br_imp _ _ _).2 (p v h)))
theorem eb {a b} (p : ∀v,F.br v a→F.br v b) : Ent a b :=
  taut (fun v=>(F.br_imp _ _ _).2 (p v))
theorem refl (a) : Ent a a := eb (fun _ h=>h)
theorem trans {a b c} (ab : Ent a b) (bc : Ent b c) : Ent a c :=
  lift2 ab bc (by intro v; simp; grind)
theorem both {a b c} (ab : Ent a b) (ac : Ent a c) : Ent a (b.and c) :=
  lift2 ab ac (by intro v; simp; grind)
theorem gmono {a b} (ab : Ent a b) : Ent a.always b.always := .mp (.gen ab) (.c2 a b)
theorem ng {a} (p : HL a) : HL a.next := .mp (.gen p) (lift1 (.c3 a) (by intro v; simp; grind))
theorem xmono {a b} (ab : Ent a b) : Ent a.next b.next := .mp (ng ab) (.c5 a b)
theorem xand (a b : F) : Ent (a.next.and b.next) (a.and b).next := by
  have t : HL (a.imp (b.imp (a.and b))) := taut (by intro v; simp; grind)
  exact lift2 (xmono t) (.c5 b (a.and b)) (by intro v; simp; grind)
theorem xall {z : F} {s : List F} (h : ∀a,a∈s→Ent z a.next) : Ent z (F.all s).next := by
  induction s with
  | nil=>exact lift1 (ng (taut (a:=F.top) F.br_top)) (by intro v; simp [F.all]; grind)
  | cons a s ih=> exact trans (both (h a (.head _)) (ih (fun _ e=>h _ (.tail _ e)))) (xand _ _)
theorem ent_all {z : F} {s : List F} (h : ∀a,a∈s→Ent z a) : Ent z (F.all s) := by
  induction s with
  | nil=>exact eb (by simp [F.all])
  | cons a s ih=>exact both (h _ (.head _)) (ih (fun _ e=>h _ (.tail _ e)))
theorem any_ent {z : F} {s : List F} (h : ∀a,a∈s→Ent a z) : Ent (F.any s) z := by
  induction s with
  | nil=>exact eb (by simp [F.any])
  | cons a s ih=>exact lift2 (h _ (.head _)) (ih (fun _ e=>h _ (.tail _ e))) (by intro v; simp [F.any]; grind)
end ATLRabin.Linear
