import ATLRabin.Automata.InfinitaryTests

/-! # Unconditional normalisation of every future LTL template

`Dir.toInf` constructs a Boolean combination of infinitely recurring
pure-past tests, without an oracle or a determinisation library.
The register for a future until is eliminated by the first-decisive-event
decomposition; Boolean and next constructors are reduced structurally. -/

namespace ATLRabin.Separation
namespace Dir
universe u
variable {A B : Type u}

def futureErase (a : Dir A) {B : Type u} (names : A → B) (q : Dir (Option B)) : InfExpr B :=
  match a with
  | .atom i => .gf (plug (.atom (names i)) id q)
  | .top => .gf (plug .top id q)
  | .neg a => futureErase a names (plug (.neg head) add1 q)
  | .and a b => (futureErase b (add1 ∘ names) (plug (.and second head) add2 q)).bind (futureErase a names)
  | .step a => (stepInf head (ren (beneath add1) q)).bind (futureErase a names)
  | .until a b =>
    let z := untilInf second head (ren (beneath add2) q)
    (z.bind (futureErase b (add1 ∘ names))).bind (futureErase a names)

theorem futureErase_correct (a : Dir A) {B : Type u} (names : A → B) (q : Dir (Option B)) (e : Val B) :
    (futureErase a names q).sem e ↔ Inf (Past (consVal (Fut (fun i => e (names i)) a) e) q) := by
  induction a generalizing B with
  | atom i => exact inf_congr (fun n => Iff.of_eq (congrFun (plug_correct previous e (.atom (names i)) id q) n))
  | top => exact inf_congr (fun n => Iff.of_eq (congrFun (plug_correct previous e .top id q) n))
  | neg a ih =>
    rw [futureErase,ih]
    exact inf_congr (fun n => Iff.of_eq (congrFun (plug_correct previous _ (.neg head) add1 q) n))
  | and a b ia ib =>
    rw [futureErase,InfExpr.bind_correct _ (fun q => ia names q e),ib]
    exact inf_congr (fun n => Iff.of_eq (congrFun (plug_correct previous _ (.and second head) add2 q) n))
  | step a ih =>
    let va := Fut (fun i => e (names i)) a
    let ea := consVal va e
    rw [futureErase,InfExpr.bind_correct _ (fun q => ih names q e),stepInf_correct]
    have h := beneath_correct previous ea (fun n => va (n+1)) add1 q
    have eq : (fun n => va (n+1)) = Fut (fun i => e (names i)) (.step a) :=
      funext (fun n => propext (step_fut va n).symm)
    change Inf (Past (consVal (fun n => va (n+1)) ea) (ren (beneath add1) q)) ↔ _
    exact (inf_congr (fun n => Iff.of_eq (congrFun h n))).trans (by rw [eq]; rfl)
  | «until» a b ia ib =>
    let va := Fut (fun i => e (names i)) a
    let vb := Fut (fun i => e (names i)) b
    let es := consVal vb (consVal va e)
    rw [futureErase,InfExpr.bind_correct _ (fun q => ia names q e),
      InfExpr.bind_correct _ (fun q => ib (add1 ∘ names) q _),untilInf_correct]
    exact inf_congr (fun n => Iff.of_eq (congrFun (beneath_correct previous es (Until future va vb) add2 q) n))

def atStart {A} : Dir A := .neg (.step .top)
def rememberInitial {A} : Dir (Option A) := Dir.until .top (.and atStart head)

theorem past_start {A} (e : Val A) (n : Nat) : Past e atStart n ↔ n=0 := by
  cases n with
  | zero => simp [atStart,denote]
  | succ n => simp [atStart,denote]

theorem initial_often {A} (e : Val A) (p : Nat → Prop) : Inf (Past (consVal p e) rememberInitial) ↔ p 0 := by
  have eq (n : Nat) : Past (consVal p e) rememberInitial n ↔ p 0 := by
    change Until previous (fun _ => True) (fun i => Past (consVal p e) atStart i ∧ p i) n ↔ p 0
    rw [previous_interval]
    constructor
    · rintro ⟨j,_,⟨st,yes⟩,_⟩; exact (past_start _ j).mp st ▸ yes
    · intro yes; exact ⟨0,Nat.zero_le _,⟨(past_start _ 0).mpr rfl,yes⟩,fun _ _ _ => trivial⟩
  constructor
  · intro h; obtain ⟨j,_,good⟩ := h 0; exact (eq j).mp good
  · intro ok n; exact ⟨n,Nat.le_refl _,(eq n).mpr ok⟩

def toInf (a : Dir A) : InfExpr A := futureErase a id rememberInitial

theorem toInf_correct (a : Dir A) (e : Val A) : (toInf a).sem e ↔ Fut e a 0 :=
  (futureErase_correct a id _ e).trans (initial_often e _)

end Dir
end ATLRabin.Separation
