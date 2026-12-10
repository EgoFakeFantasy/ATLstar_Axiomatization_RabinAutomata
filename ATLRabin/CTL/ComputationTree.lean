import ATLRabin.CTL.RegularTrees

import ATLRabin.Automata.CompilerCertificates

/-! # Path syntax and full-path CTL* truth

Reynolds 2001 uses a single formula sort read on paths: propositional
letters denote states and E switches to any complete path with the
same current state. There is no bundle or path-varying atomic valuation.
-/

namespace ATLRabin.CT
open Game Separation Separation.Dir
inductive F where
  | atom : Nat → F | top
  | neg : F → F | and : F → F → F
  | next : F → F | until : F → F → F | ex : F → F
deriving DecidableEq,Repr
namespace F
def closure : F → List F
  | f@(.atom _) | f@(.top) => [f]
  | f@(.neg p) | f@(.next p) | f@(.ex p) => f :: closure p
  | f@(.and p q) | f@(.until p q) => f::(closure p++closure q)
theorem self_mem (f : F) : f∈f.closure := by cases f <;> exact .head _
def subClosed (L : List F) := ∀g,g∈L → ∀f,f∈g.closure → f∈L
theorem closure_closed (g : F) : subClosed g.closure := by
  intro u hu a ha
  induction g with
  | atom | top => simp_all [closure]
  | neg c ih | next c ih | ex c ih =>
    simp only [closure,List.mem_cons] at hu
    rcases hu with rfl|ht
    · exact ha
    · exact .tail _ (ih ht)
  | and c d ic id | «until» c d ic id =>
    simp only [closure,List.mem_cons,List.mem_append] at hu
    rcases hu with rfl|ht|ht
    · exact ha
    · exact .tail _ (List.mem_append_left _ (ic ht))
    · exact .tail _ (List.mem_append_right _ (id ht))
def lin : F → Dir F
  | f@(.atom _) | f@(.ex _) => .atom f
  | .top=>.top | .neg c=>.neg c.lin | .and c d=>.and c.lin d.lin
  | .next c=>.step c.lin | .until c d=>.until c.lin d.lin
end F

structure Model (X : Type u) where
  edge : X → X → Prop
  serial : ∀ x,∃z,edge x z
  val : Nat → X → Prop
namespace Model
variable {X : Type u} (M : Model X)
def Legal (w : Stream X) := ∀ n,M.edge (w n) (w (n+1))
def Sat : F → Stream X → Nat → Prop
  | .atom p,w,i=>M.val p (w i)
  | .top,_,_=>True
  | .neg f,w,i=>¬Sat f w i
  | .and f g,w,i=>Sat f w i ∧ Sat g w i
  | .next f,w,i=>Sat f w (i+1)
  | .until f g,w,i=>∃j,i≤j ∧ Sat g w j ∧ ∀t,i≤t→t<j→Sat f w t
  | .ex f,w,i=>∃v : Stream X,v 0=w i ∧ M.Legal v ∧ Sat f v 0

def Truth (f : F) (x : X) := M.Sat f (fun _=>x) 0
theorem sat_lin (f : F) (w : Stream X) (i : Nat) :
    M.Sat f w i ↔ Fut (fun p n=>M.Truth p (w n)) f.lin i := by
  induction f generalizing i with
  | atom | ex | top => rfl
  | neg a h => exact not_congr (h i)
  | and a b h g=>exact and_congr (h i) (g i)
  | next a h=>exact (h (i+1)).trans (step_fut _ i).symm
  | «until» a b h g=>
    change (∃ j,i≤j ∧ _ ∧ ∀t,i≤t→t<j→_) ↔ Until future _ _ i
    rw [future_interval]; simp only [←h,←g]

theorem legal_shift (w : Stream X) (hw : M.Legal w) (j : Nat) :
    M.Legal (fun n=>w (j+n)) := fun n=>hw (j+n)
theorem has_path (x : X) : ∃w : Stream X,w 0=x ∧ M.Legal w := by
  let nxt (x:X) := (M.serial x).choose
  let w : Stream X := Nat.rec x (fun _ z=>nxt z)
  exact ⟨w,rfl,fun n=>(M.serial (w n)).choose_spec⟩
end Model

theorem linear_congr {AP : Type} {e h : Val AP} {i j : Nat} (a : Dir AP)
    (ok : ∀ p t,e p (i+t) ↔ h p (j+t)) : Fut e a i ↔ Fut h a j := by
  induction a generalizing i j with
  | atom p => exact ok p 0
  | top=>rfl
  | neg p ih=>exact not_congr (ih ok)
  | and p q ph qh=>exact and_congr (ph ok) (qh ok)
  | step p ph=>
    change Step future _ _ ↔ Step future _ _
    rw [step_fut,step_fut]; apply ph; intro a t; simpa only [Nat.add_assoc] using ok a (1+t)
  | «until» p q ph qh=>
    change Until future _ _ i ↔ Until future _ _ j
    rw [future_interval,future_interval]
    constructor
    · rintro ⟨z,hiz,hz,pr⟩
      refine ⟨j+(z-i),by omega,(qh (i:=z) (j:=j+(z-i)) ?_).mp hz,?_⟩
      · intro a t; simpa only [show z+t=i+((z-i)+t) by omega,Nat.add_assoc] using ok a ((z-i)+t)
      · intro m hm lt; apply (ph (i:=i+(m-j)) (j:=m) ?_).mp (pr _ (by omega) (by omega))
        intro a t; simpa only [show m+t=j+((m-j)+t) by omega,Nat.add_assoc] using ok a ((m-j)+t)
    · rintro ⟨z,hjz,hz,pr⟩
      refine ⟨i+(z-j),by omega,(qh (i:=i+(z-j)) (j:=z) ?_).mpr hz,?_⟩
      · intro a t; simpa only [show z+t=j+((z-j)+t) by omega,Nat.add_assoc] using ok a ((z-j)+t)
      · intro m hm lt; apply (ph (i:=m) (j:=j+(m-i)) ?_).mpr (pr _ (by omega) (by omega))
        intro a t; simpa only [show m+t=i+((m-i)+t) by omega,Nat.add_assoc] using ok a ((m-i)+t)
end ATLRabin.CT
