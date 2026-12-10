import ATLRabin.CTL.ReynoldsComplete

import ATLRabin.Semantics.SchemaElimination

/-! # Shared object syntax for CTL*, one-step coalition logic and full ATL*

The raw Reynolds syntax is path-based. Boolean state formulas retain their
ordinary path meaning; `World` identifies the syntactically state-valued
expressions. Universal path quantification is the empty coalition *by
definition*, never an independent strategic operator. -/
namespace ATLRabin.Mixed
open Game
inductive F (k : Nat) (A : Type) where
  | atom : A → F k A | top
  | neg : F k A → F k A | and : F k A → F k A → F k A
  | next : F k A → F k A | until : F k A → F k A → F k A
  | ex : F k A → F k A
  | ability : {c : Coalition k // c ≠ Coalition.empty k} → F k A → F k A

namespace F
variable {k : Nat} {A B : Type}
def imp (p q : F k A) := (p.and q.neg).neg
def iffF (p q : F k A) := (p.imp q).and (q.imp p)
def disj (p q : F k A) := (p.neg.and q.neg).neg
def bot : F k A := top.neg
def box (p : F k A) := p.neg.ex.neg
def g (p : F k A) := (F.top.until p.neg).neg
def ag (p : F k A) := p.g.box
def ax (p : F k A) := p.next.box
def C (c : Coalition k) (p : F k A) := if h : c=Coalition.empty k then p.box else .ability ⟨c,h⟩ p
def P (c : Coalition k) (s : F k A) := C c s.next
def World : F k A → Prop
  | .atom _ | .top | .ex _ | .ability _ _ => True
  | .neg a => a.World | .and a b => a.World ∧ b.World | _=>False
def NextOnly : F k A → Prop
  | .atom _ | .top => True
  | .neg a | .ex a | .next a=>NextOnly a
  | .and a b | .until a b=>NextOnly a ∧ NextOnly b
  | .ability _ (.next a)=>a.World ∧ NextOnly a
  | .ability _ _=>False
theorem world_C (c : Coalition k) (p : F k A) : (C c p).World := by unfold C; split <;> trivial
@[simp] theorem C_empty (p : F k A) : C (Coalition.empty k) p=p.box := by simp [C]
def subst (ρ : A→F k B) : F k A → F k B
  | .atom i=>ρ i | .top=>.top | .neg a=>(a.subst ρ).neg
  | .and a b=>(a.subst ρ).and (b.subst ρ) | .next a=>(a.subst ρ).next
  | .until a b=>(a.subst ρ).until (b.subst ρ) | .ex a=>(a.subst ρ).ex
  | .ability c a=>.ability c (a.subst ρ)
theorem subst_C (ρ : A→F k B) (c : Coalition k) (a : F k A) :
    (C c a).subst ρ=C c (a.subst ρ) := by unfold C; split <;> rfl
theorem world_subst (ρ : A→F k B) (h : ∀i,(ρ i).World) (a : F k A) (ha : a.World) : (a.subst ρ).World := by
  induction a with
  | atom i=>exact h i
  | top | ex | ability=>trivial
  | neg p ih=>exact ih ha
  | and p q ih jh=>exact ⟨ih ha.1,jh ha.2⟩
  | next | «until»=>exact False.elim ha
def ctl (ρ : Nat→F k A) : CT.F→F k A
  | .atom i=>ρ i | .top=>.top | .neg p=>(ctl ρ p).neg | .and p q=>(ctl ρ p).and (ctl ρ q)
  | .ex p=>(ctl ρ p).ex | .next p=>(ctl ρ p).next | .until p q=>(ctl ρ p).until (ctl ρ q)
end F
mutual
  def state {k A} : State k A→F k A
    | .atom i=>.atom i | .top=>.top | .neg a=>(state a).neg
    | .and a b=>(state a).and (state b) | .can c p=>F.C c (path p)
  def path {k A} : Path k A→F k A
    | .state a=>state a | .neg a=>(path a).neg | .and a b=>(path a).and (path b)
    | .next a=>(path a).next | .until a b=>(path a).until (path b)
end
theorem state_world {k A} : ∀s : State k A,(state s).World
  | .atom _ | .top=>trivial | .neg a=>state_world a | .and a b=>⟨state_world a,state_world b⟩
  | .can c a=>F.world_C c (path a)

universe u v
variable {k : Nat} {A : Type} {X : Type u}
def Sat (G : CGS.{u,v} k X) (V : A→X→Prop) : F k A → Stream X→Nat→Prop
  | .atom i,w,t=>V i (w t) | .top,_,_=>True
  | .neg a,w,t=>¬Sat G V a w t | .and a b,w,t=>Sat G V a w t ∧ Sat G V b w t
  | .next a,w,t=>Sat G V a w (t+1)
  | .until a b,w,t=>∃j,t≤j ∧ Sat G V b w j ∧ ∀i,t≤i→i<j→Sat G V a w i
  | .ex a,w,t=>∃y : Stream X,y 0=w t ∧ G.PathLegal y ∧ Sat G V a y 0
  | .ability c a,w,t=>G.Can c.val.members (fun y=>Sat G V a y 0) (w t)
def Holds (G : CGS.{u,v} k X) (V : A→X→Prop) (p : F k A) (x : X) := Sat G V p (fun _=>x) 0
theorem isWorld (G : CGS.{u,v} k X) (V : A→X→Prop) {p : F k A} (hp : p.World) (w : Stream X) (t) :
    Sat G V p w t ↔ Holds G V p (w t) := by
  induction p with
  | atom | top | ex | ability=>rfl
  | neg p ih=>exact not_congr (ih hp)
  | and a b ih jh=>exact and_congr (ih hp.1) (jh hp.2)
  | next | «until»=>exact False.elim hp
theorem sat_C (G : CGS.{u,v} k X) (V : A→X→Prop) (c : Coalition k) (p : F k A) (w : Stream X) (i) :
    Sat G V (F.C c p) w i ↔ G.Can c.members (fun y=>Sat G V p y 0) (w i) := by
  unfold F.C; split
  · rename_i h; subst c; rw [G.empty_iff]; change (¬∃y,y 0=w i ∧ G.PathLegal y ∧ ¬Sat G V p y 0) ↔ _
    grind
  · rfl
mutual
  theorem original_state (G : CGS.{u,v} k X) (V : A→X→Prop) (s : State k A) (w : Stream X) (i) :
      Sat G V (state s) w i ↔ G.StateSat V s (w i) := by
    cases s with
    | atom | top=>rfl
    | neg a=>exact not_congr (original_state G V a w i)
    | and a b=>exact and_congr (original_state G V a w i) (original_state G V b w i)
    | can c p=>
      rw [state,sat_C]; exact Iff.of_eq (congrArg (fun P=>G.Can c.members P (w i))
        (funext fun y=>propext (original_path G V p y 0)))
  theorem original_path (G : CGS.{u,v} k X) (V : A→X→Prop) (p : Path k A) (w : Stream X) (i) :
      Sat G V (path p) w i ↔ G.PathSat V p w i := by
    cases p with
    | state a=>exact original_state G V a w i
    | neg a=>exact not_congr (original_path G V a w i)
    | and a b=>exact and_congr (original_path G V a w i) (original_path G V b w i)
    | next a=>exact original_path G V a w (i+1)
    | «until» a b=>change (∃j,i≤j ∧ _ ∧ ∀t,i≤t→t<j→_) ↔ (∃j,i≤j ∧ _ ∧ ∀t,i≤t→t<j→_)
                   simp only [original_path G V a w,original_path G V b w]
end

def frame (G : CGS.{u,v} k X) (U : Nat→X→Prop) : CT.Model X where
  edge := G.Step
  serial x := let a := fun i=>Classical.choice (G.action x i); ⟨G.delta x a,a,rfl⟩
  val := U
theorem sat_ctl (G : CGS.{u,v} k X) (V : A→X→Prop) (ρ : Nat→F k A) (ws : ∀i,(ρ i).World) (a : CT.F) (w : Stream X) (i) :
    Sat G V (F.ctl ρ a) w i ↔ (frame G (fun j=>Holds G V (ρ j))).Sat a w i := by
  induction a generalizing w i with
  | atom j=>exact isWorld G V (ws j) w i
  | top=>rfl
  | neg a h=>exact not_congr (h w i)
  | and a b h j=>exact and_congr (h w i) (j w i)
  | next a h=>exact h w (i+1)
  | «until» a b h j=>change (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_); simp only [h,j]
  | ex a h=>change (∃y,y 0=w i ∧ G.PathLegal y ∧ _) ↔ (∃y,y 0=w i ∧ G.PathLegal y ∧ _)
            simp only [h]
theorem sat_subst {B : Type} (G : CGS.{u,v} k X) (V : B→X→Prop) (ρ : A→F k B) (ws : ∀j,(ρ j).World)
    (a : F k A) (w : Stream X) (i) : Sat G V (a.subst ρ) w i ↔ Sat G (fun j=>Holds G V (ρ j)) a w i := by
  induction a generalizing w i with
  | atom j=>exact isWorld G V (ws j) w i
  | top=>rfl
  | neg a h=>exact not_congr (h w i)
  | and a b h j=>exact and_congr (h w i) (j w i)
  | next a h=>exact h w (i+1)
  | «until» a b h j=>change (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_); simp only [h,j]
  | ex a h=>change (∃y,y 0=w i ∧ G.PathLegal y ∧ _) ↔ (∃y,y 0=w i ∧ G.PathLegal y ∧ _); simp only [h]
  | ability c a h=>change G.Can _ _ _ ↔ G.Can _ _ _
                   exact Iff.of_eq (congrArg (fun P=>G.Can c.val.members P (w i)) (funext fun y=>propext (h y 0)))
end ATLRabin.Mixed
