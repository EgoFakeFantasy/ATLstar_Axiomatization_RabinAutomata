import ATLRabin.CTL.ReynoldsCalculus

import ATLRabin.LTL.LinearRoute

/-! # The limit closure scheme on actual paths

Positive-length finite return segments are concatenated. Distinct visits
need not be distinct worlds; no finiteness, finite branching or fairness
choice is implicit in the limit path. -/

namespace ATLRabin.CT
open Game Linear
namespace Model
variable {X : Type} (M : Model X)
def ValidAtAll (a : CT.F) := ∀ w : Stream X,M.Legal w → ∀i,M.Sat a w i
@[simp] theorem imp_sat (a b) (w : Stream X) (i) : M.Sat (CT.F.imp a b) w i ↔ (M.Sat a w i→M.Sat b w i) := by
  change (¬(_ ∧ ¬_)) ↔ _; grind
@[simp] theorem g_sat (a : CT.F) (w : Stream X) (i) : M.Sat a.g w i ↔ ∀ j,i≤j→M.Sat a w j := by
  change (¬∃j,i≤j ∧ ¬_ ∧ ∀t,i≤t→t<j→True) ↔ _; grind
@[simp] theorem a_sat (a : CT.F) (w : Stream X) (i) :
    M.Sat a.box w i ↔ ∀v : Stream X,v 0=w i → M.Legal v → M.Sat a v 0 := by
  change (¬∃v,v 0=w i ∧ M.Legal v ∧ ¬_) ↔ _; grind
@[simp] theorem conj_sat (fs : List CT.F) (w : Stream X) (i) : M.Sat (.conj fs) w i ↔ ∀f,f∈fs → M.Sat f w i := by
  induction fs with | nil=>simp [CT.F.conj,Sat] | cons f fs ih=>change (_ ∧ M.Sat (.conj _) _ _) ↔ _; rw [ih]; simp
@[simp] theorem sem_br (c : CT.F) (w : Stream X) (i) : c.br (fun p=>M.Sat p w i) ↔ M.Sat c w i := by
  induction c with
  | atom | top | ex | next | «until»=>rfl
  | neg a i=>exact not_congr i | and a b i j=>exact and_congr i j
theorem stable {c : CT.F} (h : c.StateLike) (w : Stream X) (i) : M.Sat c w i ↔ M.Truth c (w i) := by
  induction c with
  | atom | top | ex=>rfl
  | neg c ih=>exact not_congr (ih h)
  | and c d ih jh=>exact and_congr (ih h.1) (jh h.2)
  | next | «until»=>exact False.elim h

inductive Reach : X → X → Prop
  | refl (x) : Reach x x
  | left {x y z} : M.edge x y → Reach y z → Reach x z
theorem trans {x y z} (h : M.Reach x y) (k : M.Reach y z) : M.Reach x z := by
  induction h with | refl=>exact k | left e _ ih=>exact .left e (ih k)
theorem reaches {w : Stream X} (hw : M.Legal w) (j) : M.Reach (w 0) (w j) := by
  induction j with | zero=>exact .refl _ | succ j ih=>exact M.trans ih (.left (hw j) (.refl _))
def pre (x : X) (w : Stream X) : Stream X | 0=>x | i+1=>w i
theorem prepend {x : X} {w : Stream X} (e : M.edge x (w 0)) (hw : M.Legal w) : M.Legal (pre x w) := by
  intro j; cases j with | zero=>exact e | succ j=>exact hw j
theorem visits {x z} (h : M.Reach x z) : ∃w : Stream X,w 0=x ∧ M.Legal w ∧ ∃ j,w j=z := by
  induction h with
  | refl x=>obtain ⟨w,st,leg⟩ := M.has_path x; exact ⟨w,st,leg,0,st⟩
  | @left x y z e _ ih=>
    obtain ⟨w,st,leg,j,hj⟩ := ih
    exact ⟨pre x w,rfl,M.prepend (st.symm ▸ e) leg,j+1,hj⟩

theorem ag_state {p : CT.F} (state : p.StateLike) (w : Stream X) (i) :
    M.Sat p.ag w i ↔ ∀z,M.Reach (w i) z → M.Truth p z := by
  rw [CT.F.ag,a_sat]; constructor
  · intro h z reach; obtain ⟨v,st,leg,j,hj⟩ := M.visits reach
    exact hj ▸ (M.stable state v j).mp ((M.g_sat ..).mp (h v st leg) j (Nat.zero_le _))
  · intro h v st leg; apply (M.g_sat ..).mpr; intro j _
    exact (M.stable state v j).mpr (h _ (st ▸ M.reaches leg j))

structure Return (P Q : X→Prop) (x : X) where
  seg : Linear.Seg M.edge x
  pos : 0<seg.len
  hit : P seg.tip
  mid : ∀i,0<i→i<seg.len→Q (seg.atN i)

theorem concatenate (P Q : X→Prop) (x : X) (base : P x)
    (choose : ∀z,M.Reach x z → P z → Nonempty (M.Return P Q z)) :
    ∃w : Stream X,w 0=x ∧ M.Legal w ∧ ∀i,∃j,i≤j ∧ P (w j) ∧ ∀t,i≤t→t<j→Q (w t) := by
  classical
  let special (z : X) := M.Reach x z ∧ P z
  let sel (z : X) (h:special z) := Classical.choice (choose z h.1 h.2)
  let fallback (z : X) : Linear.Seg M.edge z := Linear.Seg.step (M.serial z).choose_spec
  let B : Linear.Agenda X M.edge := {
    chunk := fun z=>if h:special z then (sel z h).seg else fallback z
    pos := fun z=>by by_cases h:special z; simpa [h] using (sel z h).pos; simp [h,fallback,Linear.Seg.step] }
  have good (j) : special (B.start x j) := by
    induction j with
    | zero=>exact ⟨.refl _,base⟩
    | succ j ih=>
      have leg := B.steps x
      have rz := M.reaches (w:=B.route x) leg (B.clock x (j+1))
      rw [B.at_base x (j+1),show B.route x 0=x from B.at_base x 0] at rz
      refine ⟨rz,?_⟩; change P (B.chunk (B.start x j)).tip
      simpa [B,ih] using (sel (B.start x j) ih).hit
  refine ⟨B.route x,B.at_base x 0,B.steps x,?_⟩
  intro i; obtain ⟨j,l,r⟩ := B.index_spec x i
  by_cases fst : B.clock x j=i
  · refine ⟨i,Nat.le_refl _,?_,fun t h lt=>by omega⟩; rw [←fst,B.at_base]; exact (good j).2
  · let stop := B.clock x (j+1)
    refine ⟨stop,Nat.le_of_lt r,?_,?_⟩
    · rw [B.at_base]; exact (good (j+1)).2
    · intro t ti ts; let d := t-B.clock x j
      have sum : B.clock x j+d=t := by dsimp [d]; omega
      have bounds : 0<d ∧ d<(B.chunk (B.start x j)).len := by
        change t<B.clock x j+(B.chunk (B.start x j)).len at ts
        dsimp [d]; omega
      rw [←sum,B.at_inside x j d bounds.2]
      have ok := good j
      have e1 : B.chunk (B.start x j)=(sel _ ok).seg := by simp [B,ok]
      rw [e1]; exact (sel _ ok).mid d bounds.1 (e1 ▸ bounds.2)

theorem lc_valid (a b : CT.F) : M.ValidAtAll (CT.F.lc a b) := by
  intro v _ i
  rw [CT.F.lc,imp_sat,imp_sat]; intro premise init
  let P := M.Truth a.ex
  let Q := M.Truth b.ex
  let u := b.ex.until a.ex
  let x := v i
  have law := (M.ag_state (p:=a.ex.imp u.next.ex) (show (a.ex.imp u.next.ex).StateLike from ⟨trivial,trivial⟩) v i).mp premise
  have choose (z) (reach : M.Reach x z) (pz : P z) : Nonempty (M.Return P Q z) := by
    have step := (M.imp_sat ..).mp (law z reach) pz
    obtain ⟨w,st,hw,j,lo,endp,between⟩ := step
    let s : Linear.Seg M.edge z := ⟨j,w,st,fun n _=>hw n⟩
    exact ⟨⟨s,lo,endp,fun n pos lt=>between n pos lt⟩⟩
  obtain ⟨w,st,leg,persist⟩ := M.concatenate P Q x init choose
  exact ⟨w,st,leg,(M.g_sat ..).mpr (fun j _=>persist j)⟩
end Model
end ATLRabin.CT
