import ATLRabin.Coalitions.GeneratedComponent

import ATLRabin.Coalitions.TypedFrame

/-! # Realization of observed effects at genuine Kripke successors

Only successor colors actually present are assigned indices. The local
selector in the Pauly representation restores every individual successor.
-/
namespace ATLRabin.Mixed
open OneStep
structure Observed {X B : Type} (k : Nat) (M : CT.Model X) (typ : X→B) where
  z : X→Mask k→(B→Prop)→Prop
  full (x c) : z x c (fun _=>True)
  live (x c) : ¬z x c (fun _=>False)
  empty (x b) : z x Mask.bot b ↔ ∀y,M.edge x y→b (typ y)
  grand (x b) : z x Mask.top b ↔ ¬z x Mask.bot (fun a=>¬b a)
  localRule {x c b d} : (∀y,M.edge x y→b (typ y)→d (typ y))→z x c b→z x c d
  super {x c d b f} : Mask.Apart c d→z x c b→z x d f→z x (Mask.union c d) (fun a=>b a ∧ f a)
namespace Observed
variable {k : Nat} {B X : Type} {M : CT.Model X} {typ : X→B}
  (O : Observed k M typ) (finite : Covered X)
abbrev Succ (x : X) := {y : X // M.edge x y}
abbrev Present (x : X) := {b : B // ∃y,M.edge x y ∧ typ y=b}
def present (x) (t : Succ (M:=M) x) : Present (M:=M) (typ:=typ) x := ⟨typ t.val,t.val,t.property,rfl⟩
theorem present_onto (x) (t : Present (M:=M) (typ:=typ) x) : ∃s,present x s=t := by
  obtain ⟨y,e,color⟩:=t.property; exact ⟨⟨y,e⟩,Subtype.ext color⟩
noncomputable def count (x : X) := CT.Numbering.ofCovered (Covered.subtype finite (M.edge x))
noncomputable def colors (x : X) := CT.Numbering.ofCovered (Covered.image (Covered.subtype finite (M.edge x)) (present (typ:=typ) x) (present_onto x))
noncomputable def refineAt (x : X) : Effect.Refinement (count finite (M:=M) x).size (colors finite (M:=M) (typ:=typ) x).size where
  typeOf j := (colors finite x).code (present x ((count finite x).elem j))
  onto j := by
    obtain ⟨y,eq⟩:=present_onto x ((colors finite (M:=M) (typ:=typ) x).elem j)
    exact ⟨(count finite x).code y,by simp [CT.Numbering.decode,eq,CT.Numbering.encode]⟩
noncomputable def frameAt (x : X) : LocalTable k (colors finite (M:=M) (typ:=typ) x).size B where
  typ i := ((colors finite x).elem i).val
  separate i j eq := (colors finite x).encode i ▸ (colors finite x).encode j ▸ congrArg (colors finite x).code (Subtype.ext eq)
  z := O.z x
  topRule := O.full x
  botRule := O.live x
  grandRule := O.grand x
  disjointRule := O.super
  emptyRule b := by
    rw [O.empty]; constructor
    · intro h i; obtain ⟨y,e,t⟩:=((colors finite (typ:=typ) (M:=M) x).elem i).property; exact t ▸ h y e
    · intro h y e; simpa [CT.Numbering.decode,present] using h ((colors finite (M:=M) (typ:=typ) x).code (present x ⟨y,e⟩))
  localRule h := O.localRule (fun y e=>by simpa [CT.Numbering.decode,present] using h ((colors finite (M:=M) (typ:=typ) x).code (present x ⟨y,e⟩)))
noncomputable def build (owner : Fin k) : TypedFrame k X B where
  owner := owner
  size := fun x=>(colors finite (typ:=typ) (M:=M) x).size
  arity := fun x=>(count finite (M:=M) x).size
  menu := O.frameAt finite
  color := refineAt finite
  next x j := ((count finite (M:=M) x).elem j).val
theorem edges (owner : Fin k) (x z) : (O.build finite owner).game.Step x z ↔ M.edge x z := by
  rw [TypedFrame.same_edges]; constructor
  · rintro ⟨j,rfl⟩; exact ((count finite x).elem j).property
  · intro e; exact ⟨(count finite x).code ⟨z,e⟩,congrArg Subtype.val ((count finite x).decode ⟨z,e⟩)⟩
theorem realizes (owner : Fin k) (x : X) (c : Mask k) (b : B→Prop) :
    (O.build finite owner).game.Can c (fun w=>b (typ (w 1))) x ↔ O.z x c b := by
  apply TypedFrame.realizes_table (O.build finite owner) x c b (fun y=>b (typ y))
  intro j; change b (typ ((count finite (M:=M) x).elem j).val) ↔ b (((colors finite x).elem ((colors finite x).code _)).val)
  rw [CT.Numbering.decode]; rfl
end Observed

namespace Shape
open Classical
variable (S : Shape k n) {X : Type} (M : CT.Model X)
noncomputable def color (x : X) : Bits n := fun i=>decide (M.Truth (S.q i) x)
theorem boolean (x : X) (b : Test n) : M.Truth (Table.ctl S.q b) x ↔ b (S.color M x) := Table.ctl_sat ..
noncomputable def ofMask (c : Mask k) : Coalition k := fun i=>decide (c i)
theorem team_members (c : Coalition k) : ofMask c.members=c := by funext i; exact Bool.eq_iff_iff.mpr decide_eq_true_iff
theorem team_empty : ofMask (Mask.bot : Mask k)=Coalition.empty k := by funext i; exact decide_eq_false (fun h : False=>h)
theorem team_grand : ofMask (Mask.top : Mask k)=Coalition.grand k := by funext i; exact decide_eq_true (True.intro)
theorem team_union (c d : Mask k) : ofMask (Mask.union c d)=Team.union (ofMask c) (ofMask d) := by
  funext i; by_cases v:c i <;> by_cases w:d i <;> simp [ofMask,Mask.union,Team.union,v,w]
theorem team_apart {c d : Mask k} (h:Mask.Apart c d) : Team.Apart (ofMask c) (ofMask d) := by
  intro i a b; exact h i (by simpa [ofMask,Coalition.members] using a) (by simpa [ofMask,Coalition.members] using b)
noncomputable def observe (ws:∀i,(S.q i).StateLike) (h : ∀x,M.Truth S.rules x) : Observed k M (S.color M) where
  z x c b := M.Truth (S.label (ofMask c) b) x
  full x c := S.use_clause M (h x) (.top (ofMask c))
  live x c := S.use_clause M (h x) (.live (ofMask c))
  empty x b := by
    rw [team_empty]; have e := (M.iff_sat ..).mp (S.use_clause M (h x) (.empty b))
    exact e.trans ((M.ax_state (Table.ctl_world ws b) x).trans (by simp only [S.boolean M]))
  grand x b := by rw [team_grand,team_empty]; exact (M.iff_sat ..).mp (S.use_clause M (h x) (.grand b))
  localRule {x c b d} le := by
    have rule := (M.imp_sat ..).mp (S.use_clause M (h x) (.local (ofMask c) b d))
    apply (M.imp_sat ..).mp (rule _)
    apply (M.ax_state (p:=(Table.ctl S.q b).imp (Table.ctl S.q d)) ⟨Table.ctl_world ws b,Table.ctl_world ws d⟩ x).mpr
    intro y ey; apply (M.imp_sat ..).mpr; intro hb
    exact (S.boolean M y d).mpr (le y ey ((S.boolean M y b).mp hb))
  super {x c d b f} hc hb hd := by
    have law := S.use_clause M (h x) (.super (ofMask c) (ofMask d) b f)
    simp only [clause,if_pos (team_apart hc)] at law
    rw [team_union]; exact (M.imp_sat ..).mp law ⟨hb,hd⟩
end Shape
end ATLRabin.Mixed
