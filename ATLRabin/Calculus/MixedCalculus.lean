import ATLRabin.Coalitions.PaulyMoves

/-! # The mixed Hilbert rules, with an explicit slot for GW and GE

Every CTL* imported line carries a finite Reynolds proof, not a validity
oracle. World substitution is restricted syntactically; path quantifiers
use all complete paths. The base instance has no added rule or theorem.
-/
namespace ATLRabin.Mixed
open Game
structure Extras (k : Nat) where
  fact : (A : Type) → F k A → Prop
  step : (A B : Type) → F k A → F k B → Prop
def base (k : Nat) : Extras k := ⟨fun _ _=>False,fun _ _ _ _=>False⟩

inductive Deriv {k : Nat} (R : Extras k) : {A : Type} → F k A → Prop where
  | ctl {a : CT.F} (p : CT.Derives a) (ρ : Nat→F k A) (world : ∀i,(ρ i).World) : Deriv R (F.ctl ρ a)
  | mp {a b : F k A} : Deriv R a → Deriv R (a.imp b) → Deriv R b
  | genG {a : F k A} : Deriv R a → Deriv R a.g
  | genA {a : F k A} : Deriv R a → Deriv R a.box
  | subst {a : F k A} (ρ : A→F k B) (world : ∀i,(ρ i).World) : Deriv R a → Deriv R (a.subst ρ)
  | top (c : Coalition k) : Deriv R (A:=A) (F.P c .top)
  | live (c : Coalition k) : Deriv R (A:=A) (F.P c .bot).neg
  | maximal (a : F k A) : a.World → Deriv R ((F.P (Coalition.empty k) a.neg).neg.imp (F.P (Coalition.grand k) a))
  | super (c d : Coalition k) (a b : F k A) : Team.Apart c d → a.World → b.World →
      Deriv R (((F.P c a).and (F.P d b)).imp (F.P (Team.union c d) (a.and b)))
  | mono (c : Coalition k) {a b : F k A} : a.World → b.World → Deriv R (a.imp b) →
      Deriv R ((F.P c a).imp (F.P c b))
  | extra {a : F k A} : R.fact A a → Deriv R a
  | infer {a : F k A} {b : F k B} : R.step A B a b → Deriv R a → Deriv R b

universe u v
def Valid {k A} (a : F k A) := ∀{X : Type u} (G : CGS.{u,v} k X) (V : A→X→Prop)
  (w : Stream X),G.PathLegal w→∀i,Sat G V a w i
def Extras.Reliable {k} (R : Extras k) :=
  (∀{A a},R.fact A a→Valid.{u,v} a) ∧ (∀{A B a b},R.step A B a b→Valid.{u,v} a→Valid.{u,v} b)
theorem base_reliable (k) : (base k).Reliable.{u,v} := ⟨fun h=>False.elim h,fun h=>False.elim h⟩
theorem holds_of_valid {k A} {a : F k A} (ha : a.World) (p : Valid.{u,v} a)
    {X} (G : CGS.{u,v} k X) (V : A→X→Prop) (x : X) : Holds G V a x := by
  obtain ⟨w,st,legal⟩ := G.has_path x
  exact st ▸ (isWorld G V ha w 0).mp (p G V w legal 0)

theorem sound {k A} {R : Extras k} (hr : R.Reliable.{u,v}) {a : F k A} (d : Deriv R a) : Valid.{u,v} a := by
  induction d with
  | ctl p ρ ws=>intro X G V w leg i; exact (sat_ctl G V ρ ws _ w i).mpr (CT.sound_all p (frame G (fun j=>Holds G V (ρ j))) w leg i)
  | mp _ _ ih jh=>intro X G V w leg i; exact (sat_imp ..).mp (jh G V w leg i) (ih G V w leg i)
  | genG _ ih=>intro X G V w leg i; exact (sat_g ..).mpr (fun t _=>ih G V w leg t)
  | genA _ ih=>intro X G V w _ i; exact (sat_box ..).mpr (fun v _ legal=>ih G V v legal 0)
  | subst ρ ws _ ih=>intro X G V w leg i; exact (sat_subst G V ρ ws _ w i).mpr (ih G _ w leg i)
  | top c=>intro X G V w _ i; exact (sat_P G V c (p:=.top) trivial w i).mpr (effTrue G c (w i))
  | live c=>intro X G V w _ i; exact fun h=>effLive G c (w i) (effMono G (fun _ _ e=>e trivial) ((sat_P G V c (p:=.bot) trivial w i).mp h))
  | maximal a wa=>
    intro X G V w _ i; apply (sat_imp ..).mpr; intro possible
    apply (sat_P G V _ wa w i).mpr; apply (effGrand G _ _).mpr
    apply Classical.byContradiction; intro none; apply possible
    apply (sat_P G V _ (p:=a.neg) wa w i).mpr; apply (effEmpty G _ _).mpr
    exact fun z edge q=>none ⟨z,edge,q⟩
  | super c d a b apart wa wb=>
    intro X G V w _ i; apply (sat_imp ..).mpr
    rintro ⟨yes,no⟩; apply (sat_P G V _ (p:=a.and b) ⟨wa,wb⟩ w i).mpr
    exact effCombine G apart ((sat_P G V _ wa w i).mp yes) ((sat_P G V _ wb w i).mp no)
  | @mono A c a b wa wb _ ih=>
    intro X G V w _ i; apply (sat_imp ..).mpr; intro h; apply (sat_P G V _ wb w i).mpr
    apply effMono G _ ((sat_P G V _ wa w i).mp h)
    intro z _ haz; obtain ⟨u,st,leg⟩ := G.has_path z
    exact st ▸ (isWorld G V wb u 0).mp ((sat_imp ..).mp (ih G V u leg 0) ((isWorld G V wa u 0).mpr (st ▸ haz)))
  | extra h=>exact hr.1 h
  | infer h _ ih=>exact hr.2 h ih
end ATLRabin.Mixed
