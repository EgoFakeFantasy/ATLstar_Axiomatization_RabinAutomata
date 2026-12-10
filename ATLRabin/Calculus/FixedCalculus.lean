import ATLRabin.Calculus.FiniteSubstitution

/-! # The actual one-alphabet Hilbert calculus

All nodes of `Proof`, including all GE premises, are formulas over the
*same* countably infinite alphabet Nat. The fresh side condition is
implemented by injective alpha-renaming (even old / odd auxiliary names).
Neither a semantic validity rule nor an arbitrary-alphabet proof rule is
a constructor of this calculus. -/
namespace ATLRabin.Mixed.Fixed
open Paper
inductive Proof (k : Nat) (extended : Bool) : F k Nat→Prop where
  | ctl (a : CT.F) : CT.Derives a → (ρ : List (F k Nat)) → (∀u,u∈ρ→u.World) → Proof k extended (F.ctl (F.read ρ) a)
  | mp {a b} : Proof k extended a → Proof k extended (a.imp b) → Proof k extended b
  | genG {a} : Proof k extended a → Proof k extended a.g
  | genA {a} : Proof k extended a → Proof k extended a.box
  | subst {a} (ρ : List (F k Nat)) : (∀u,u∈ρ→u.World) → Proof k extended a → Proof k extended (a.subst (F.read ρ))
  | top (c : Coalition k) : Proof k extended (F.P c .top)
  | live (c : Coalition k) : Proof k extended (F.P c .bot).neg
  | maximal (a : F k Nat) : a.World → Proof k extended ((F.P (Coalition.empty k) a.neg).neg.imp (F.P (Coalition.grand k) a))
  | super (c d : Coalition k) (a b : F k Nat) : Team.Apart c d → a.World → b.World →
      Proof k extended (((F.P c a).and (F.P d b)).imp (F.P (Team.union c d) (a.and b)))
  | mono (c : Coalition k) {a b : F k Nat} : a.World → b.World → Proof k extended (a.imp b) →
      Proof k extended ((F.P c a).imp (F.P c b))
  | gw {n : Nat} (R : Instance n) (c : Coalition k) (η : F k Nat) (q : Fin n→F k Nat) :
      extended=true → η.World → (∀i,(q i).World) → Proof k extended
      (((Rule.E R c η q).imp ((Rule.G R c η q).ren Sum.inl)).ren (code R))
  | ge {n : Nat} (R : Instance n) (c : Coalition k) (η χ : F k Nat) (q : Fin n→F k Nat) :
      extended=true → η.World → (∀i,(q i).World) → χ.World →
      Proof k extended (((Rule.E R c η q).imp (χ.ren Sum.inl)).ren (code R)) →
      Proof k extended ((Rule.G R c η q).imp χ)

  | aa (D : CT.AAData) (ρ : List (F k Nat)) (p : F k Nat) : (∀u,u∈ρ→u.World) → (extended=true ∨ p.NextOnly) →
      Proof k extended (((Aux.guard D (F.read ρ)).imp (p.ren Sum.inl)).ren (Aux.stamp D)) → Proof k extended p

def system (k : Nat) : Bool→Extras k | false=>base k | true=>Rule.full k

namespace Proof
/-- An arbitrary total world substitution is notation for a finite list
restricted to the input formula. It is not an additional primitive rule. -/
theorem subFun {a : F k Nat} (f : Nat→F k Nat) (w : ∀i,(f i).World)
    (h : Proof k e a) : Proof k e (a.subst f) := by
  have finite := subst (FinSub.crop (FinSub.bound a) f) (FinSub.world_crop w _) h
  rwa [FinSub.subst_ext a (h:=f) (fun _ below=>FinSub.read_crop f below)] at finite
theorem ctlFun (a : CT.F) (h : CT.Derives a) (f : Nat→F k Nat) (w : ∀i,(f i).World) :
    Proof k e (F.ctl f a) := by
  have finite := ctl (extended:=e) a h (FinSub.crop (FinSub.ctBound a) f) (FinSub.world_crop w _)
  rwa [FinSub.ctl_ext a (h:=f) (fun _ below=>FinSub.read_crop f below)] at finite
theorem aaFun (D : CT.AAData) (f : Nat → F k Nat) (p : F k Nat) (w : ∀j,(f j).World)
    (fragment : e=true ∨ p.NextOnly)
    (h : Proof k e (((Aux.guard D f).imp (p.ren Sum.inl)).ren (Aux.stamp D))) : Proof k e p := by
  apply aa D (FinSub.crop (FinSub.ctBound D.theta) f) p (FinSub.world_crop w _) fragment
  rwa [FinSub.guard_crop]
variable {k n A} (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A}
  (hw:η.World) (hq:∀i,(q i).World)
include hw hq in
theorem gw_map (f : Schema.Vocabulary R A→F k Nat) (w:∀i,(f i).World) :
    Proof k true (((Rule.E R c η q).imp ((Rule.G R c η q).ren Sum.inl)).subst f) := by
  let b := fun i=>f (.inl i)
  let h := (Rule.E R c η q).imp ((Rule.G R c η q).ren Sum.inl)
  have baseLine : Proof k true ((h.subst (F.liftNames b)).ren (code R)) := by
    change Proof k true ((((Rule.E R c η q).subst _).imp (((Rule.G R c η q).ren Sum.inl).subst _)).ren _)
    rw [Rule.E_map,F.lift_old,Rule.G_map]
    exact .gw R c _ _ rfl (F.world_subst b (fun _=>w _) _ hw) (fun i=>F.world_subst b (fun _=>w _) _ (hq i))
  let back : Schema.Vocabulary R Nat→F k Nat := Sum.elim F.atom (fun m=>f (.inr m))
  let inv := decode (code R) back
  have world (j) : (inv j).World := decode_world _ _ (fun | .inl _=>trivial | .inr j=>w _) j
  have reconstruct (j : Schema.Vocabulary R A) : ((F.liftNames b j).ren (code R)).subst inv=f j := by
    cases j with
    | inr m=>exact decode_at (code R) (injective R) back (.inr m)
    | inl a=>
      change (((b a).ren Sum.inl).ren (code R)).subst inv=b a
      simp only [F.ren,F.subst_comp,F.subst]
      have z (i : Nat) : inv (code R (.inl i))=F.atom i := decode_at (code R) (injective R) back (.inl i)
      simpa only [z] using (b a).subst_id
  have hh := Proof.subFun inv world baseLine
  change Proof k true (((h.subst (F.liftNames b)).ren (code R)).subst inv) at hh
  rw [F.ren,F.subst_comp,F.subst_comp] at hh
  change Proof k true (h.subst f)
  rw [←funext reconstruct]; simpa [F.ren,F.subst_comp] using hh

include hw hq in
theorem ge_map {χ : F k A} (wc:χ.World) (f : A→F k Nat) (w:∀i,(f i).World)
    (prev : ∀v : Schema.Vocabulary R A→F k Nat,(∀j,(v j).World) →
      Proof k true (((Rule.E R c η q).imp (χ.ren Sum.inl)).subst v)) :
    Proof k true (((Rule.G R c η q).imp χ).subst f) := by
  let v := fun j=>(F.liftNames f j).ren (code R)
  have ih := prev v (fun j=>F.rename_world _ _ (F.lift_world f w j))
  have eq (p : F k (Schema.Vocabulary R A)) : p.subst v=(p.subst (F.liftNames f)).ren (code R) := (F.subst_comp ..).symm
  rw [eq] at ih
  change Proof k true ((((Rule.E R c η q).subst _).imp ((χ.ren Sum.inl).subst _)).ren _) at ih
  rw [Rule.E_map,F.lift_old] at ih
  change Proof k true (((Rule.G R c η q).subst f).imp (χ.subst f)); rw [Rule.G_map]
  exact .ge R c _ _ _ rfl (F.world_subst f w _ hw) (fun i=>F.world_subst f w _ (hq i)) (F.world_subst f w _ wc) ih

theorem fromMixed {e : Bool} {A} {p : F k A} (h : Deriv (system k e) p) :
    ∀f : A→F k Nat,(∀i,(f i).World)→Proof k e (p.subst f) := by
  induction h with
  | ctl d ρ ws=>intro f w; rw [F.ctl_map]; exact .ctlFun _ d _ (fun j=>F.world_subst f w _ (ws j))
  | mp _ _ ih jh=>intro f w; exact .mp (ih f w) (jh f w)
  | genG _ ih=>intro f w; exact .genG (ih f w)
  | genA _ ih=>intro f w; exact .genA (ih f w)
  | subst ρ ws _ ih=>intro f w; rw [F.subst_comp]; exact ih _ (fun i=>F.world_subst f w _ (ws i))
  | top c=>intro f w; rw [F.sub_P]; exact .top c
  | live c=>intro f w; change Proof k e ((F.P c .bot).subst f).neg; rw [F.sub_P]; exact .live c
  | maximal a ws=>
    intro f w; change Proof k e (((F.P _ a.neg).subst f).neg.imp ((F.P _ a).subst f)); rw [F.sub_P,F.sub_P]
    exact .maximal _ (F.world_subst f w _ ws)
  | super c d a b apart ws vs=>
    intro f w; change Proof k e ((((F.P c a).subst f).and ((F.P d b).subst f)).imp ((F.P _ (a.and b)).subst f))
    rw [F.sub_P,F.sub_P,F.sub_P]; exact .super _ _ _ _ apart (F.world_subst f w _ ws) (F.world_subst f w _ vs)
  | mono c ws vs _ ih=>
    intro f w; change Proof k e (((F.P _ _).subst f).imp ((F.P _ _).subst f)); rw [F.sub_P,F.sub_P]
    exact .mono c (F.world_subst f w _ ws) (F.world_subst f w _ vs) (ih f w)
  | extra h=>cases e with
             | false=>exact False.elim h
             | true=>cases h with | gw R c ws vs=>exact gw_map R c ws vs
  | infer h _ ih=>cases e with
                  | false=>exact False.elim h
                  | true=>cases h with | ge R c ws vs cs=>exact fun f w=>ge_map R c ws vs cs f w ih

theorem toMixed (owner : Fin k) {e : Bool} {p : F k Nat} (h : Proof k e p) : Deriv (system k e) p := by
  induction h with
  | ctl a d ρ ws=>exact .ctl d (F.read ρ) (F.readsafe ws)
  | mp _ _ ih jh=>exact .mp ih jh
  | genG _ ih=>exact .genG ih
  | genA _ ih=>exact .genA ih
  | subst ρ w _ ih=>exact .subst (F.read ρ) (F.readsafe w) ih
  | top c=>exact .top c
  | live c=>exact .live c
  | maximal a w=>exact .maximal a w
  | super c d a b z w v=>exact .super c d a b z w v
  | mono c w v _ ih=>exact .mono c w v ih
  | gw R c η q e ws vs=>
    subst e; exact .subst (fun j=>F.atom (code R j)) (fun _=>trivial) (.extra (Rule.Ax.gw R c ws vs))
  | ge R c η χ q e ws vs cs _ ih=>
    subst e
    let inv := decode (code R) (F.atom (k:=k))
    have h := Deriv.subst inv (decode_world _ _ (fun _=>trivial)) ih
    rw [F.ren_back (code R) inv (decode_at (code R) (injective R) (F.atom (k:=k)))] at h
    exact .infer (Rule.Inference.ge R c ws vs cs) h
  | aa D ρ p ws fragment _ ih=>
    let inv := decode (Aux.stamp D) (F.atom (k:=k))
    have h := Deriv.subst inv (decode_world _ _ (fun _=>trivial)) ih
    rw [F.ren_back (Aux.stamp D) inv (decode_at (Aux.stamp D) (Aux.stamp_injective D) (F.atom (k:=k)))] at h
    have safe : (system k e).Reliable.{0,0} := by cases e with | false=>exact base_reliable k | true=>exact Rule.reliable k
    have valid : Valid.{0,0} p := fun g V w leg i=>Aux.eliminate D g V (F.read ρ) (F.readsafe ws) (sound safe h) w leg i
    cases e with
    | false=>exact (next_completeness owner p (fragment.resolve_left Bool.noConfusion)).mpr valid
    | true=>exact complete_path owner p valid
theorem iff_mixed (owner : Fin k) {e : Bool} {p : F k Nat} : Proof k e p ↔ Deriv (system k e) p :=
  ⟨toMixed owner,fun h=>p.subst_id ▸ fromMixed h F.atom (fun _=>trivial)⟩
end Proof
end ATLRabin.Mixed.Fixed

