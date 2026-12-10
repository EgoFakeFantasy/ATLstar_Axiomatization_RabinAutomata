import ATLRabin.Calculus.StrategicSubstitution

/-! # Literal finite-certificate instances of GW and GE

Fresh markers live in the right summand. The left parameters may be
arbitrary nested original-language world formulas, not just atoms.
The two finite input certificates and both signed monitors are shared
unchanged with the checked paper-level schema. -/
namespace ATLRabin.Mixed
open Game Separation Paper
namespace Rule
variable {k n : Nat} {A : Type}
abbrev Slots (n : Nat) := Option (Fin n)
def eta0 : State k (Slots n) := .atom none
def ps0 (i : Fin n) : State k (Slots n) := .atom (some i)
def env (η : F k A) (q : Fin n→F k A) : Slots n→F k A | none=>η | some i=>q i
def extend (R : Instance n) (η : F k A) (q : Fin n→F k A) :
    Schema.Vocabulary R (Slots n)→F k (Schema.Vocabulary R A)
  | .inl j=>(env η q j).ren Sum.inl | .inr m=>.atom (.inr m)
def G (R : Instance n) (c : Coalition k) (η : F k A) (q : Fin n→F k A) :=
  (state (Schema.G R c eta0 ps0)).subst (env η q)
def E (R : Instance n) (c : Coalition k) (η : F k A) (q : Fin n→F k A) :=
  (state (Schema.E R c eta0 ps0)).subst (extend R η q)
theorem state_ag (p : State k A) : state (CGS.AG p)=(state p).ag := by simp [CGS.AG,State.all,Path.always,state,path,F.C_empty,F.ag,F.g]
theorem state_box (p : Path k A) : state (State.all p)=(path p).box := by simp [State.all,state]
theorem state_iff (p t : State k A) : state (p.iffF t)=(state p).iffF (state t) := rfl
theorem state_imp (p t : State k A) : state (p.imp t)=(state p).imp (state t) := rfl
theorem G_eq (R : Instance n) (c : Coalition k) (η : F k A) (q : Fin n→F k A) :
    G R c η q=(η.iffF (F.C c (F.dir q R.formula))).ag := by
  unfold G Schema.G; rw [state_ag,state_iff]
  change ((η.iffF ((F.C c (path (Witness.pathOf ps0 R.formula))).subst (env η q)))).ag=_
  rw [F.subst_C,F.dir_native,F.dir_subst]; rfl
theorem env_world {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World) :
    ∀i,(env η q i).World | none=>hη | some i=>hq i
theorem ext_world (R : Instance n) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World) :
    ∀i,(extend R η q i).World | .inl i=>F.rename_world _ _ (env_world hη hq i) | .inr _=>trivial
theorem E_world (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World) :
    (E R c η q).World := F.world_subst _ (ext_world R hη hq) _ (state_world _)
theorem G_world (R : Instance n) (c : Coalition k) (η : F k A) (q : Fin n→F k A) : (G R c η q).World := by rw [G_eq]; trivial
theorem next_conjunction {B : Type} (xs : List (State k B)) (h:∀a,a∈xs→(state a).NextOnly) :
    (state (Witness.conjunction xs)).NextOnly := by
  induction xs with | nil=>trivial | cons a l ih=>exact ⟨h _ (.head _),ih (fun _ m=>h _ (.tail _ m))⟩
theorem core_clean (R : Instance n) (c : Coalition k) : (state (Schema.E R c eta0 ps0)).NextOnly := by
  unfold Schema.E; change (state (CGS.AG _)).NextOnly ∧ (state (CGS.AG _)).NextOnly ∧ (state (CGS.AG _)).NextOnly
  simp only [state_ag]
  refine ⟨⟨trivial,next_conjunction _ ?_⟩,⟨trivial,next_conjunction _ ?_⟩,trivial,?_⟩
  · intro f mf; obtain ⟨m,_,rfl⟩:=List.mem_map.mp mf
    exact F.p_next c (p:=F.atom (.inr (.inl m) : Schema.Vocabulary R (Slots n))) trivial trivial
  · intro f mf; obtain ⟨m,_,rfl⟩:=List.mem_map.mp mf
    exact F.p_next c (p:=(F.atom (.inr (.inr m) : Schema.Vocabulary R (Slots n))).neg) trivial trivial
  · change (_ ∧ (state (State.all _)).NextOnly) ∧ (_ ∧ (state (State.all _)).NextOnly)
    simp only [state_box]; refine ⟨⟨trivial,?_,?_⟩,trivial,?_,?_⟩
    all_goals simp only [path,F.NextOnly,F.dir_native]; apply F.dir_next
    all_goals intro i; first | trivial | cases i <;> trivial
theorem E_clean (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World)
    (ne:η.NextOnly) (nq:∀i,(q i).NextOnly) : (E R c η q).NextOnly := by
  apply F.next_subst _ (ext_world R hη hq) _ _ (core_clean R c)
  intro p; cases p with
  | inr m=>trivial
  | inl i=>apply F.rename_next; cases i with | none=>exact ne | some i=>exact nq i

universe u v
variable {X : Type u} (g : CGS.{u,v} k X)
def val (V : A→X→Prop) (η : F k A) (q : Fin n→F k A) := fun i=>Holds g V (env η q i)
def blend (R : Instance n) (B : Schema.Vocabulary R A→X→Prop) (η : F k A) (q : Fin n→F k A) :
    Schema.Vocabulary R (Slots n)→X→Prop
  | .inl j=>val g (fun a=>B (.inl a)) η q j | .inr m=>B (.inr m)
theorem G_sat (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World)
    (V : A→X→Prop) (w : Stream X) (i) :
    Sat g V (G R c η q) w i ↔ g.StateSat (val g V η q) (Schema.G R c eta0 ps0) (w i) :=
  (sat_subst g V _ (env_world hη hq) _ w i).trans (original_state g _ _ w i)
theorem E_sat (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World)
    (B : Schema.Vocabulary R A→X→Prop) (w : Stream X) (i) :
    Sat g B (E R c η q) w i ↔ g.StateSat (blend g R B η q) (Schema.E R c eta0 ps0) (w i) := by
  rw [E,sat_subst _ _ _ (ext_world R hη hq),original_state]
  apply Iff.of_eq; apply congrArg (fun V=>g.StateSat V _ (w i)); funext j x; cases j with
  | inr=>rfl
  | inl j=>exact propext (sat_ren g Sum.inl B (env η q j) (fun _=>x) 0)
theorem GW (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} (hη:η.World) (hq:∀i,(q i).World) :
    Valid.{u,v} ((E R c η q).imp ((G R c η q).ren Sum.inl)) := by
  intro X g B w _ i; apply (sat_imp ..).mpr; intro e
  apply (sat_ren g Sum.inl B _ w i).mpr; apply (G_sat g R c hη hq _ w i).mpr
  have h := (g.state_imp ..).mp (Schema.GW R g c eta0 ps0 (blend g R B η q) (w i)) ((E_sat g R c hη hq B w i).mp e)
  exact (Witness.state_reduct g Sum.inl _ _ (w i)).mp h
theorem GE (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} {χ : F k A}
    (hη:η.World) (hq:∀i,(q i).World) (wc:χ.World) (premise : Valid.{u,v} ((E R c η q).imp (χ.ren Sum.inl))) :
    Valid.{u,v} ((G R c η q).imp χ) := by
  intro X g V w _ i; apply (sat_imp ..).mpr; intro h
  let x:=w i
  let old:=val g V η q
  obtain ⟨lab,e,_⟩:=Schema.conservative_extension R g c eta0 ps0 old x ((G_sat g R c hη hq V w i).mp h)
  let ext:=g.merged V lab
  have agree : blend g.edgeGame R ext η q=g.merged old lab := by
    funext j y; cases j with
    | inr=>rfl
    | inl j=>
      change Holds g.edgeGame (fun a z=>V a z.project) (env η q j) y = Holds g V (env η q j) y.project
      exact propext ((sat_ren g.edgeGame Sum.inl ext (env η q j) (fun _=>y) 0).symm.trans
        (edge_old g V lab _ (fun _=>y) 0))
  obtain ⟨v,st,leg⟩:=g.edgeGame.has_path (.root x)
  have ee : Sat g.edgeGame ext (E R c η q) v 0 := by apply (E_sat _ _ _ hη hq _ _ _).mpr; rw [agree,st]; exact e
  have raw:=(sat_imp ..).mp (premise g.edgeGame ext v leg 0) ee
  have final:=(edge_old g V lab χ v 0).mp raw
  apply (isWorld g V wc w i).mpr
  have out:=(isWorld g V wc _ 0).mp final
  change Holds g V χ (v 0).project at out; rw [st] at out; exact out

inductive Ax (k : Nat) : (A : Type)→F k A→Prop
  | gw {n : Nat} {A : Type} (R : Instance n) (c : Coalition k) {η : F k A} {q : Fin n→F k A} : η.World→(∀i,(q i).World)→
      Ax k (Schema.Vocabulary R A) ((E R c η q).imp ((G R c η q).ren Sum.inl))
inductive Inference (k : Nat) : (A B : Type)→F k A→F k B→Prop
  | ge {n : Nat} {A : Type} (R : Instance n) (c : Coalition k) {η χ : F k A} {q : Fin n→F k A} : η.World→(∀i,(q i).World)→χ.World→
      Inference k (Schema.Vocabulary R A) A ((E R c η q).imp (χ.ren Sum.inl)) ((G R c η q).imp χ)
def full (k : Nat) : Extras k := ⟨Ax k,Inference k⟩
theorem reliable (k) : (full k).Reliable.{u,v} := by
  constructor
  · intro A a h; cases h with | gw R c η q=>exact GW R c η q
  · intro A B a b h; cases h with | ge R c η q s=>exact GE R c η q s
end Rule
end ATLRabin.Mixed
