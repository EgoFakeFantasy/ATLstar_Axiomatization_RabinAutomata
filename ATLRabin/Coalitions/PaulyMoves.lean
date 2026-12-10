import ATLRabin.Calculus.MixedSyntax

/-! # Simultaneous one-step strategies in arbitrary concurrent games -/
namespace ATLRabin.Mixed
open Game
variable {k : Nat} {A : Type} {X : Type u}
namespace Team
def union (c d : Coalition k) : Coalition k := fun i=>c i || d i
def Apart (c d : Coalition k) := ∀i,c.members i → ¬d.members i
end Team
variable (G : CGS.{u,v} k X)
theorem profile (c : Coalition k) (q : X→Prop) (x : X) :
    G.Can c.members (fun w=>q (w 1)) x ↔
      ∃a : (i : Fin k)→G.Act x i,∀b,(∀i,c.members i→b i=a i) → q (G.delta x b) := by
  rw [G.next_iff]; constructor
  · rintro ⟨a,h⟩; refine ⟨G.fill c.members _ a,fun b hb=>h _ ⟨b,?_,rfl⟩⟩
    intro ⟨i,hi⟩; simpa [CGS.fill,hi] using hb i hi
  · rintro ⟨a,h⟩; refine ⟨fun i=>a i.val,?_⟩
    rintro z ⟨b,hb,rfl⟩; exact h b (fun i hi=>hb ⟨i,hi⟩)
def Eff (c : Coalition k) (q : X→Prop) (x : X) := G.Can c.members (fun w=>q (w 1)) x
theorem effTrue (c : Coalition k) (x : X) : Eff G c (fun _=>True) x :=
  (profile G c (fun _=>True) x).mpr ⟨fun i=>Classical.choice (G.action x i),fun _ _=>trivial⟩
theorem effLive (c : Coalition k) (x : X) : ¬Eff G c (fun _=>False) x := by
  intro h; obtain ⟨a,force⟩ := (profile G c (fun _=>False) x).mp h; exact force a (fun _ _=>rfl)
theorem effEmpty (q : X→Prop) (x : X) : Eff G (Coalition.empty k) q x ↔ ∀z,G.Step x z→q z := by
  rw [Eff,profile]; constructor
  · rintro ⟨a,h⟩ z ⟨b,rfl⟩; exact h b (fun i hi=>Bool.noConfusion hi)
  · intro h; exact ⟨fun i=>Classical.choice (G.action x i),fun b _=>h _ ⟨b,rfl⟩⟩
theorem effGrand (q : X→Prop) (x : X) : Eff G (Coalition.grand k) q x ↔ ∃z,G.Step x z ∧ q z := by
  rw [Eff,profile]; constructor
  · rintro ⟨a,h⟩; exact ⟨_,⟨a,rfl⟩,h a (fun _ _=>rfl)⟩
  · rintro ⟨_,⟨a,rfl⟩,h⟩; refine ⟨a,fun b eq=>?_⟩; exact (funext (fun i=>eq i rfl)) ▸ h
theorem effMono {c : Coalition k} {p q : X→Prop} {x : X} (h : ∀z,G.Step x z→p z→q z) :
    Eff G c p x → Eff G c q x := by
  rw [Eff,profile,Eff,profile]; rintro ⟨a,yes⟩; exact ⟨a,fun b m=>h _ ⟨b,rfl⟩ (yes b m)⟩
theorem effCombine {c d : Coalition k} {p q : X→Prop} {x : X} (apart : Team.Apart c d)
    (h : Eff G c p x) (g : Eff G d q x) : Eff G (Team.union c d) (fun z=>p z ∧ q z) x := by
  obtain ⟨a,ha⟩ := (profile G c p x).mp h; obtain ⟨b,hb⟩ := (profile G d q x).mp g
  classical
  let j (i) := if c.members i then a i else b i
  apply (profile G (Team.union c d) (fun z=>p z ∧ q z) x).mpr; refine ⟨j,fun v agree=>⟨ha v ?_,hb v ?_⟩⟩
  · intro i ci; have un : (Team.union c d).members i := by simpa [Team.union,Coalition.members] using (Or.inl ci : c i=true ∨ d i=true)
    simpa [j,ci] using agree i un
  · intro i di; have ci : ¬c.members i := fun m=>apart i m di
    have un : (Team.union c d).members i := by simpa [Team.union,Coalition.members] using (Or.inr di : c i=true ∨ d i=true)
    simpa [j,ci] using agree i un

@[simp] theorem sat_imp (V : A→X→Prop) (p q : F k A) (w : Stream X) (i) :
    Sat G V (p.imp q) w i ↔ (Sat G V p w i → Sat G V q w i) := by change (¬(_ ∧ ¬_)) ↔ _; grind
@[simp] theorem sat_not (V : A→X→Prop) (p : F k A) (w : Stream X) (i) :
    Sat G V p.neg w i ↔ ¬Sat G V p w i := Iff.rfl
@[simp] theorem sat_and (V : A→X→Prop) (p q : F k A) (w : Stream X) (i) :
    Sat G V (p.and q) w i ↔ Sat G V p w i ∧ Sat G V q w i := Iff.rfl
@[simp] theorem sat_g (V : A→X→Prop) (p : F k A) (w : Stream X) (i) :
    Sat G V p.g w i ↔ ∀j,i≤j→Sat G V p w j := by
  change (¬∃ j,i≤j ∧ ¬_ ∧ ∀ t,i≤t→t<j→True) ↔ _; grind
@[simp] theorem sat_box (V : A→X→Prop) (p : F k A) (w : Stream X) (i) :
    Sat G V p.box w i ↔ ∀v,v 0=w i→G.PathLegal v→Sat G V p v 0 := by
  change (¬∃v,v 0=w i ∧ G.PathLegal v ∧ ¬_) ↔ _; grind
theorem sat_P (V : A→X→Prop) (c : Coalition k) {p : F k A} (hp : p.World) (w : Stream X) (i) :
    Sat G V (F.P c p) w i ↔ Eff G c (Holds G V p) (w i) := by
  rw [F.P,sat_C]; apply Iff.of_eq; apply congrArg (fun P=>G.Can c.members P (w i))
  exact funext (fun y=>propext (isWorld G V hp y 1))
end ATLRabin.Mixed
