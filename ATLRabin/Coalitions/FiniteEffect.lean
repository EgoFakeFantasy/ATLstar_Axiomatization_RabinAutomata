import ATLRabin.Automata.FiniteMonitors

/-! # Finite effectivity and simultaneous pledges

The actual action of player i is a jointly budgeted proposal (D,Y,a) with
i ∈ D, E(D,Y), and a < |K|. Only counters, not membership pledges, are
ignored when testing unanimity. -/

namespace ATLRabin.OneStep

abbrev Mask (n : Nat) := Fin n → Prop
namespace Mask
def top : Mask n := fun _ => True
def bot : Mask n := fun _ => False
def single (a : Fin n) : Mask n := fun i => i=a
def union (c d : Mask n) : Mask n := fun i => c i ∨ d i
def meet (c d : Mask n) : Mask n := fun i => c i ∧ d i
def Sub (c d : Mask n) := ∀ i,c i → d i
def Apart (c d : Mask n) := ∀ i,c i → ¬d i
def all (n : Nat) : List (Mask n) :=
  (Separation.Monitor.vectors n).map (fun m i=>m i=true)
theorem mem_all (c : Mask n) : c ∈ all n := by
  classical
  apply List.mem_map.mpr; refine ⟨fun i=>decide (c i),Separation.Monitor.vectors_full _,?_⟩
  funext i; simp
end Mask

structure Effect (k n : Nat) where
  eff : Mask k → Mask n → Prop
  full (c) : eff c Mask.top
  live (c) : ¬eff c Mask.bot
  mono {c y z} : Mask.Sub y z → eff c y → eff c z
  empty (y) : eff Mask.bot y ↔ y=Mask.top
  grand (y) : eff Mask.top y ↔ ∃ a,y a
  combine {c d y z} : Mask.Apart c d → eff c y → eff d z →
    eff (Mask.union c d) (Mask.meet y z)

namespace Effect
variable {k n : Nat} (E : Effect k n)

theorem coalMono {c d : Mask k} {y : Mask n} (h : Mask.Sub c d) (v : E.eff c y) : E.eff d y := by
  classical
  let r : Mask k := fun i=>d i ∧ ¬c i
  have eq : Mask.union c r=d := by funext i; apply propext; exact ⟨fun s=>s.elim (h i) And.left,fun s=> by by_cases hh:c i; exact Or.inl hh; exact Or.inr ⟨s,hh⟩⟩
  have t := E.combine (c:=c) (d:=r) (fun _ hc hr=>hr.2 hc) v (E.full r)
  rw [eq] at t; exact E.mono (fun _ hh=>hh.1) t

theorem inhabited {c y} (h : E.eff c y) : ∃ a,y a := by
  classical
  apply Classical.byContradiction; intro hh
  exact E.live c (E.mono (fun a ha=>hh ⟨a,ha⟩) h)

abbrev Pledge (k n : Nat) := Mask k × Mask n
abbrev Offer (i : Fin k) := {p : Pledge k n // p.1 i ∧ E.eff p.1 p.2}
abbrev Choices := (i : Fin k) → E.Offer i

def singletonOffer (i : Fin k) : E.Offer i :=
  ⟨(Mask.single i,Mask.top),rfl,E.full _⟩

def Unanimous (f : E.Choices) (p : Pledge k n) :=
  (∃ i,p.1 i) ∧ ∀ i,p.1 i → (f i).val=p

theorem unanimous_eff {f : E.Choices} {p : Pledge k n} (h : E.Unanimous f p) : E.eff p.1 p.2 := by
  obtain ⟨i,hi⟩ := h.1
  exact h.2 i hi ▸ (f i).property.2

theorem unanimous_apart {f : E.Choices} {p q : Pledge k n} (hp : E.Unanimous f p)
    (hq : E.Unanimous f q) (ne : p≠q) : Mask.Apart p.1 q.1 := by
  intro i h j; exact ne ((hp.2 i h).symm.trans (hq.2 i j))

noncomputable def uniq {A : Type} (xs : List A) : List A := by
  classical exact xs.foldr (fun a l => if a ∈ l then l else a::l) []

theorem uniq_mem {A : Type} (a : A) (L : List A) : a∈uniq L ↔ a∈L := by
  classical
  induction L with
  | nil => simp [uniq]
  | cons b l ih =>
    change a ∈ (if b∈uniq l then uniq l else b::uniq l) ↔ _
    split <;> rename_i hb
    · rw [List.mem_cons]; exact ⟨fun ha=>Or.inr (ih.mp ha),fun s=>s.elim (fun e=>e ▸ hb) ih.mpr⟩
    · simp [ih]

theorem uniq_nodup {A : Type} (L : List A) : (uniq L).Nodup := by
  classical
  induction L with
  | nil => simp [uniq]
  | cons b l ih =>
    change (if b∈uniq l then uniq l else b::uniq l).Nodup
    split <;> simp_all

noncomputable def won (f : E.Choices) : List (Pledge k n) := by
  classical exact uniq (((List.finRange k).map (fun i=>(f i).val)).filter (fun p=>decide (E.Unanimous f p)))

theorem won_iff {f : E.Choices} {p} : p∈E.won f ↔ E.Unanimous f p := by
  classical
  unfold won; rw [uniq_mem,List.mem_filter]; simp only [decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h; obtain ⟨i,hi⟩ := h.1
    exact ⟨List.mem_map.mpr ⟨i,List.mem_finRange i,h.2 i hi⟩,h⟩

def unionDom (L : List (Pledge k n)) : Mask k := fun i=>∃ p,p∈L ∧ p.1 i
def interOut (L : List (Pledge k n)) : Mask n := fun i=>∀ p,p∈L → p.2 i

theorem joint_eff {f : E.Choices} {L : List (Pledge k n)} (dn : L.Nodup)
    (un : ∀p,p∈L → E.Unanimous f p) : E.eff (unionDom L) (interOut L) := by
  classical
  induction L with
  | nil =>
    have u : unionDom ([] : List (Pledge k n))=Mask.bot := by ext; simp [unionDom,Mask.bot]
    have v : interOut ([] : List (Pledge k n))=Mask.top := by ext; simp [interOut,Mask.top]
    rw [u,v]; exact E.full _
  | cons p l ih =>
    have dom : unionDom (p::l)= Mask.union p.1 (unionDom l) := by
      funext i; apply propext; simp [unionDom,Mask.union]
    have out : interOut (p::l)= Mask.meet p.2 (interOut l) := by
      funext i; apply propext; simp [interOut,Mask.meet]
    rw [dom,out]
    have hp := un p (.head _)
    apply E.combine _ (E.unanimous_eff hp) (ih (List.nodup_cons.mp dn).2 (fun q h=>un q (.tail _ h)))
    rintro i hip ⟨q,hq,hiq⟩
    exact E.unanimous_apart hp (un q (.tail _ hq)) (fun eq=>(List.nodup_cons.mp dn).1 (eq ▸ hq)) i hip hiq

noncomputable def available (f : E.Choices) : List (Fin n) := by
  classical exact (List.finRange n).filter (fun j=>decide (interOut (E.won f) j))
theorem mem_available {f : E.Choices} {j} : j∈E.available f ↔ interOut (E.won f) j := by
  classical simp [available,List.mem_finRange]

theorem available_pos (f : E.Choices) : 0<(E.available f).length := by
  obtain ⟨j,hj⟩ := E.inhabited (E.joint_eff (f:=f) (L:=E.won f) (uniq_nodup _) (fun _ h=>E.won_iff.mp h))
  exact List.length_pos_of_mem (E.mem_available.mpr hj)

theorem available_le (f : E.Choices) : (E.available f).length≤n := by
  classical simpa [available] using List.length_filter_le (fun j=>decide (interOut (E.won f) j)) (List.finRange n)
end Effect
end ATLRabin.OneStep
