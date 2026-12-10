import ATLRabin.LTL.LinearHilbert

namespace ATLRabin.Linear
open F

def cells : List F → List F
  | []=>[.top]
  | a::s=>(cells s).map (a.and ·) ++ (cells s).map (a.neg.and ·)

theorem cell_cover (s) (v : F→Prop) : ∃x,x∈cells s ∧ br v x := by
  induction s with
  | nil=>exact ⟨.top,.head _,trivial⟩
  | cons a s ih=>
    obtain ⟨x,hx,bx⟩ := ih
    by_cases ha : br v a
    · exact ⟨a.and x,List.mem_append_left _ (List.mem_map_of_mem hx),ha,bx⟩
    · exact ⟨a.neg.and x,List.mem_append_right _ (List.mem_map_of_mem hx),ha,bx⟩

theorem cell_decides {s : List F} {x a : F} (hx : x∈cells s) (ha : a∈s) : Ent x a ∨ Ent x a.neg := by
  induction s generalizing x with
  | nil=>cases ha
  | cons b s ih=>
    rcases List.mem_append.mp hx with i|i <;> obtain ⟨z,hz,rfl⟩ := List.mem_map.mp i
    · rcases List.mem_cons.mp ha with rfl|st
      · exact Or.inl (eb (fun _ h=>h.1))
      · exact (ih hz st).imp (trans (eb (fun _ h=>h.2))) (trans (eb (fun _ h=>h.2)))
    · rcases List.mem_cons.mp ha with rfl|st
      · exact Or.inr (eb (fun _ h=>h.1))
      · exact (ih hz st).imp (trans (eb (fun _ h=>h.2))) (trans (eb (fun _ h=>h.2)))

structure Hue (s : List F) where
  tag : F
  inside : tag∈cells s
  ok : Cons tag
namespace Hue
variable {s : List F}
def has (x : Hue s) := Ent x.tag
def edge (x y : Hue s) := Cons (x.tag.and y.tag.next)

theorem mono {x : Hue s} {a b} (h : x.has a) (ab : Ent a b) : x.has b := trans h ab
theorem theorem_mem (x : Hue s) {a : F} (h : HL a) : x.has a := lift1 h (by intro v; simp; grind)
theorem reject {x : Hue s} {a : F} (h : x.has a) (k : x.has a.neg) : False :=
   x.ok (lift2 h k (by intro v; simp; grind))
theorem neg_iff (x : Hue s) {a : F} (aS : a∈s) : x.has a.neg ↔ ¬x.has a :=
  ⟨fun n a=>reject a n,fun no=>(cell_decides x.inside aS).resolve_left no⟩
theorem one (ok : Cons a) (aS : a∈s) : ∃x : Hue s,x.has a := by
  classical
  apply Classical.byContradiction; intro no
  have ex (c) (y : c∈cells s) : Ent c a.neg := by
    by_cases con : Cons c
    · let w : Hue s := ⟨c,y,con⟩
      exact (w.neg_iff aS).2 (fun t=>no ⟨w,t⟩)
    · have bad : HL c.neg := Classical.byContradiction con
      exact lift1 bad (by intro v;simp;grind)
  exact ok (.mp (taut (fun v=>(br_any _ _).2 (cell_cover s v))) (any_ent ex))

theorem edge_next {x y : Hue s} {a : F} (xy : x.edge y) (yes : x.has a.next) (bad : y.has a.neg) : False := by
  have h : Ent y.tag.next a.next.neg := trans (xmono bad) (lift1 (.c4 a) (by intro v; simp; grind))
  exact xy (lift2 yes h (by intro v; simp; grind))

/-- Universal next is complete on the filtration even for target tests
outside the formula closure. Edges represent consistency of one actual
next cell, not arbitrary matching assignments. -/
theorem all_next (x : Hue s) (z : F) (every : ∀ y : Hue s,x.edge y→y.has z) : x.has z.next := by
  classical
  let pieces := (cells s).map (·.imp z)
  have local_p (c : F) (hc : c∈cells s) : Ent x.tag (c.imp z).next := by
    by_cases con : Cons c
    · let y : Hue s := ⟨c,hc,con⟩
      by_cases e : x.edge y
      · exact x.theorem_mem (ng (every y e))
      · have n : HL (x.tag.and c.next).neg := Classical.byContradiction e
        have m : Ent x.tag c.neg.next := lift2 n (.c4 c) (by intro v; simp; grind)
        exact trans m (xmono (eb (by intro v; simp; grind)))
    · have n : HL c.neg := Classical.byContradiction con
      have h : Ent c z := lift1 n (by intro v; simp; grind)
      exact x.theorem_mem (ng h)
  have m : Ent x.tag (F.all pieces).next := xall (by
    intro f hf; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf; exact local_p c hc)
  apply trans m (xmono (eb ?_))
  intro v all
  obtain ⟨c,hc,p⟩ := cell_cover s v
  exact (br_imp _ _ _).1 ((br_all _ _).1 all _ (List.mem_map_of_mem hc)) p

theorem serial (x : Hue s) : ∃y,x.edge y := by
  apply Classical.byContradiction; intro nope
  have h := x.all_next .bot (fun y e=>(nope ⟨y,e⟩).elim)
  have p := x.theorem_mem (ng (taut F.br_top))
  exact x.reject p (trans h (lift1 (.c4 .top) (by intro v; simp [F.bot]; grind)))

inductive Walk (x : Hue s) : Hue s→Prop
  | nil : Walk x x
  | next {y z} : Walk x y → edge y z → Walk x z

noncomputable def region (P : Hue s→Prop) : F := by
  classical exact F.any ((cells s).filter (fun y=>decide (∃x : Hue s,P x ∧ x.tag=y)))

theorem region_in {P : Hue s→Prop} {x} (px : P x) : x.has (region P) := by
  classical exact eb (fun v h=>(br_any _ _).2 ⟨_,List.mem_filter.mpr ⟨x.inside,decide_eq_true ⟨x,px,rfl⟩⟩,h⟩)
theorem region_out {P : Hue s→Prop} {z : F} (all : ∀x,P x→x.has z) : Ent (region P) z := by
  classical
  apply any_ent; intro f hf
  obtain ⟨x,px,rfl⟩ := of_decide_eq_true (List.mem_filter.mp hf).2
  exact all x px

/-- An unfulfilled until cannot be trapped forever in the finite graph.
The argument uses EXACTLY C6 induction, C8 until→eventually and C1
F¬¬ interchange, without an assumed congruence rule for U. -/
theorem pay {x : Hue s} {a b : F} (yes : x.has (a.until b)) (bs : b∈s) :
    ∃y,Walk x y ∧ y.has b := by
  classical
  apply Classical.byContradiction; intro nope
  let r := region (Walk x)
  have stable : Ent r r.next := region_out (fun y reach=>y.all_next r (fun z yz=>region_in (.next reach yz)))
  have negb : Ent r b.neg := region_out (fun y h=>(y.neg_iff bs).2 (fun hb=>nope ⟨y,h,hb⟩))
  have g : Ent r r.always := .mp (.gen stable) (.c6 r)
  have gg : Ent r b.neg.always := trans g (gmono negb)
  have nf : Ent r b.ev.neg := lift2 gg (.c1 b) (by intro v; simp [F.always]; grind)
  exact reject (trans yes (.c8 a b)) (trans (region_in (Walk.nil (x:=x))) nf)

end Hue
end ATLRabin.Linear
