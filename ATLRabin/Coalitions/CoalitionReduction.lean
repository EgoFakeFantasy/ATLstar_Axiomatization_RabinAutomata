import ATLRabin.Coalitions.PaulyAxiomInstances

/-! # Finite Boolean reduction on the syntax of the actual input

Fresh table atoms occur strictly beyond all old skeleton atoms. Back
substitution recovers the original input *literally*. Thus no semantic
notion of mixed proof is used in the consistency transfer. -/
namespace ATLRabin.Mixed
open Separation
namespace F
variable {k A}
abbrev Proper (k : Nat) := {c : Coalition k // c≠Coalition.empty k}
def refs : F k A→List (F k A)
  | p@(.atom _)=>[p] | .top=>[]
  | p@(.ability _ a)=>p::a.refs
  | .neg a | .ex a | .next a=>a.refs | .and a b | .until a b=>a.refs++b.refs
theorem ref_state (p q : F k A) (h:q∈p.refs) : q.World := by
  induction p with
  | atom=>cases List.mem_singleton.mp h; trivial
  | top=>cases h
  | ability c a ih=>rcases List.mem_cons.mp h with rfl|m; trivial; exact ih m
  | neg _ ih | next _ ih | ex _ ih=>exact ih h
  | and _ _ ih jh | «until» _ _ ih jh=>exact (List.mem_append.mp h).elim ih jh
theorem leaf_ref (p q : F k A) (h:q∈p.leaves) : q∈p.refs := by
  induction p with
  | atom=>exact h
  | top=>cases h
  | ability=>cases List.mem_singleton.mp h; exact .head _
  | neg _ ih | next _ ih | ex _ ih=>exact ih h
  | and _ _ ih jh | «until» _ _ ih jh=>exact (List.mem_append.mp h).elim (fun a=>List.mem_append_left _ (ih a)) (fun a=>List.mem_append_right _ (jh a))
def peel : F k A→F k A | .next a=>a | _=>.top
abbrev Request (k : Nat) (A : Type) := Proper k × F k A
def requests : F k A→List (Request k A)
  | .atom _ | .top=>[] | .ability c a=>(c,a.peel)::a.requests
  | .neg a | .ex a | .next a=>a.requests | .and a b | .until a b=>a.requests++b.requests
theorem next_payload {c : Proper k} {p : F k A} (h : (ability c p).NextOnly) :
    ∃s : F k A,p=s.next ∧ s.World ∧ s.NextOnly := by cases p <;> first | exact False.elim h | exact ⟨_,rfl,h⟩
theorem request_good (p : F k A) (ok : p.NextOnly) (r : Request k A) (m:r∈p.requests) :
    r.2.World ∧ (ability r.1 r.2.next)∈p.refs ∧ ∀z,z∈r.2.leaves→z∈p.refs := by
  induction p with
  | atom | top=>cases m
  | neg _ ih | ex _ ih | next _ ih=>exact ih ok m
  | and _ _ ih jh | «until» _ _ ih jh=>
    rcases List.mem_append.mp m with h|h
    · obtain ⟨w,z,t⟩:=ih ok.1 h; exact ⟨w,List.mem_append_left _ z,fun a h=>List.mem_append_left _ (t a h)⟩
    · obtain ⟨w,z,t⟩:=jh ok.2 h; exact ⟨w,List.mem_append_right _ z,fun a h=>List.mem_append_right _ (t a h)⟩
  | ability c a ih=>
    obtain ⟨b,rfl,wb,nb⟩ := next_payload ok
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨wb,.head _,fun z hz=>.tail _ (leaf_ref b z hz)⟩
    · obtain ⟨w,z,t⟩:=ih nb m; exact ⟨w,.tail _ z,fun j h=>.tail _ (t j h)⟩
theorem sk_world (L : List (F k A)) {a : F k A} (wa:a.World) : (sk L a).StateLike := by
  induction a with
  | atom | top | ability | ex=>trivial
  | neg a h=>exact h wa
  | and a b h j=>exact ⟨h wa.1,j wa.2⟩
  | next | «until»=>exact False.elim wa
end F
namespace Lower
open Classical
variable {k A} (p : F k A)
abbrev n := p.requests.length
def req (i : Fin (n p)) := p.requests[i]
def q (i : Fin (n p)) : F k A := (req p i).2
def c (i : Fin (n p)) : F.Proper k := (req p i).1
noncomputable def nums := CT.Numbering.ofCovered (OneStep.Covered.prod (A:=Coalition k) (B:=Test (n p))
  ⟨_,Monitor.vectors_full⟩ (Table.covered _))
noncomputable def name (g : Coalition k) (b : Test (n p)) := p.refs.length+((nums p).code (g,b)).val
noncomputable def embed : Nat→F k A := fun j=>
  if j<p.refs.length then F.read p.refs j else if h:j-p.refs.length<(nums p).size then
    let t := (nums p).elem ⟨j-p.refs.length,h⟩; F.P t.1 (Table.mixed (q p) t.2) else .top
theorem embed_world (j) : (embed p j).World := by
  rw [embed]; split
  · exact F.readsafe (F.ref_state p) _
  · split; exact F.world_C _ _; trivial
theorem named (g b) : embed p (name p g b)=F.P g (Table.mixed (q p) b) := by
  simp [embed,name,CT.Numbering.decode] <;> omega
theorem old (f : F k A) (m:f∈p.refs) : embed p (p.refs.idxOf f)=f := by
  simp only [embed,if_pos (List.idxOf_lt_length_iff.mpr m)]; exact F.reads _ _ m
theorem back {a : F k A} (good : ∀t,t∈a.leaves→t∈p.refs) : F.ctl (embed p) (F.sk p.refs a)=a := by
  induction a with
  | atom | ability=>apply old; exact good _ (.head _)
  | top=>rfl
  | neg a h | ex a h | next a h=>simp only [F.sk,F.ctl,h good]
  | and a b h j | «until» a b h j=>simp only [F.sk,F.ctl,h (fun t m=>good t (List.mem_append_left _ m)),j (fun t m=>good t (List.mem_append_right _ m))]
noncomputable def shape : Shape k (n p) where
  q i := F.sk p.refs (q p i)
  label d b := .atom (name p d b)
  original i := F.sk p.refs (.ability (c p i) (q p i).next)
  team i := (c p i).val
theorem good (h:p.NextOnly) (i:Fin (n p)) : (q p i).World ∧ (F.ability (c p i) (q p i).next)∈p.refs ∧ ∀z,z∈(q p i).leaves→z∈p.refs := F.request_good p h (req p i) (List.getElem_mem i.isLt)
theorem shape_rules {R : Extras k} (h : p.NextOnly) : Deriv R (F.ctl (embed p) (shape p).rules) := by
  apply Shape.derived_rules (shape p) (embed p) (q p) (fun i=>(good p h i).1)
  · intro i; exact back p (good p h i).2.2
  · intro g b; exact named p g b
  · intro i
    change embed p (p.refs.idxOf (.ability (c p i) (q p i).next))=F.P (c p i).val (q p i)
    rw [old p _ (good p h i).2.1]; simp [F.P,F.C,(c p i).property]
noncomputable def goal := (F.sk p.refs p).and (shape p).rules.ag
theorem finite_ctl_of_consistent {R : Extras k} (hn:p.NextOnly) (consistent : ¬Deriv R p.neg) :
    CT.FinSat (goal p) := by
  apply CT.finite_model_of_consistent; intro certificate; apply consistent
  have h := Deriv.ctl (R:=R) certificate (embed p) (embed_world p)
  change Deriv R ((F.ctl (embed p) (F.sk p.refs p)).and (F.ctl (embed p) (shape p).rules).ag).neg at h
  rw [back p (F.leaf_ref p)] at h
  have t := Deriv.genA (Deriv.genG (shape_rules p hn (R:=R)))
  exact Deriv.lift2 h t (by simp [F.ag]; grind)
end Lower
end ATLRabin.Mixed
