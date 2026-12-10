import ATLRabin.Automata.PaperDiagram

/-! # Existence and use of the paper's exact certificates

No particular choice of NF/PE proof data is built into the admissibility
theorems. The canonical construction supplies *one* checked instance at
each sign of every template; an independently checked alternate instance
is equally supported. -/

namespace ATLRabin.Paper
open Separation Separation.Dir Game
variable {n : Nat}

def valuation (C : Clauses n) (old : Val (Fin n)) (marks : Mode C → Nat → Prop) : Val (Marked C)
  | .inl i => old i | .inr m => marks m

theorem pe_iff (C : Clauses n) (p : Dir (Marked C)) (e : Val (Marked C)) :
    Fut (Past e) (PE C p) 0 ↔
      (Fut e p 0 ↔ ∀ r,r∈rows C → ∀ j,Past e r.1 j → e r.2 (j+1)) := by
  rw [PE,Guard.equivF_iff,Guard.readFuture_iff,allTime_future]; apply iff_congr Iff.rfl
  constructor
  · intro h r mem j ok
    have rule := (Guard.andList_iff ..).mp (h j (Nat.zero_le _)) _ (List.mem_map.mpr ⟨r,mem,rfl⟩)
    exact (step_fut ..).mp ((imp_correct ..).mp rule ok)
  · intro h j _; apply (Guard.andList_iff ..).mpr; intro f mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem; apply (imp_correct ..).mpr; intro ok
    exact (step_fut ..).mpr (h r hr j ok)

theorem compatible {f : Dir (Fin n)} (d : Diagram f) (w : Game.Stream (Fin n→Bool)) (q : Mode d.clauses→Nat→Prop) :
    Fut (valuation d.clauses (Monitor.atomVal w) q) d.kappa 0 ↔ ∀ j,q (Monitor.run (domain d.clauses) w j) (j+1) := by
  let C := d.clauses; let e := valuation C (Monitor.atomVal w) q
  have cert := (pe_iff C d.kappa e).mp (((Guard.finite_certificate_iff _).mpr ⟨d.edgeTree,d.edgeChecks⟩) e)
  apply cert.trans
  constructor
  · intro all j
    let m := Monitor.run (domain C) w j
    let row : Dir (Marked C) × Marked C := (ren Sum.inl (Monitor.descriptor (domain C) m),Sum.inr m)
    have inside : row∈rows C := List.mem_map.mpr ⟨m,Monitor.vectors_full _,rfl⟩
    apply all row inside j; change denote previous e (ren Sum.inl _) j
    rw [denote_ren]; exact (descriptor C w j m).mpr rfl
  · intro h r mem j past; obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    change denote previous e (ren Sum.inl _) j at past
    rw [denote_ren] at past
    change q m (j+1); rw [←(descriptor C w j m).mp past]; exact h j

def canonicalClauses (f : Dir (Fin n)) : Clauses n :=
  f.pairs.map (fun p => {alpha:=p.hit, beta:=.neg p.avoid})

theorem canonical_truth (f : Dir (Fin n)) (e : Val (Fin n)) :
    truth (canonicalClauses f) e ↔ Pair.accepts e f.pairs := by
  constructor
  · rintro ⟨c,mem,pos,no⟩; obtain ⟨p,pin,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,pin,pos,fun h=>no ((inf_congr (fun _=> Classical.not_not)).mpr h)⟩
  · rintro ⟨p,pin,pos,no⟩
    refine ⟨_,List.mem_map.mpr ⟨p,pin,rfl⟩,pos,fun h=>no ((inf_congr (fun _=>Classical.not_not)).mp h)⟩

theorem exists_diagram (f : Dir (Fin n)) : Nonempty (Diagram f) := by
  let C := canonicalClauses f
  let p := Guard.compatibilityAll (rows C)
  obtain ⟨pt,pc⟩ := (Guard.finite_certificate_iff (NF f C)).mp (fun e=>
    (nf_iff f C e).mpr ((rabin_normal_form f e).symm.trans (canonical_truth f e).symm))
  obtain ⟨et,ec⟩ := (Guard.finite_certificate_iff (PE C p)).mp (fun e=>
    (pe_iff C p e).mpr (Guard.compatibilityAll_iff (rows C) e))
  exact ⟨⟨C,p,pt,et,pc,ec⟩⟩

structure Instance (n : Nat) where
  formula : Dir (Fin n)
  yes : Diagram formula
  no : Diagram formula.neg

theorem admits_signed (f : Dir (Fin n)) : ∃ R : Instance n,R.formula=f := by
  obtain ⟨p⟩ := exists_diagram f; obtain ⟨m⟩ := exists_diagram f.neg; exact ⟨⟨f,p,m⟩,rfl⟩

end ATLRabin.Paper
