import ATLRabin.Automata.CheckedMonitor

/-! # Exact native presentation of witness data

The template alphabet is Fin n. D contains every template letter together
with every subformula of **α and β**, without repetitions. Rabin avoidance
tests falsity of β, not truth of a user-selected unconnected test. NF and
PE guards are checked Hilbert trees supplied by the particular instance,
so a caller may use noncanonical equivalent diagrams. -/

namespace ATLRabin.Paper
open Separation Separation.Dir Game
variable {n : Nat}

structure Clause (n : Nat) where
  alpha : Dir (Fin n)
  beta : Dir (Fin n)
deriving Repr, DecidableEq
abbrev Clauses (n : Nat) := List (Clause n)

def tests (C : Clauses n) := (List.finRange n).map Dir.atom ++ C.flatMap (fun c=>[c.alpha,c.beta])
def domain (C : Clauses n) := (Monitor.covers (tests C)).eraseDups
abbrev Mode (C : Clauses n) := Monitor.Mode (domain C)
abbrev Marked (C : Clauses n) := Sum (Fin n) (Mode C)

theorem domain_iff (C : Clauses n) (f : Dir (Fin n)) : f ∈ domain C ↔ ∃ d,d ∈ tests C ∧ f∈Monitor.nodes d := by
  rw [domain,List.mem_eraseDups]; exact List.mem_flatMap

theorem all_letters (C : Clauses n) (i : Fin n) : Dir.atom i ∈ domain C :=
  (domain_iff C _).mpr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩),Monitor.mem_nodes _⟩

theorem has_clause (C : Clauses n) (c : Clause n) (mem : c∈C) : c.alpha∈domain C ∧ c.beta∈domain C := by
  constructor
  · exact (domain_iff C _).mpr ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,by simp⟩),Monitor.mem_nodes _⟩
  · exact (domain_iff C _).mpr ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,by simp⟩),Monitor.mem_nodes _⟩

theorem closed (C : Clauses n) {d f} (dmem : d ∈ domain C) (fm : f∈Monitor.nodes d) : f ∈ domain C := by
  obtain ⟨a,am,dt⟩ := (domain_iff C _).mp dmem
  exact (domain_iff C _).mpr ⟨_,am,Monitor.nodes_down a dt f fm⟩

theorem read_correct (C : Clauses n) (w : Game.Stream (Fin n → Bool)) (j : Nat) :
    ∀ f,f∈domain C → (Monitor.read _ (Monitor.run (domain C) w j) f=true ↔ Past (Monitor.atomVal w) f j) := by
  induction j with
  | zero =>
    intro f mem; rw [Monitor.read_coordinate mem]
    change Monitor.initValue (w 0) ((domain C)[(domain C).idxOf f]'(List.idxOf_lt_length_of_mem mem))=true ↔ _
    rw [List.getElem_idxOf]; exact Monitor.init_correct w f
  | succ m ih =>
    intro f mem; rw [Monitor.read_coordinate mem]
    change Monitor.nextValue (w (m+1)) (Monitor.read _ (Monitor.run (domain C) w m))
      ((domain C)[(domain C).idxOf f]'(List.idxOf_lt_length_of_mem mem))=true ↔ _
    rw [List.getElem_idxOf]; exact Monitor.update_correct w _ m f (fun d h=>ih d (closed C mem h))

theorem coord (C : Clauses n) (w : Game.Stream (Fin n→Bool)) (j) (i : Fin (domain C).length) :
    Monitor.run (domain C) w j i=true ↔ Past (Monitor.atomVal w) (domain C)[i] j := by
  cases j with
  | zero => exact Monitor.init_correct w _
  | succ m => exact Monitor.update_correct w _ m _ (fun d sub=>read_correct C w m _ (closed C (List.getElem_mem _) sub))

theorem descriptor (C : Clauses n) (w : Game.Stream (Fin n→Bool)) (j) (m : Mode C) :
    Past (Monitor.atomVal w) (Monitor.descriptor (domain C) m) j ↔ Monitor.run (domain C) w j=m := by
  rw [Monitor.descriptor,Monitor.past_andList]
  constructor
  · intro h; funext i
    have one := h _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    have good := coord C w j i
    cases b : m i <;> simp only [b,Bool.false_eq_true,↓reduceIte,denote] at one
    · cases e : Monitor.run (domain C) w j i with
      | false => rfl
      | true => exact (one (good.mp e)).elim
    · exact good.mpr one
  · intro same f mem; obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have h := coord C w j i; rw [same] at h; cases b : m i <;> simp [b] at h ⊢ <;> exact h

def rabin (C : Clauses n) : Rabin (Mode C) where
  count := C.length
  hit i m := Monitor.read _ m C[i].alpha=true
  avoid i m := Monitor.read _ m C[i].beta=false

def sometimes (a : Dir T) : Dir T := Dir.until .top a
def clauseTest (c : Clause n) : Dir (Dir (Fin n)) :=
  .and (Guard.often (.atom c.alpha)) (sometimes (allTime (.atom c.beta)))

theorem FG (e : Val T) (d : Dir T) : Fut e (sometimes (allTime d)) 0 ↔ ¬Inf (fun n=>¬Fut e d n) := by
  classical
  change Until future _ _ 0 ↔ _
  rw [future_interval,not_inf]
  constructor
  · rintro ⟨j,_,all,_⟩; exact ⟨j,fun k jk=>not_not_intro ((allTime_future ..).mp all _ jk)⟩
  · rintro ⟨j,tail⟩; exact ⟨j,Nat.zero_le _,(allTime_future ..).mpr (fun k l=>Classical.byContradiction (tail k l)),fun _ _ _=>trivial⟩

def NF (f : Dir (Fin n)) (C : Clauses n) :=
  Guard.equivF (Guard.readFuture f) (Guard.AnyList (C.map clauseTest))

def rows (C : Clauses n) : List (Dir (Marked C) × Marked C) :=
  (Monitor.vectors (domain C).length).map (fun m=>(ren Sum.inl (Monitor.descriptor (domain C) m),Sum.inr m))
def PE (C : Clauses n) (kappa : Dir (Marked C)) :=
  Guard.equivF (Guard.readFuture kappa) (allTime (Guard.AndList ((rows C).map Guard.mixedMark)))

structure Diagram (f : Dir (Fin n)) where
  clauses : Clauses n
  kappa : Dir (Marked clauses)
  normTree : Linear.Tree
  edgeTree : Linear.Tree
  normChecks : normTree.conclusion=some (Guard.obligation (NF f clauses)).numbered
  edgeChecks : edgeTree.conclusion=some (Guard.obligation (PE clauses kappa)).numbered

def truth (C : Clauses n) (e : Val (Fin n)) :=
  ∃ c,c∈C ∧ Inf (Past e c.alpha) ∧ ¬Inf (fun j=>¬Past e c.beta j)

theorem nf_iff (f : Dir (Fin n)) (C : Clauses n) (e : Val (Fin n)) :
    Fut (Past e) (NF f C) 0 ↔ (Fut e f 0 ↔ truth C e) := by
  rw [NF,Guard.equivF_iff,Guard.readFuture_iff,Guard.anyList_iff]
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨d,mem,h⟩; obtain ⟨c,inC,rfl⟩ := List.mem_map.mp mem
    exact ⟨c,inC,(Guard.often_iff ..).mp h.1,(FG ..).mp h.2⟩
  · rintro ⟨c,inC,a,b⟩
    exact ⟨_,List.mem_map.mpr ⟨c,inC,rfl⟩,(Guard.often_iff ..).mpr a,(FG ..).mpr b⟩

theorem accepts_iff (C : Clauses n) (w : Game.Stream (Fin n → Bool)) :
    (rabin C).Accepts id (Monitor.run (domain C) w) ↔ truth C (Monitor.atomVal w) := by
  have hits (c : Clause n) (hc : c∈C) := inf_congr (fun j => read_correct C w j _ (has_clause C c hc).1)
  have misses (c : Clause n) (hc : c∈C) := inf_congr (p:=fun j => Monitor.read _ (Monitor.run (domain C) w j) c.beta=false)
    (q:=fun j=>¬Past (Monitor.atomVal w) c.beta j) (fun j=>by rw [←read_correct C w j _ (has_clause C c hc).2]; simp)
  constructor
  · rintro ⟨i,pos,no⟩; let p := C[i.val]'i.isLt; have mem : p∈C := List.getElem_mem i.isLt
    exact ⟨p,mem,(hits p mem).mp pos,fun h=>no ((misses p mem).mpr h)⟩
  · rintro ⟨p,mem,pos,no⟩; obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
    let j : Fin (rabin C).count := ⟨i,lt⟩
    refine ⟨j,?_,?_⟩
    · change Inf (fun z=>Monitor.read _ (Monitor.run (domain C) w z) C[i].alpha=true); rw [eq]; exact (hits p mem).mpr pos
    · change ¬Inf (fun z=>Monitor.read _ (Monitor.run (domain C) w z) C[i].beta=false); rw [eq]; exact fun h=>no ((misses p mem).mp h)

theorem recognizes {f : Dir (Fin n)} (d : Diagram f) (w : Game.Stream (Fin n → Bool)) :
    (rabin d.clauses).Accepts id (Monitor.run (domain d.clauses) w) ↔ Fut (Monitor.atomVal w) f 0 :=
  (accepts_iff d.clauses w).trans (((nf_iff ..).mp
    (((Guard.finite_certificate_iff _).mpr ⟨d.normTree,d.normChecks⟩) (Monitor.atomVal w))).symm)

end ATLRabin.Paper
