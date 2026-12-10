import ATLRabin.CTL.BooleanWiring

/-! # Encoding a finite refuter by Reynolds's own AA syntax

An auxiliary state stores the incoming direction and the *previous*
Rabin mode (absent initially). It is updated from the Boolean values of
old state formulas at the current node. Auxiliary names are above all
atoms of the complete closure, not merely above the visible root atom.
-/
namespace ATLRabin.CT
open Game Branching Separation Separation.Dir Spec OneStep
namespace Wiring
variable (L : List F) (g : Spoiler (D L) (Lab L))
abbrev Q := D L × Option (Fin g.mem→Bool)
def start : Q L g := (none,none)
def curr (q : Q L g) (l : Lab L) : Fin g.mem→Bool :=
  match q.2 with | none=>g.init (q.1,l) | some old=>g.next old (q.1,l)
def emit (q : Q L g) (l : Lab L) := g.offer (q.1,l) (curr L g q l)
def advance (q : Q L g) (l : Lab L) : Q L g := (emit L g q l,some (curr L g q l))
def orbit (letters : Stream (Lab L)) : Stream (Q L g)
  | 0=>start L g | n+1=>advance L g (orbit letters n) (letters n)
def stream (letters : Stream (Lab L)) : Stream (D L × Lab L) := fun n=>((orbit L g letters n).1,letters n)
theorem follows (letters : Stream (Lab L)) : g.follows (stream L g letters) := by
  have eq (n) : curr L g (orbit L g letters n) (letters n)=
      Reaction.memory g.next g.init (stream L g letters) n := by
    induction n with | zero=>rfl | succ n ih=>exact congrArg (fun m=>g.next m (stream L g letters (n+1))) ih
  intro n; exact congrArg (g.offer (stream L g letters n)) (eq n)

noncomputable def numbers : Numbering (Q L g) := Numbering.ofCovered
  (Covered.prod (Numbering.option (Covered.fin L.length)) (Numbering.option ⟨_,Monitor.vectors_full⟩))
noncomputable def letters : Numbering (Lab L) := Numbering.ofCovered ⟨_,Monitor.vectors_full⟩
def test (j : Index L) := L[j].view
def bound := (L.flatMap F.atoms).sum+1
private theorem small {a : Nat} {l : List Nat} (mem : a∈l) : a≤l.sum := by
  induction l with
  | nil=>cases mem
  | cons b l ih=>rw [List.sum_cons]; rcases List.mem_cons.mp mem with rfl|t; omega; have := ih t; omega
theorem fresh (p : F) (inside:p∈L) (j : Nat) : bound L+j ∉p.atoms := by
  intro h; have le := small (List.mem_flatMap.mpr ⟨p,inside,h⟩); unfold bound at le; omega

noncomputable def data : AAData where
  states := (numbers L g).size
  tests := (letters L).size
  mark i := bound L+i
  distinct i j eq := Fin.ext (Nat.add_left_cancel eq)
  init := (numbers L g).code (start L g)
  guard i := Cube.rect (test L) ((letters L).elem i)
  stateGuard _ := Cube.state (fun i=>F.view_state L[i]) _
  fresh i j := Cube.avoid (fun t ht=>fresh L L[t] (List.getElem_mem t.isLt) i (F.view_atoms ht)) _
  delta q i := (numbers L g).code (advance L g ((numbers L g).elem q) ((letters L).elem i))
  total := by
    apply (F.taut_iff _).mpr; intro v; apply (F.br_any ..).mpr
    let a := Cube.bits (test L) v
    let j := (letters L).code a
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,(Cube.br_iff ..).mpr ((letters L).decode a)⟩
  exclusive i j ne := by
    apply (F.taut_iff _).mpr; intro v
    rintro ⟨b,c⟩
    have eq := ((Cube.br_iff ..).mp b).trans ((Cube.br_iff ..).mp c).symm
    exact ne (by simpa only [(letters L).encode] using congrArg (letters L).code eq)

noncomputable def onlyBit (q : Fin (data L g).states) :=
  ((data L g).bit q).and (F.conj (((List.finRange (data L g).states).filter (·≠q)).map
    (fun i=>((data L g).bit i).neg)))
theorem only_iff (e : Val F) (n) (q) :
    Word.At e (onlyBit L g q) n ↔
    Word.At e ((data L g).bit q) n ∧ ∀i,i≠q → ¬Word.At e ((data L g).bit i) n := by
  simp only [onlyBit,Word.and,Word.conj]
  apply and_congr Iff.rfl; constructor
  · intro h i ne; exact h _ (List.mem_map.mpr ⟨i,by simp [List.mem_finRange,ne],rfl⟩)
  · intro h t ht; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht; exact h i (by simpa [List.mem_finRange] using hi)
def request (f : F) := match f with | .ex a=>a.ex.imp a | _=>F.top
theorem possible (f) : Derives (request f).ex := by
  cases f <;> first | exact Derives.witness_chance _ | exact .mp (Derives.taut (a:=F.top) (fun _=>trivial)) (Derives.a_intro_e .top)

noncomputable def casesFor (j : Index L) : List (F×F) :=
  (List.finRange (data L g).states).flatMap (fun q=>
    ((List.finRange (data L g).tests).filter
      (fun a=>emit L g ((numbers L g).elem q) ((letters L).elem a) == some j)).map
      (fun a=>(onlyBit L g q,(data L g).guard a)))
noncomputable def flag (j : Index L) := F.any ((casesFor L g j).map (fun p=>p.1.and p.2))
theorem flag_iff (j : Index L) (e : Val F) (n) : Word.At e (flag L g j) n ↔
    ∃q : Fin (data L g).states,Word.At e (onlyBit L g q) n ∧
      emit L g ((numbers L g).elem q) (Cube.readWord (test L) e n)=some j := by
  simp only [flag,Word.any]; constructor
  · rintro ⟨_,hm,pos⟩; obtain ⟨⟨_,_⟩,mem,rfl⟩ := List.mem_map.mp hm
    obtain ⟨q,_,ms⟩ := List.mem_flatMap.mp mem
    obtain ⟨a,good,eq⟩ := List.mem_map.mp ms
    cases eq; have gu := (Cube.at_iff ..).mp pos.2
    refine ⟨q,pos.1,?_⟩
    have ok : emit L g ((numbers L g).elem q) ((letters L).elem a)=some j := by exact eq_of_beq (List.mem_filter.mp good).2
    rw [←gu]; exact ok
  · rintro ⟨q,yes,ok⟩
    let v := Cube.readWord (test L) e n
    let a := (letters L).code v
    have eq : (letters L).elem a=v := (letters L).decode _
    have mem : (onlyBit L g q,(data L g).guard a)∈casesFor L g j := by
      apply List.mem_flatMap.mpr; refine ⟨q,List.mem_finRange _,List.mem_map.mpr ⟨a,?_,rfl⟩⟩
      apply List.mem_filter.mpr; refine ⟨List.mem_finRange _,?_⟩
      apply beq_iff_eq.mpr; rw [eq]; exact ok
    exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,yes,(Cube.at_iff ..).mpr eq⟩

noncomputable def flags : Switches L.length where
  flag := flag L g
  state j := by
    apply F.any_state; intro a mem; obtain ⟨⟨_,_⟩,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨q,_,ms⟩ := List.mem_flatMap.mp m
    obtain ⟨t,_,eq⟩ := List.mem_map.mp ms; cases eq
    refine ⟨⟨trivial,F.conj_state ?_⟩,(data L g).stateGuard t⟩
    intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact trivial
  exclusive e t i j a b := by
    obtain ⟨q,h,f⟩ := (flag_iff L g ..).mp a; obtain ⟨r,k,s⟩ := (flag_iff L g ..).mp b
    have same : q=r := Classical.byContradiction (fun ne=>(only_iff L g e t r).mp k |>.2 q ne <| ((only_iff L g e t q).mp h).1)
    subst r; exact Option.some.inj (f.symm.trans s)
  ok j := request L[j]
  possible j := possible L[j]

end Wiring
end ATLRabin.CT
