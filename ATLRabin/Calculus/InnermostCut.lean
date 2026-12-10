import ATLRabin.Calculus.StrategicRules

/-! # Innermost strategic cuts and exact termination

The measure counts only long-term coalition operators; an arbitrarily
large one-step witness adds zero to it. The input formula is recovered
by one literal world substitution into the fresh alias. -/
namespace ATLRabin.Mixed
namespace F
variable {k A B}
def StepGoal : F k A→Prop | .next p=>p.World | _=>False
open Classical in
noncomputable def cost : F k A→Nat
  | .atom _ | .top=>0 | .neg a | .ex a | .next a=>cost a
  | .and p q | .until p q=>cost p+cost q
  | .ability _ a=>cost a+(if a.StepGoal then 0 else 1)
theorem zero_cost (p : F k A) : p.cost=0 ↔ p.NextOnly := by
  classical
  induction p with
  | atom | top=>exact iff_of_true rfl trivial
  | neg a h | ex a h | next a h=>exact h
  | and p q ih jh | «until» p q ih jh=>simp [cost,NextOnly,ih,jh]
  | ability c a ih=>cases a <;> simp [cost,StepGoal,NextOnly] at *; rename_i q; by_cases h:q.World <;> simp_all
theorem ren_world_iff (f : A→B) (p : F k A) : (p.ren f).World ↔ p.World := by
  induction p with
  | atom | top | ability | ex | next | «until»=>rfl
  | neg p ih=>exact ih
  | and p q ih jh=>exact and_congr ih jh
theorem ren_step_iff (f : A→B) (p : F k A) : (p.ren f).StepGoal ↔ p.StepGoal := by
  cases p <;> first | rfl | apply ren_world_iff
theorem ren_cost (f : A→B) (p : F k A) : (p.ren f).cost=p.cost := by
  classical induction p <;> simp_all [ren,subst,cost,←ren_step_iff f]
def plug (s : F k A) : Option A→F k A | none=>s | some j=>.atom j
theorem plug_ren (s a : F k A) : (a.ren some).subst (plug s)=a := ren_back some (plug s) (fun _=>rfl) a

inductive Surround (k : Nat) (A : Type)
  | neg | next | ex | power (c : Proper k)
  | conjL (r : F k A) | conjR (l : F k A) | untilL (r : F k A) | untilR (l : F k A)
namespace Surround
def place : Surround k A→F k A→F k A
  | .neg,p=>p.neg | .next,p=>p.next | .ex,p=>p.ex | .power c,p=>.ability c p
  | .conjL r,p=>p.and r | .conjR l,p=>l.and p | .untilL r,p=>p.until r | .untilR l,p=>l.until p
def alias : Surround k A→Surround k (Option A)
  | .neg=>.neg | .next=>.next | .ex=>.ex | .power c=>.power c
  | .conjL r=>.conjL (r.ren some) | .conjR l=>.conjR (l.ren some) | .untilL r=>.untilL (r.ren some) | .untilR l=>.untilR (l.ren some)
theorem load (S : Surround k A) (s : F k A) (r : F k (Option A)) :
    (S.alias.place r).subst (plug s)=S.place (r.subst (plug s)) := by
  cases S <;> simp [alias,place,subst,plug_ren]
theorem world (S : Surround k A) {p : F k A} {r : F k (Option A)} (hp:r.World ↔ p.World) :
    (S.alias.place r).World ↔ (S.place p).World := by
  cases S <;> simp [alias,place,World,hp,ren_world_iff]
theorem step (S : Surround k A) {p : F k A} {r : F k (Option A)} (hp:r.World ↔ p.World) :
    (S.alias.place r).StepGoal ↔ (S.place p).StepGoal := by cases S <;> simp [alias,place,StepGoal,hp]
theorem less (S : Surround k A) {p : F k A} {r : F k (Option A)} (hp:r.StepGoal ↔ p.StepGoal) (lt:r.cost<p.cost) :
    (S.alias.place r).cost<(S.place p).cost := by
  classical cases S <;> simp [alias,place,cost,hp,ren_cost] <;> omega
end Surround

structure Cut (p : F k A) where
  team : Proper k
  target : F k A
  nextTarget : target.NextOnly
  body : F k (Option A)
  recover : body.subst (plug (.ability team target))=p
  sort : body.World ↔ p.World
  step : body.StepGoal ↔ p.StepGoal
  smaller : body.cost<p.cost
def Cut.push {p : F k A} (c : Cut p) (S : Surround k A) : Cut (S.place p) where
  team := c.team
  target := c.target
  nextTarget := c.nextTarget
  body := S.alias.place c.body
  recover := (S.load ..).trans (congrArg S.place c.recover)
  sort := S.world c.sort
  step := S.step c.sort
  smaller := S.less c.step c.smaller

theorem cut_exists (p : F k A) (positive : 0<p.cost) : Nonempty (Cut p) := by
  classical
  induction p with
  | atom | top=>exact False.elim (Nat.not_lt_zero _ positive)
  | neg a ih=>exact ⟨(Classical.choice (ih positive)).push .neg⟩
  | ex a ih=>exact ⟨(Classical.choice (ih positive)).push .ex⟩
  | next a ih=>exact ⟨(Classical.choice (ih positive)).push .next⟩
  | and a b ih jh=>
    by_cases h:0<a.cost; exact ⟨(Classical.choice (ih h)).push (.conjL b)⟩
    change 0<a.cost+b.cost at positive; exact ⟨(Classical.choice (jh (by omega))).push (.conjR a)⟩
  | «until» a b ih jh=>
    by_cases h:0<a.cost; exact ⟨(Classical.choice (ih h)).push (.untilL b)⟩
    change 0<a.cost+b.cost at positive; exact ⟨(Classical.choice (jh (by omega))).push (.untilR a)⟩
  | ability c a ih=>
    by_cases h:0<a.cost; exact ⟨(Classical.choice (ih h)).push (.power c)⟩
    exact ⟨⟨c,a,(zero_cost a).mp (by omega),.atom none,rfl,Iff.rfl,Iff.rfl,positive⟩⟩

def ports : F k A→List (F k A)
  | p@(.atom _) | p@(.ability _ _) | p@(.ex _)=>[p]
  | .top=>[] | .neg a | .next a=>a.ports | .and a b | .until a b=>a.ports++b.ports
theorem port_world (p a : F k A) (m:a∈p.ports) : a.World := by
  induction p with
  | atom | ex | ability=>cases List.mem_singleton.mp m; trivial
  | top=>cases m
  | neg _ ih | next _ ih=>exact ih m
  | and _ _ ih jh | «until» _ _ ih jh=>exact (List.mem_append.mp m).elim ih jh
theorem port_next (p a : F k A) (hn:p.NextOnly) (m:a∈p.ports) : a.NextOnly := by
  induction p with
  | atom | ex | ability=>cases List.mem_singleton.mp m; exact hn
  | top=>cases m
  | neg _ ih | next _ ih=>exact ih hn m
  | and _ _ ih jh | «until» _ _ ih jh=>exact (List.mem_append.mp m).elim (ih hn.1) (jh hn.2)
open Classical in
noncomputable def pattern (L : List (F k A)) : (p : F k A)→(∀a,a∈p.ports→a∈L)→Separation.Dir (Fin L.length)
  | .atom j,m=>.atom ⟨L.idxOf (.atom j),List.idxOf_lt_length_iff.mpr (m _ (.head _))⟩
  | .ex a,m=>.atom ⟨L.idxOf (.ex a),List.idxOf_lt_length_iff.mpr (m _ (.head _))⟩
  | .ability c a,m=>.atom ⟨L.idxOf (.ability c a),List.idxOf_lt_length_iff.mpr (m _ (.head _))⟩
  | .top,_=>.top | .neg p,h=>.neg (pattern L p h) | .next p,h=>.step (pattern L p h)
  | .and p q,h=>.and (pattern L p (fun a m=>h a (List.mem_append_left _ m))) (pattern L q (fun a m=>h a (List.mem_append_right _ m)))
  | .until p q,h=>.until (pattern L p (fun a m=>h a (List.mem_append_left _ m))) (pattern L q (fun a m=>h a (List.mem_append_right _ m)))
theorem exact_pattern (L : List (F k A)) (p : F k A) (h:∀a,a∈p.ports→a∈L) :
    dir (fun i:Fin L.length=>L[i]) (pattern L p h)=p := by
  classical
  induction p with
  | atom | ex | ability=>apply List.getElem_idxOf
  | top=>rfl
  | neg a ih | next a ih=>simp only [pattern,dir]; rw [ih h]
  | and a b ih jh | «until» a b ih jh=>simp only [pattern,dir,ih,jh]
end F
end ATLRabin.Mixed
