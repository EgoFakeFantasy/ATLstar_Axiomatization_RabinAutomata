import ATLRabin.CTL.LinearReasoning

/-! # Derived modal transport, state stability and global persistence

Only the printed rules are used. In particular persistence across branching
is not imported as a CTL* semantic validity or assumed during completeness.
-/
namespace ATLRabin.CT.Derives
open F

theorem modal_apply (a b : F) : Derives (((a.imp b).box.and a.box).imp b.box) :=
  lift1 (.c9 a b) (by simp <;> grind)
theorem monoA2 {a b c : F} (h : Derives ((a.and b).imp c)) : Derives ((a.box.and b.box).imp c.box) := by
  have h' := monoA (lift1 h (b:=a.imp (b.imp c)) (by simp <;> grind))
  exact lift2 h' (.c9 b c) (by simp <;> grind)
theorem to_box_conj (l : List F) : Derives ((F.conj (l.map F.box)).imp (F.conj l).box) := by
  induction l with
  | nil=>exact lift1 (.genA (taut (a:=.top) (fun _=>trivial))) (by simp [F.conj])
  | cons a l ih=>
    have st := monoA2 (taut (a:=(a.and (F.conj l)).imp (a.and (F.conj l))) (by simp))
    exact lift2 ih st (by intro v; simp only [List.map_cons,F.conj,F.br_imp,F.br_and]; grind)
theorem mono_list {l : List F} {b : F} (h : Derives ((F.conj l).imp b)) :
    Derives ((F.conj (l.map F.box)).imp b.box) := trans (to_box_conj l) (monoA h)

theorem e_box (p : F) : Derives (p.box.ex.imp p) :=
  lift1 (.c12 p.neg) (by intro v; simp [F.box]; grind)
theorem e_box_box (p : F) : Derives (p.box.ex.imp p.box) := trans (monoE (.c10 p)) (e_box p.box)

theorem modal_stable {p : F} (h : p.StateLike) : Derives (p.imp p.box) := by
  induction p with
  | atom n=>exact .c14 n
  | top=>exact lift1 (.genA (taut (a:=F.top) (fun _=>trivial))) (by simp)
  | ex a=>exact trans (monoE (.c12 a)) (e_box_box a.ex)
  | neg a ih=>
    have ep := trans (monoE (ih h)) (e_box a)
    exact lift2 ep (.c13 a) (by simp <;> grind)
  | and a b ia ib=>
    have lift := monoA2 (taut (a:=(a.and b).imp (a.and b)) (by simp))
    have both := lift2 (ia h.1) (ib h.2) (c:=(a.and b).imp (a.box.and b.box)) (by simp <;> grind)
    exact trans both lift
  | next | «until»=>exact False.elim h
theorem e_stable {p : F} (h : p.StateLike) : Derives (p.ex.imp p) := trans (monoE (modal_stable h)) (e_box p)

theorem fimpG {a b : F} (h : Derives (a.imp b.next)) (same : b=a) : Derives (a.imp a.g) := by
  subst b; exact .mp (.genG h) (.c6 _)
theorem ag_g (p : F) : Derives (p.ag.imp p.ag.g) := by
  have h := monoA (lift1 (.c3 p) (b:=p.g.imp p.g.next) (by simp <;> grind))
  exact fimpG (trans h (.c15 p.g)) rfl
theorem ag_ag (p : F) : Derives (p.ag.imp p.ag.ag) := trans (.c10 p.g) (monoA (ag_g p))
theorem ag_here (p : F) : Derives (p.ag.imp p) := trans (.c11 p.g) (lift1 (.c3 p) (by simp <;> grind))
theorem ag_box (p : F) : Derives (p.ag.imp p.box) := monoA (ltl _ (by simp; intro e h; exact h 0))
theorem ag_every_box (p : F) : Derives (p.ag.imp p.box.ag) := trans (ag_ag p) (monoAG (ag_box p))

/-- Local obligations that are theorems throughout a reachable cone can
    be brought together under AG without external semantic reasoning. -/
theorem ag_conj (a b : F) : Derives ((a.ag.and b.ag).imp (a.and b).ag) := by
  apply monoA2; exact ltl _ (by simp <;> grind)
theorem ag_all (l : List F) : Derives ((F.conj (l.map F.ag)).imp (F.conj l).ag) := by
  induction l with
  | nil=>exact lift1 (.genA (.genG (taut (a:=.top) (fun _=>trivial)))) (by simp [F.conj,F.ag])
  | cons a l ih=>exact lift2 ih (ag_conj a (F.conj l)) (by intro v; simp only [List.map_cons,F.conj,F.br_imp,F.br_and]; grind)
theorem hypotheses {x z : F} {l : List F} (hs : ∀p,p∈l → Derives (x.imp p))
    (h : Derives ((F.conj l).imp z)) : Derives (x.imp z) := by
  have together : Derives (x.imp (F.conj l)) := by
    clear h
    induction l with
    | nil=>exact taut (by simp [F.conj])
    | cons a l ih=>
      have head := hs a (.head _)
      have tail := ih (fun a ha=>hs a (.tail _ ha))
      exact lift2 head tail (by simp [F.conj]; grind)
  exact trans together h
theorem ag_lift {t q : F} (l : List F) (each : ∀a,a∈l → Derives (t.imp a.ag))
    (fromFacts : Derives ((F.conj l).imp q)) : Derives (t.imp q.ag) := by
  apply hypotheses (l:=l.map F.ag) _ (trans (ag_all l) (monoAG fromFacts))
  intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact each a ha

theorem witness_chance (p : F) : Derives (p.ex.imp p).ex := by
  let ok := p.ex.imp p
  have ea := monoA (taut (a:=ok.neg.imp p.ex) (by simp [ok] <;> grind))
  have eb := monoA (taut (a:=ok.neg.imp p.neg) (by simp [ok] <;> grind))
  have impossible := lift2 (trans ea (.c11 _)) (trans eb (lift1 (.c13 p) (b:=p.neg.box.imp p.ex.neg) (by simp <;> grind)))
    (c:=ok.neg.box.neg) (by simp <;> grind)
  exact lift2 impossible (.c13 ok) (by simp <;> grind)

end ATLRabin.CT.Derives
