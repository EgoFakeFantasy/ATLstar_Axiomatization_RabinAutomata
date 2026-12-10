import ATLRabin.Calculus.GeneratedTruth

/-! # Successive GE elimination, sound finite reconstruction, and completeness

At each stage the unguarded long-term occurrence is replaced by one fresh
world alias. Its defining AG is then exchanged for the signed Rabin
witness under GE. Entire old formulas, not merely the present goal,
survive the unfolding. The actual recursion is on the strictly decreasing
number of non-next coalition occurrences. -/
namespace ATLRabin.Mixed
open Game Separation Paper
namespace F.Cut
variable {k A} {p : F k A} (D : F.Cut p)
abbrev count := D.target.ports.length
def port (i : Fin D.count) : F k A := D.target.ports[i]
def par (i : Fin D.count) : F k (Option A) := (D.port i).ren some
theorem par_world (i : Fin D.count) : (D.par i).World :=
  F.rename_world _ _ (F.port_world D.target _ (List.getElem_mem i.isLt))
theorem par_next (i : Fin D.count) : (D.par i).NextOnly :=
  F.rename_next _ _ (F.port_next D.target _ D.nextTarget (List.getElem_mem i.isLt))
noncomputable def templ := D.target.pattern D.target.ports (fun _ m=>m)
noncomputable def cert : Instance D.count := (Paper.admits_signed D.templ).choose
theorem literal : D.cert.formula=D.templ := (Paper.admits_signed D.templ).choose_spec
theorem faithful : F.dir D.par D.cert.formula=D.target.ren some := by
  rw [D.literal]; exact (F.dir_subst (fun i:Fin D.count=>D.port i) (fun a=>F.atom (some a)) D.templ).symm.trans
    (congrArg (F.ren some) (F.exact_pattern D.target.ports D.target (fun _ m=>m)))
abbrev eta : F k (Option A) := F.atom none
noncomputable abbrev Definition := Rule.G D.cert D.team.val (eta (k:=k) (A:=A)) D.par
noncomputable abbrev W := Rule.E D.cert D.team.val (eta (k:=k) (A:=A)) D.par
noncomputable def nextGoal := (D.body.ren (Sum.inl : Option A→Schema.Vocabulary D.cert (Option A))).and D.W
theorem definition_eq : D.Definition=(eta.iffF ((F.ability D.team D.target).ren some)).ag := by
  rw [Definition,Rule.G_eq,D.faithful]; simp [F.C,D.team.property,F.ren,F.subst]
theorem smaller_goal : D.nextGoal.cost<p.cost := by
  have z := (F.zero_cost D.W).mpr (Rule.E_clean D.cert D.team.val (η:=eta) trivial D.par_world trivial D.par_next)
  simpa [nextGoal,F.cost,F.ren_cost,z] using D.smaller
theorem goal_world (w:p.World) : D.nextGoal.World :=
  ⟨F.rename_world _ _ (D.sort.mpr w),Rule.E_world D.cert _ (η:=eta) trivial D.par_world⟩
theorem consistent (w:p.World) (h : ¬Deriv (Rule.full k) p.neg) : ¬Deriv (Rule.full k) D.nextGoal.neg := by
  intro denied; apply h
  let S := F.ability D.team D.target
  let ρ := F.plug S
  have marker : Deriv (Rule.full k) (D.W.imp (D.body.neg.ren Sum.inl)) :=
    Deriv.lift denied (fun v h=>(F.br_i ..).mpr (fun e b=>h ⟨b,e⟩))
  have old : Deriv (Rule.full k) (D.Definition.imp D.body.neg) :=
    .infer (Rule.Inference.ge D.cert D.team.val (η:=eta) trivial D.par_world (D.sort.mpr w)) marker
  have ws : ∀i,(ρ i).World := fun i=>by cases i <;> trivial
  have back := Deriv.subst ρ ws old
  rw [D.definition_eq] at back
  change Deriv (Rule.full k) (((S.iffF ((S.ren some).subst ρ)).ag).imp (D.body.subst ρ).neg) at back
  rw [F.plug_ren,D.recover] at back
  exact .mp (.genA (.genG (Deriv.taut (by simp)))) back

theorem reconstruct (sol : FinSat D.nextGoal) : FinSat p := by
  obtain ⟨X,g,B,finite,act,v,legal,body,win⟩:=sol
  let U (j : Option A) := B (Sum.inl j)
  let V (j : A) := U (some j)
  let S := F.ability D.team D.target
  have bodyOld : Sat g U D.body v 0 := (sat_ren g Sum.inl B _ v 0).mp body
  have mg := (sat_imp ..).mp (Rule.GW D.cert D.team.val (η:=eta) trivial D.par_world g B v legal 0) win
  have defOld : Sat g U D.Definition v 0 := (sat_ren g Sum.inl B _ v 0).mp mg
  rw [D.definition_eq] at defOld
  have all := (ag_at g (p:=eta.iffF (S.ren some)) (by
    have z : (S.ren some).World := F.rename_world _ _ (by trivial); exact ⟨⟨trivial,z⟩,z,trivial⟩) v 0).mp defOld
  let ρ := F.plug S
  have ws : ∀i,(ρ i).World := fun i=>by cases i <;> trivial
  have agree : ∀ j x,g.Reach (v 0) x → (U j x ↔ Holds g V (ρ j) x) := by
    intro j x reach; cases j with
    | some j=>rfl
    | none=>
      have d:=all x reach
      have eq : U none x ↔ Holds g U (S.ren some) x := by
        change U none x ↔ Holds g U (S.ren some) x
        exact ⟨(sat_imp ..).mp d.1,(sat_imp ..).mp d.2⟩
      exact eq.trans (sat_ren g some U S (fun _=>x) 0)
  have pass := (onReach g agree D.body v (g.reach_after legal) 0).mp bodyOld
  have restore := (sat_subst g V ρ ws D.body v 0).mpr pass
  exact ⟨X,g,V,finite,act,v,legal,D.recover ▸ restore⟩
end F.Cut

theorem promote {k} {R : Extras k} {A} {p : F k A} (h : Deriv (base k) p) : Deriv R p := by
  induction h with
  | ctl h ρ w=>exact .ctl h ρ w
  | mp _ _ a b=>exact .mp a b
  | genA _ h=>exact .genA h
  | genG _ h=>exact .genG h
  | subst ρ w _ h=>exact .subst ρ w h
  | top c=>exact .top c
  | live c=>exact .live c
  | maximal a w=>exact .maximal a w
  | super c d a b h w z=>exact .super c d a b h w z
  | mono c w z _ h=>exact .mono c w z h
  | extra h=>exact False.elim h
  | infer h _ _=>exact False.elim h
theorem finite_full {k} (owner : Fin k) {A} (p : F k A) (w:p.World) (consistent : ¬Deriv (Rule.full k) p.neg) : FinSat p := by
  have recurse (n : Nat) : ∀{A : Type} (p : F k A),p.cost=n→p.World→(¬Deriv (Rule.full k) p.neg)→FinSat p := by
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro A p eq wp co; by_cases hn : p.cost=0
      · exact finite_next owner p ((F.zero_cost p).mp hn) (fun d=>co (promote d))
      · obtain ⟨D⟩:=F.cut_exists p (by omega)
        exact D.reconstruct (ih D.nextGoal.cost (eq ▸ D.smaller_goal) D.nextGoal rfl (D.goal_world wp) (D.consistent wp co))
  exact recurse p.cost p rfl w consistent
theorem full_completeness {k A} (owner : Fin k) (p : F k A) (w:p.World) :
    Deriv (Rule.full k) p ↔ Valid.{0,0} p := by
  refine ⟨sound (Rule.reliable k),?_⟩
  intro valid; apply Classical.byContradiction; intro no
  have co : ¬Deriv (Rule.full k) p.neg.neg := fun h=>no (Deriv.lift h (by simp))
  obtain ⟨_,g,V,_,_,v,leg,fail⟩:=finite_full owner p.neg w co
  exact fail (valid g V v leg 0)
end ATLRabin.Mixed
