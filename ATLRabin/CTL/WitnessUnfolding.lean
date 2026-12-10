import ATLRabin.CTL.BranchSpecification

/-! # Unfolding with one continuing child

At every node all true existential subformulas can start separate witnesses.
A node carries an actual infinite path; child 0 continues that same path.
Repeated switches between witnesses still project to genuine original paths.
-/

namespace ATLRabin.CT.Model
open Game Separation Separation.Dir Branching
open Spec
variable {X : Type u} (M : Model X) (L : List F)

abbrev Route := {w : Stream X // M.Legal w}
def tail (r : M.Route) : M.Route :=
  ⟨fun t=>r.val (1+t),M.legal_shift _ r.property 1⟩

noncomputable def seek (r : M.Route) (j : Index L) : M.Route := by
  classical
  exact match L[j] with
  | .ex a => if h : ∃ w : M.Route,w.val 0=r.val 0 ∧ M.Sat a w.val 0
              then h.choose else r
  | _=>r

theorem seek_start (r : M.Route) (j : Index L) : (M.seek L r j).val 0=r.val 0 := by
  classical
  unfold seek; split <;> try rfl
  split <;> rename_i h
  · exact h.choose_spec.1
  · rfl

theorem seek_good (r : M.Route) (j : Index L) (h : L[j]=a.ex) (yes : M.Truth a.ex (r.val 0)) :
    M.Sat a (M.seek L r j).val 0 := by
  classical
  obtain ⟨w,hw,leg,hp⟩ := yes
  have existsRoute : ∃v : M.Route,v.val 0=r.val 0 ∧ M.Sat a v.val 0 := ⟨⟨w,leg⟩,hw,hp⟩
  unfold seek; simp only [h,dif_pos existsRoute]; exact existsRoute.choose_spec.2

noncomputable def tree : Tree (D L) (Lab L) M.Route where
  label r j := by classical exact decide (M.Truth L[j] (r.val 0))
  next r | none=>M.tail r | some j=>M.tail (M.seek L r j)

theorem tree_read (r : M.Route) {p : F} (hp : p∈L) :
    read L ((M.tree L).label r) p=true ↔ M.Truth p (r.val 0) := by
  classical simp [Spec.read,tree,List.idxOf_lt_length_iff.mpr hp]

theorem tree_edge (r : M.Route) (d : D L) :
    M.edge (r.val 0) (((M.tree L).next r d).val 0) := by
  cases d with
  | none=>exact r.property 0
  | some j=>exact M.seek_start L r j ▸ (M.seek L r j).property 0

variable {L}
noncomputable def traceWorld (r : M.Route) (dirs : Stream (D L)) : Stream X :=
  fun n=>((M.tree L).walk r dirs n).val 0

theorem trace_legal (r : M.Route) (dirs : Stream (D L)) : M.Legal (M.traceWorld r dirs) :=
  fun n=>M.tree_edge L ((M.tree L).walk r dirs n) (dirs (n+1))

theorem trace_truth (closed : F.subClosed L) (r : M.Route) (dirs : Stream (D L)) {p} (hp : p∈L) (n) :
    M.Sat p (M.traceWorld r dirs) n ↔ Fut (labels ((M.tree L).word r dirs)) p.lin n :=
  (M.sat_lin ..).trans (p.lin_local n (fun s hs _=>(M.tree_read L _ (closed p hp s hs)).symm))

/-- Old truth along any suffix only depends on the projected suffix. -/
theorem suffix_iff (p : F) (u v : Stream X) (i j : Nat) (eq : ∀ t,u (i+t)=v (j+t)) :
    M.Sat p u i ↔ M.Sat p v j :=
  (M.sat_lin ..).trans ((linear_congr p.lin (fun a t=>by rw [eq])).trans (M.sat_lin ..).symm)

theorem continue_from (r : M.Route) (dirs : Stream (D L)) (i : Nat)
    (silent : ∀ j,i+1≤j → dirs j=none) (t j : Nat) :
    ((M.tree L).walk r dirs (i+t)).val j=((M.tree L).walk r dirs i).val (t+j) := by
  induction t generalizing j with
  | zero=>simp
  | succ t ih=>
    have step : i+(t+1)=i+t+1 := by omega
    rw [step,Tree.walk,silent _ (by omega)]; change ((M.tree L).walk r dirs (i+t)).val (1+j)=_
    rw [ih]; exact congrArg ((M.tree L).walk r dirs i).val (by omega)

theorem realizes_system (p : F) (r : M.Route) (satisfies : M.Sat p r.val 0) :
    ∀ dirs : Stream (D p.closure),dirs 0=none →
      linearWord (decode p.closure) (system p.closure p) ((M.tree p.closure).word r dirs) := by
  let L := p.closure
  intro ds _
  let T := M.tree L
  let w := M.traceWorld r ds
  have g (a) (ha:a∈L) (n) := M.trace_truth p.closure_closed r ds ha n
  apply (laws ..).mpr; constructor
  · intro silent; apply (g p p.self_mem 0).mp
    apply (M.suffix_iff p w r.val 0 0 ?_).mpr satisfies
    intro t; simpa [w,traceWorld,Tree.walk] using M.continue_from r ds 0 silent t 0
  · intro j a hj n
    have exmem : a.ex∈L := hj ▸ List.getElem_mem (l:=L) j.isLt
    have amem : a∈L := p.closure_closed _ exmem _ (.tail _ a.self_mem)
    let node := T.walk r ds n
    let picked := M.seek L node j
    constructor
    · rintro ⟨ok,fired⟩
      change Fires ds j n at fired
      have pickedOk : M.Sat a picked.val 0 :=
        M.seek_good L node j hj ((M.tree_read L node exmem).mp ok)
      apply (g a amem n).mp; apply (M.suffix_iff a w picked.val n 0 ?_).mpr pickedOk
      intro t; cases t with
      | zero=>exact (M.seek_start L node j).symm
      | succ t=>
        have eq : T.walk r ds (n+1)=M.tail picked := by
          change T.next node (ds (n+1))=_; rw [fired.1]; rfl
        have z := M.continue_from r ds (n+1) (fun s hs=>fired.2 s hs) t 0
        change ((M.tree L).walk r ds (n+(t+1))).val 0=_
        rw [show n+(t+1)=(n+1)+t by omega,z]
        change (T.walk r ds (n+1)).val (t+0)=_; rw [eq]
        change picked.val (1+(t+0))=picked.val (0+(t+1)); exact congrArg picked.val (by omega)
    · intro no accepts; apply no
      apply (M.tree_read L node exmem).mpr
      refine ⟨fun t=>w (n+t),rfl,M.legal_shift w (M.trace_legal r ds) n,?_⟩
      exact (M.suffix_iff a w _ n 0 (fun t=>by simp)).mp ((g a amem n).mpr accepts)
end ATLRabin.CT.Model
