import ATLRabin.Coalitions.FiniteTruthTypes

/-! # Finite local CTL* constraints for Pauly tables -/
namespace ATLRabin.Mixed
open Separation
inductive Law (k n : Nat)
  | top (c : Coalition k) | live (c : Coalition k)
  | empty (b : Test n) | grand (b : Test n)
  | local (c : Coalition k) (b d : Test n)
  | super (c d : Coalition k) (b f : Test n)
  | link (i : Fin n)
namespace Law
open Classical in
noncomputable def enumeration (k n : Nat) : List (Law k n) :=
  let c := Monitor.vectors k
  let b := Table.all n
  (c.map Law.top)++(c.map Law.live)++(b.map Law.empty)++(b.map Law.grand)++
  (c.flatMap fun i=>b.flatMap fun u=>b.map (Law.local i u))++
  (c.flatMap fun i=>c.flatMap fun j=>b.flatMap fun u=>b.map (Law.super i j u))++
  ((List.finRange n).map Law.link)
theorem present (l : Law k n) : l∈enumeration k n := by
  cases l <;> simp [enumeration,List.mem_flatMap,List.mem_map,Monitor.vectors_full,Table.in_all]
end Law

structure Shape (k n : Nat) where
  q : Fin n→CT.F
  label : Coalition k→Test n→CT.F
  original : Fin n→CT.F
  team : Fin n→Coalition k
namespace Shape
variable (S : Shape k n)
open Classical in
noncomputable def clause : Law k n→CT.F
  | .top c=>S.label c Table.tt | .live c=>(S.label c Table.ff).neg
  | .empty b=>(S.label (Coalition.empty k) b).iffF (Table.ctl S.q b).ax
  | .grand b=>(S.label (Coalition.grand k) b).iffF (S.label (Coalition.empty k) (Table.neg b)).neg
  | .local c b d=>((Table.ctl S.q b).imp (Table.ctl S.q d)).ax.imp ((S.label c b).imp (S.label c d))
  | .super c d b f=>if Team.Apart c d then ((S.label c b).and (S.label d f)).imp
      (S.label (Team.union c d) (Table.meet b f)) else .top
  | .link i=>(S.original i).iffF (S.label (S.team i) (Table.proj i))
noncomputable def rules : CT.F := CT.F.conj ((Law.enumeration k n).map S.clause)
theorem is_world (l : Law k n) (hl : ∀c b,(S.label c b).StateLike) (ho : ∀i,(S.original i).StateLike) :
    (S.clause l).StateLike := by
  cases l with
  | top | live=>apply hl
  | empty=>exact ⟨⟨hl ..,trivial⟩,trivial,hl ..⟩
  | grand=>exact ⟨⟨hl ..,hl ..⟩,hl ..,hl ..⟩
  | «local»=>exact ⟨trivial,hl ..,hl ..⟩
  | super=>simp only [clause]; split; exact ⟨⟨hl ..,hl ..⟩,hl ..⟩; trivial
  | link=>exact ⟨⟨ho _,hl ..⟩,hl ..,ho _⟩
theorem rules_world (hl : ∀c b,(S.label c b).StateLike) (ho : ∀i,(S.original i).StateLike) :
    S.rules.StateLike := by
  apply CT.F.conj_state; intro _ h; obtain ⟨l,_,rfl⟩:=List.mem_map.mp h; exact S.is_world l hl ho
theorem use_clause {X : Type} (M : CT.Model X) {x : X} (h : M.Truth S.rules x) (l) : M.Truth (S.clause l) x :=
  (M.conj_sat ..).mp h _ (List.mem_map.mpr ⟨l,Law.present l,rfl⟩)

variable {R : Extras k} (ρ : Nat→F k A) (q : Fin n→F k A) (ws : ∀i,(q i).World)
  (hq : ∀i,F.ctl ρ (S.q i)=q i)
  (hz : ∀c b,F.ctl ρ (S.label c b)=F.P c (Table.mixed q b))
  (ho : ∀i,F.ctl ρ (S.original i)=F.P (S.team i) (q i))
include ws hq hz ho in
theorem derived_clause (l : Law k n) : Deriv R (F.ctl ρ (S.clause l)) := by
  have st (b : Test n) : (Table.mixed q b).World := Table.mixed_world ws b
  have eq (b : Test n) : F.ctl ρ (Table.ctl S.q b)=Table.mixed q b := by rw [Table.subst_ctl,show (fun i=>F.ctl ρ (S.q i))=q from funext hq]
  cases l with
  | top c=>
    rw [clause,hz]
    exact .mp (.top c) (.mono c trivial (st _) (Deriv.taut (fun v=>(F.br_i ..).mpr (fun _=>(Table.mixed_br ..).mpr trivial))))
  | live c=>
    change Deriv R (F.ctl ρ (S.label c Table.ff)).neg; rw [hz]
    have h := Deriv.mono (R:=R) c (st Table.ff) (b:=.bot) trivial
      (Deriv.taut (fun v=>(F.br_i ..).mpr (fun b=>False.elim ((Table.mixed_br ..).mp b))))
    exact Deriv.lift2 h (.live c) (by simp; grind)
  | empty b=>
    change Deriv R ((F.ctl ρ (S.label (Coalition.empty k) b)).iffF (F.ctl ρ (Table.ctl S.q b)).ax)
    rw [hz,eq,F.P,F.C_empty]; exact Deriv.taut (by simp [F.ax])
  | grand b=>
    change Deriv R ((F.ctl ρ (S.label _ b)).iffF (F.ctl ρ (S.label _ _)).neg); rw [hz,hz]
    have aux := Deriv.agreeP (R:=R) (Coalition.empty k) (p:=(Table.mixed q b).neg) (q:=Table.mixed q (Table.neg b))
      (st b) (st _) (Deriv.taut (by intro v; simp [Table.mixed_br,Table.neg]))
    exact Deriv.lift2 (Deriv.grand _ (st b)) aux (by simp; grind)
  | «local» c b d=>
    change Deriv R (((F.ctl ρ (Table.ctl S.q b)).imp (F.ctl ρ (Table.ctl S.q d))).ax.imp
      ((F.ctl ρ (S.label c b)).imp (F.ctl ρ (S.label c d))))
    rw [eq,eq,hz,hz]; exact Deriv.localMon c (st b) (st d)
  | super c d b f=>
    simp only [clause]; split
    · rename_i apart
      change Deriv R (((F.ctl ρ (S.label c b)).and (F.ctl ρ (S.label d f))).imp (F.ctl ρ (S.label _ _))); rw [hz,hz,hz]
      have h := Deriv.super (R:=R) c d (Table.mixed q b) (Table.mixed q f) apart (st b) (st f)
      have m := Deriv.mono (R:=R) (Team.union c d) (a:=(Table.mixed q b).and (Table.mixed q f)) (b:=Table.mixed q (Table.meet b f))
        ⟨st b,st f⟩ (st _) (Deriv.taut (by intro v; simp [Table.mixed_br,Table.meet]))
      exact Deriv.lift2 h m (by simp; grind)
    · exact Deriv.taut (fun _=>trivial)
  | link i=>
    change Deriv R ((F.ctl ρ (S.original i)).iffF (F.ctl ρ (S.label _ _))); rw [ho,hz]
    exact Deriv.agreeP (S.team i) (ws i) (st _) (Deriv.taut (by intro v; classical simp [Table.mixed_br,Table.proj,Table.bits]))

include ws hq hz ho in
theorem derived_rules : Deriv R (F.ctl ρ S.rules) := by
  rw [rules,F.ctl_conj,List.map_map]; apply Deriv.conjunction; intro _ mem
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem; exact S.derived_clause ρ q ws hq hz ho l
end Shape
end ATLRabin.Mixed
