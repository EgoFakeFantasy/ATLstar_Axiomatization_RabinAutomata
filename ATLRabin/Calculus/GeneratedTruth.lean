import ATLRabin.Calculus.InnermostCut

/-! # Locality on the generated component, including nested full strategies -/
namespace ATLRabin.Mixed
open Game
variable {k A} {X : Type u} (G : CGS.{u,v} k X)
theorem onReach {root : X} {V U : A→X→Prop} (agree : ∀a x,G.Reach root x→(V a x ↔ U a x))
    (p : F k A) (w : Stream X) (seen : ∀j,G.Reach root (w j)) (i) :
    Sat G V p w i ↔ Sat G U p w i := by
  induction p generalizing w i with
  | atom j=>exact agree _ _ (seen i)
  | top=>rfl
  | neg p ih=>exact not_congr (ih w seen i)
  | and p q ih jh=>exact and_congr (ih w seen i) (jh w seen i)
  | next p ih=>exact ih w seen (i+1)
  | «until» p q ih jh=>
    change (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_); simp only [ih w seen,jh w seen]
  | ex p ih=>
    constructor <;> rintro ⟨z,st,leg,h⟩ <;> refine ⟨z,st,leg,?_⟩
    · exact (ih z (fun j=>G.reach_trans (seen i) (st ▸ G.reach_after leg j)) 0).mp h
    · exact (ih z (fun j=>G.reach_trans (seen i) (st ▸ G.reach_after leg j)) 0).mpr h
  | ability c p ih=>
    constructor <;> rintro ⟨σ,win⟩ <;> refine ⟨σ,fun z st out=>?_⟩
    · exact (ih z (fun j=>G.reach_trans (seen i) (st ▸ G.reach_after (G.outcome_legal _ out) j)) 0).mp (win z st out)
    · exact (ih z (fun j=>G.reach_trans (seen i) (st ▸ G.reach_after (G.outcome_legal _ out) j)) 0).mpr (win z st out)
theorem ag_at {V : A→X→Prop} {p : F k A} (wp:p.World) (w : Stream X) (i) :
    Sat G V p.ag w i ↔ ∀z,G.Reach (w i) z→Holds G V p z := by
  rw [F.ag,sat_box]; constructor
  · intro h z seen; obtain ⟨v,st,leg,j,hj⟩:=G.reach_path seen
    exact hj ▸ (isWorld G V wp v j).mp ((sat_g ..).mp (h v st leg) j (Nat.zero_le _))
  · intro h v st leg; apply (sat_g ..).mpr; intro j _
    exact (isWorld G V wp v j).mpr (h _ (st ▸ G.reach_after leg j))
end ATLRabin.Mixed
