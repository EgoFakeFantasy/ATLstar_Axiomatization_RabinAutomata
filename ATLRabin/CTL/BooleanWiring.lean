import ATLRabin.CTL.LastSwitch

import ATLRabin.CTL.RefutationPlayer

/-! # Finite indexing and Boolean guard cubes for native AA -/
namespace ATLRabin.CT
open Separation Separation.Dir OneStep
structure Numbering (A : Type) where
  size : Nat
  code : A → Fin size
  elem : Fin size → A
  decode (a) : elem (code a)=a
  encode (i) : code (elem i)=i
namespace Numbering
noncomputable def ofCovered {A : Type} (full : Covered A) : Numbering A := by
  classical
  let xs := Effect.uniq full.choose
  have cov (a:A) : a∈xs := (Effect.uniq_mem ..).mpr (full.choose_spec a)
  exact ⟨xs.length,fun a=>⟨xs.idxOf a,List.idxOf_lt_length_iff.mpr (cov a)⟩,
    fun j=>xs[j],fun a=>List.getElem_idxOf _,fun j=>Fin.ext ((Effect.uniq_nodup full.choose).idxOf_getElem j.val j.isLt)⟩
theorem option {A : Type} (h : Covered A) : Covered (Option A) := by
  obtain ⟨l,all⟩ := h; exact ⟨none::l.map some,fun
    | none=>.head _ | some a=>.tail _ (List.mem_map.mpr ⟨a,all a,rfl⟩)⟩
end Numbering
namespace F
theorem conj_state {l : List F} (h : ∀a,a∈l→a.StateLike) : (conj l).StateLike := by
  induction l with | nil=>trivial | cons _ _ ih=>exact ⟨h _ (.head _),ih (fun a m=>h a (.tail _ m))⟩
theorem any_state {l : List F} (h : ∀a,a∈l→a.StateLike) : (any l).StateLike := by
  induction l with | nil=>trivial | cons a l ih=>exact ⟨h a (.head _),ih (fun a m=>h a (.tail _ m))⟩
theorem conj_avoid {k l} (h : ∀p,p∈l → k∉p.atoms) : k∉(conj l).atoms := by
  induction l with
  | nil=>simp [conj,atoms]
  | cons a l ih=>simp only [conj,atoms,List.mem_append,not_or]; exact ⟨h a (.head _),ih (fun p m=>h p (.tail _ m))⟩
def view : F → F | t@(.atom _) | t@(.ex _) => t | _=>F.bot
theorem view_state (p : F) : p.view.StateLike := by cases p <;> exact trivial
theorem view_atoms {p : F} {n} (h:n∈p.view.atoms) : n∈p.atoms := by
  cases p <;> simp_all [view,bot,atoms]
theorem lin_leaves {a : F} (m:p∈a.lin.atoms) : p∈a.closure ∧ p.view=p := by
  induction a with
  | atom | ex=>
    have eq := List.mem_singleton.mp m; subst p; exact ⟨self_mem _,rfl⟩
  | top=>cases m
  | neg _ ih | next _ ih=>have h:=ih m; exact ⟨.tail _ h.1,h.2⟩
  | and a b ih jh | «until» a b ih jh=>
    rcases List.mem_append.mp m with ha|hb
    · have h:=ih ha; exact ⟨.tail _ (List.mem_append_left _ h.1),h.2⟩
    · have h:=jh hb; exact ⟨.tail _ (List.mem_append_right _ h.1),h.2⟩
end F
namespace Cube
variable {n : Nat} (test : Fin n→F)
def rect (a : Fin n→Bool) := F.conj ((List.finRange n).map (fun i=>if a i then test i else (test i).neg))
noncomputable def bits (v : F→Prop) : Fin n→Bool := by classical exact fun i=>decide (F.br v (test i))
theorem state {test : Fin n→F} (h : ∀i,(test i).StateLike) (a) : (rect test a).StateLike := by
  apply F.conj_state; intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; split <;> exact h i
theorem avoid {i} {test : Fin n→F} (h : ∀j,i∉(test j).atoms) (a) : i∉(rect test a).atoms := by
  apply F.conj_avoid; intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; split <;> exact h j
theorem br_iff (v : F→Prop) (a : Fin n→Bool) : F.br v (rect test a) ↔ a=bits test v := by
  classical
  rw [rect,F.br_conj]; constructor
  · intro h; funext i; have rule := h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    cases e:a i <;> simp_all [bits]
  · rintro rfl x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    by_cases h:F.br v (test j) <;> simp [bits,h]
noncomputable def readWord (e : Val F) (t : Nat) : Fin n→Bool := by classical exact fun i=>decide (Word.At e (test i) t)
theorem at_iff (e : Val F) (a : Fin n→Bool) (t) : Word.At e (rect test a) t ↔ a=readWord test e t := by
  classical
  have eq : bits test (fun p=>Word.At e p t)=readWord test e t := by
    funext i; simp [bits,readWord,Word.br]
  rw [←Word.br,br_iff,eq]
end Cube
end ATLRabin.CT
