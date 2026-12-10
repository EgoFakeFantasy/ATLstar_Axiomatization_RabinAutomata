import ATLRabin.CTL.SpoilerCircuit

/-! # From the AA word equations to the impossibility of a refuting run

The only facts about E exposed to the linear word checker are the finitely
many legitimate theorems a→Ea. In particular the checker cannot assert a
branching validity merely because it is true in a semantic structure.
-/
namespace ATLRabin.CT
open Game Branching Separation Separation.Dir Derives Spec
namespace F
theorem linear_atom {a : F} (m:p∈a.lin.atoms) : p.lin=Dir.atom p := by
  induction a with
  | atom | ex=>obtain rfl := List.mem_singleton.mp m; rfl
  | top=>cases m
  | neg _ ih | next _ ih=>exact ih m
  | and a b ih jh | «until» a b ih jh=>exact (List.mem_append.mp m).elim ih jh
end F
namespace Wiring
variable (L : List F) (g : Spoiler (D L) (Lab L))
def transBody (A : AAData) := F.conj ((List.finRange A.states).flatMap (fun q=>(List.finRange A.tests).map (A.transition q)))
def uniqBody (A : AAData) := F.conj ((List.finRange A.states).flatMap (fun q=>((List.finRange A.states).filter (·≠q)).map
    (fun t=>((A.bit q).and (A.bit t)).neg)))
def rules (A : AAData) := [(transBody A).ag.imp (transBody A).g,(uniqBody A).ag.imp (uniqBody A).g] ++
  ((List.finRange A.states).map (fun q=>(A.bit q).ax.imp (A.bit q).next)) ++ L.map (fun a=>a.imp a.ex)
theorem validRules (A : AAData) (a : F) (mem : a∈rules L A) : Derives a := by
  rcases List.mem_append.mp mem with h|fold
  · rcases List.mem_append.mp h with duo|box
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at duo
      rcases duo with rfl|rfl <;> exact .c11 _
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp box; exact .c11 _
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp fold; exact a_intro_e _

variable (e : Val F)
noncomputable abbrev sample := Cube.readWord (test L) e
noncomputable abbrev play := stream L g (sample L e)
noncomputable abbrev stateNum (n : Nat) := (numbers L g).code (orbit L g (sample L e) n)
def respects := ∀p,p∈rules L (data L g) → ∀t,Word.At e p t
theorem word_trace (ht : Word.At e (data L g).theta 0) (obey : respects L g e) :
    ∀n,Word.At e (onlyBit L g (stateNum L g e n)) n := by
  let A := data L g
  have init : Word.At e (A.bit A.init) 0 := ht.1
  have th : Word.At e (transBody A).ag 0 := ht.2.1
  have uh : Word.At e (uniqBody A).ag 0 := ht.2.2
  have tt (n) : Word.At e (transBody A) n :=
    (Word.g ..).mp ((Word.imp ..).mp (obey ((transBody A).ag.imp (transBody A).g) (by simp [rules,A]) 0) th) n (Nat.zero_le _)
  have uu (n) : Word.At e (uniqBody A) n :=
    (Word.g ..).mp ((Word.imp ..).mp (obey ((uniqBody A).ag.imp (uniqBody A).g) (by simp [rules,A]) 0) uh) n (Nat.zero_le _)
  have marked (n) : Word.At e (A.bit (stateNum L g e n)) n := by
    induction n with
    | zero=>exact init
    | succ n ih=>
      let q := stateNum L g e n
      let j := (letters L).code (sample L e n)
      have cg : Word.At e (A.guard j) n := (Cube.at_iff ..).mpr ((letters L).decode _)
      have ctl : Word.At e (A.transition q j) n := (Word.conj ..).mp (tt n) _
        (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)
      have forced := (Word.imp ..).mp ctl ⟨ih,cg⟩
      have xr := obey ((A.bit (A.delta q j)).ax.imp (A.bit (A.delta q j)).next)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨A.delta q j,List.mem_finRange _,rfl⟩))) n
      have actual := (Word.x ..).mp ((Word.imp ..).mp xr forced)
      have eq : A.delta q j=stateNum L g e (n+1) := by
        change (numbers L g).code (advance L g ((numbers L g).elem ((numbers L g).code _)) ((letters L).elem ((letters L).code _)))=_
        rw [(numbers L g).decode,(letters L).decode]; rfl
      exact eq ▸ actual
  intro n; apply (only_iff ..).mpr; refine ⟨marked n,?_⟩
  intro i ne hit
  let q := stateNum L g e n
  have h := (Word.conj ..).mp (uu n) _
    (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,List.mem_map.mpr ⟨i,by simp [List.mem_finRange,ne,q],rfl⟩⟩)
  exact h ⟨marked n,hit⟩

theorem correct_flag (ht : Word.At e (data L g).theta 0) (obey : respects L g e) (n j) :
    Word.At e ((flags L g).flag j) n ↔ (play L g e (n+1)).1=some j := by
  have marks := word_trace L g e ht obey n
  let q := stateNum L g e n
  have eq : ((numbers L g).elem q)=orbit L g (sample L e) n := (numbers L g).decode _
  rw [show (flags L g).flag j=flag L g j by rfl,flag_iff]
  constructor
  · rintro ⟨r,hit,out⟩
    have rq : r=q := Classical.byContradiction (fun ne=>((only_iff ..).mp marks).2 r ne (((only_iff ..).mp hit).1))
    subst r; rw [eq] at out; exact out
  · intro hx; refine ⟨q,marks,?_⟩; rw [eq]; exact hx

theorem read_true {p : F} (inside:p∈L) (literal : p.lin=Dir.atom p) (view : p.view=p) (t) :
    Spec.labels (play L g e) p t ↔ e p t := by
  classical
  change Spec.read L (sample L e t) p=true ↔ e p t
  have idx := List.idxOf_lt_length_iff.mpr inside
  unfold Spec.read; rw [dif_pos idx]; change (decide (Word.At e (test L ⟨L.idxOf p,idx⟩) t)=true) ↔ _
  rw [decide_eq_true_eq]; have h : test L ⟨L.idxOf p,idx⟩=p := by
    change L[L.idxOf p].view=p; rw [List.getElem_idxOf idx,view]
  rw [h]; change Fut e p.lin t ↔ _; rw [literal]; rfl
theorem same_linear (cl : F.subClosed L) {a : F} (ha:a∈L) (t) :
    Fut (Spec.labels (play L g e)) a.lin t ↔ Word.At e a t := by
  apply Iff.of_eq; apply congrFun (agree_on future _ _ a.lin ?_) t
  intro p lit; funext j; apply propext; have h := F.lin_leaves lit
  exact read_true L g e (cl a ha p h.1) (F.linear_atom lit) h.2 j

theorem rejection_bad (a : F) (ha:a∈L) (cl:F.subClosed L)
    (refutes : ∀w,(w 0).1=none → g.follows w → ¬linearWord (decode L) (system L a) w)
    (ht : Word.At e (data L g).theta 0) (obey : respects L g e) :
    Word.At e ((flags L g).bad a) 0 := by
  classical
  let S := flags L g
  let w := play L g e
  have one (t j) : Word.At e (S.flag j) t ↔ (w (t+1)).1=some j := correct_flag L g e ht obey t j
  have any (t) : Word.At e S.anyFlag t ↔ (w (t+1)).1≠none := by
    rw [S.at_flag]; constructor
    · rintro ⟨j,h⟩; rw [(one t j).mp h]; simp
    · intro h; cases eq:(w (t+1)).1 with
      | none=>exact (h eq).elim
      | some j=>exact ⟨j,(one ..).mpr eq⟩
  have deny := refutes w rfl (follows L g _)
  apply Classical.byContradiction; intro nb
  apply deny; apply (laws ..).mpr
  constructor
  · intro zero; apply (same_linear L g e cl ha 0).mpr
    apply Classical.byContradiction; intro no; apply nb
    apply (S.bad_word ..).mpr; left
    exact ⟨fun t _ flag=>(any t).mp flag (zero (t+1) (by omega)),no⟩
  · intro j b he t
    have em : b.ex∈L := he ▸ List.getElem_mem (l:=L) j.isLt
    have bi : b∈L := cl b.ex em _ (.tail _ b.self_mem)
    have ep := read_true L g e em (show b.ex.lin=Dir.atom b.ex from rfl) rfl t
    have bp := same_linear L g e cl bi t
    constructor
    · rintro ⟨pos,fire⟩; apply Classical.byContradiction; intro no; apply nb
      apply (S.bad_word ..).mpr; right
      refine ⟨j,t,Nat.zero_le _,(one ..).mpr fire.1,fun s ts flag=>(any s).mp flag (fire.2 (s+1) (by omega)),?_⟩
      have okEq : S.ok j=b.ex.imp b := by change request L[j]=_; rw [he]; rfl
      rw [okEq,Word.imp]; exact fun ok=>no (bp.mpr (ok (ep.mp pos)))
    · intro no good; apply no; apply ep.mpr
      exact (Word.imp ..).mp (obey (b.imp b.ex) (List.mem_append_right _ (List.mem_map.mpr ⟨b,bi,rfl⟩)) t) (bp.mp good)

end Wiring
end ATLRabin.CT
