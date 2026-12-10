import ATLRabin.LTL.LinearRoute

namespace ATLRabin.Linear
open F Hue

def closure (a : F) : List F := a :: match a with
  | .top | .atom _=>[]
  | .neg b | .next b=>closure b
  | .and b c | .until b c=>closure b ++ closure c

theorem closure_self (a : F) : a∈closure a := by cases a <;> exact .head _

theorem closure_in {a f : F} (m : f∈closure a) : ∀g,g∈closure f→g∈closure a := by
  induction a with
  | atom a | top =>
    rw [closure,List.mem_singleton] at m; subst f; exact fun _ h=>h
  | neg a ia | next a ia =>
    rcases List.mem_cons.mp m with rfl|h
    · exact fun _ e=>e
    · exact fun _ e=>List.Mem.tail _ (ia h _ e)
  | «until» a b ia ib | and a b ia ib =>
    rcases List.mem_cons.mp m with rfl|h
    · exact fun _ e=>e
    · rcases List.mem_append.mp h with la|rb
      · exact fun _ e=>List.Mem.tail _ (List.mem_append_left _ (ia la _ e))
      · exact fun _ e=>List.Mem.tail _ (List.mem_append_right _ (ib rb _ e))

abbrev Word := Nat→Nat→Prop
def Holds (w : Word) : F→Nat→Prop
  | .atom k,n=>w n k
  | .top,_=>True
  | .neg a,n=>¬Holds w a n
  | .and a b,n=>Holds w a n ∧ Holds w b n
  | .next a,n=>Holds w a (n+1)
  | .until a b,n=>∃j,n≤j ∧ Holds w b j ∧ ∀k,n≤k→k<j→Holds w a k

theorem Hue.pos_next {s} {x y : Hue s} {a : F} (xy : x.edge y) (xa : x.has a.next) (sa : a∈s) :
    y.has a := Classical.byContradiction (fun no=>edge_next xy xa ((y.neg_iff sa).2 no))

theorem Hue.block_next {s} {x y : Hue s} {a : F} (xy : x.edge y) (xa : x.has a.next.neg) (ya : y.has a) : False := by
  have z : Ent x.tag a.neg.next := trans xa (lift1 (.c4 a) (by intro v; simp; grind))
  have n : Ent y.tag a.neg.neg := trans ya (eb (by simp))
  exact edge_next xy z n

theorem Hue.until_step {s} {x y : Hue s} {a b : F} (xy : x.edge y)
    (bc : b∈s) (uc : a.until b∈s) :
    x.has (a.until b) ↔ x.has b ∨ (x.has a ∧ y.has (a.until b)) := by
  classical
  constructor
  · intro h; by_cases pay : x.has b
    · exact .inl pay
    · have n := (x.neg_iff bc).2 pay
      have t : x.has (a.and (a.until b).next) := trans (both h n) (lift1 (.c7 a b) (by intro v; simp; grind))
      exact .inr ⟨trans t (eb (fun _ h=>h.1)),pos_next xy (trans t (eb (fun _ h=>h.2))) uc⟩
  · rintro (pay|⟨xa,yu⟩)
    · exact trans pay (lift1 (.c7 a b) (by intro v; simp; grind))
    · apply Classical.byContradiction; intro no
      have nu := (x.neg_iff uc).2 no
      have nn : x.has (a.until b).next.neg := trans (both xa nu) (lift1 (.c7 a b) (by intro v; simp; grind))
      exact block_next xy nn yu

theorem release_until {A B U : Nat→Prop} (step : ∀n,U n ↔ B n ∨ (A n ∧ U (n+1)))
    (release : ∀n,∃k,n≤k ∧ (¬U k ∨ B k)) (n) :
    U n ↔ ∃j,n≤j ∧ B j ∧ ∀k,n≤k→k<j→A k := by
  constructor
  · intro yes; obtain ⟨k,nk,goal⟩ := release n
    have short (d i : Nat) (start : U i) (end' : ¬U (i+d) ∨ B (i+d)) :
        ∃j,i≤j ∧ B j ∧ ∀k,i≤k→k<j→A k := by
      induction d generalizing i with
      | zero=>
        exact ⟨i,Nat.le_refl _,(end'.resolve_left (fun no=>no start)),fun _ p q=>by omega⟩
      | succ d ih=>
        rcases (step _).1 start with b|⟨a,u⟩
        · exact ⟨i,Nat.le_refl _,b,fun _ h l=>by omega⟩
        · obtain ⟨j,ij,b,before⟩ := ih (i+1) u (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using end')
          exact ⟨j,by omega,b,fun k ik kj=>by by_cases e : i=k; exact e ▸ a; exact before k (by omega) kj⟩
    exact short (k-n) n yes (by simpa [Nat.add_sub_of_le nk] using goal)
  · rintro ⟨j,nj,b,pre⟩
    have back (d i : Nat) (bj : B (i+d)) (pre : ∀k,i≤k→k<i+d→A k) : U i := by
      induction d generalizing i with
      | zero=>exact (step _).2 (.inl bj)
      | succ d ih=>
        have eq : (i+1)+d=i+(d+1) := by omega
        exact (step _).2 (.inr ⟨pre _ (Nat.le_refl _) (by omega),ih (i+1) (eq ▸ bj)
          (fun k s l=>pre k (by omega) (by omega))⟩)
    exact back (j-n) n (by simpa [Nat.add_sub_of_le nj] using b) (by simpa [Nat.add_sub_of_le nj] using pre)

theorem finite_truth {a : F} (start : Hue (closure a)) :
    ∃w : Word, ∀f,f∈closure a → (Holds w f 0 ↔ start.has f) := by
  classical
  let S := closure a
  have child {f g} (inS : f∈S) (sub : g∈closure f) : g∈S := closure_in inS _ sub
  have sb {f g : F} (u : f.until g∈S) : g∈S :=
    child u (.tail _ (List.mem_append_right _ (closure_self g)))
  let rounds (v : Hue S) := round_exists S (fun _ _ h=>sb h) v
  let B : Agenda (Hue S) Hue.edge := ⟨fun x=>(rounds x).choose,fun x=>(rounds x).choose_spec.1⟩
  let walk := B.route start
  have ed (n) : edge (walk n) (walk (n+1)) := B.steps start n
  have release (f : F) (fs : f∈S) (n : Nat) : ∃k,n≤k ∧ Releases (walk k) f := by
    obtain ⟨j,jb,pay⟩ := (rounds (B.start start n)).choose_spec.2 f fs
    have bound := B.floor start n
    refine ⟨B.clock start n+j,by omega,?_⟩
    change Releases (B.route start (B.clock start n+j)) f
    rw [B.at_closed start n j jb]; exact pay
  let w : Word := fun n k=>(walk n).has (.atom k)
  have all (f) (fs : f∈S) (n : Nat) : Holds w f n ↔ (walk n).has f := by
    induction f generalizing n with
    | atom _=>rfl
    | top=>exact ⟨fun _=>(walk n).theorem_mem (taut F.br_top),fun _=>trivial⟩
    | neg b ib=>
      have bc := child fs (.tail _ (closure_self b))
      exact (not_congr (ib bc n)).trans ((walk n).neg_iff bc).symm
    | and b c ib ic=>
      have bc := child fs (.tail _ (List.mem_append_left _ (closure_self b)))
      have cc := child fs (.tail _ (List.mem_append_right _ (closure_self c)))
      exact (and_congr (ib bc n) (ic cc n)).trans ⟨fun ⟨u,v⟩=>both u v,
        fun uv=>⟨trans uv (eb (fun _ h=>h.1)),trans uv (eb (fun _ h=>h.2))⟩⟩
    | next b ih=>
      have bc := child fs (.tail _ (closure_self b))
      apply (ih bc (n+1)).trans _
      exact ⟨fun p=>Classical.byContradiction (fun bad=>block_next (ed n) (((walk n).neg_iff fs).2 bad) p),
        fun p=>pos_next (ed n) p bc⟩
    | «until» b c ib ic=>
      have bc := child fs (.tail _ (List.mem_append_left _ (closure_self b)))
      have cc := sb fs
      have t := release_until (fun i=>Hue.until_step (ed i) cc fs) (release _ fs) n
      apply Iff.trans _ t.symm
      change (∃j,n≤j ∧ Holds w c j ∧ ∀k,n≤k→k<j→Holds w b k) ↔ _
      simp only [ib bc,ic cc]
  have zero : walk 0=start := B.at_base start 0
  exact ⟨w,fun f fs=>zero ▸ all f fs 0⟩

theorem weak_complete (f : F) (valid : ∀w : Word,Holds w f 0) : HL f := by
  classical
  apply Classical.byContradiction; intro no
  have c : Cons f.neg := fun yes=>no (lift1 yes (by intro v; simp))
  obtain ⟨x,h⟩ := Hue.one c (closure_self f.neg)
  obtain ⟨w,z⟩ := finite_truth x
  exact (z f.neg (closure_self _)).2 h (valid w)

end ATLRabin.Linear
