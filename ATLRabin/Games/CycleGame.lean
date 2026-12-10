import ATLRabin.Games.Traps

namespace ATLRabin.Game
universe u
def Often (p : Nat→Prop) := ∀n,∃j,n≤j ∧ p j

/-- A counter advancing by at most one either eventually freezes or
crosses every prescribed sufficiently high integer on an actual step. -/
theorem pulse_cases (f : Nat→Nat) (one : ∀n,f n≤f (n+1) ∧ f (n+1)≤f n+1) :
    (∃n,∀i,f (n+i)=f n) ∨ (∀n m,f n≤m→∃k,n≤k ∧ f k=m ∧ f (k+1)=m+1) := by
  classical
  have mono (n i) : f n≤f (n+i) := by
    induction i with |zero=>exact Nat.le_refl _ |succ i ih=>exact Nat.le_trans ih (one _).1
  by_cases bounded : ∃b,∀k,f k≤b
  · left
    obtain ⟨b,bd⟩ := bounded
    induction b with
    | zero=> exact ⟨0,fun i=>Nat.le_antisymm (Nat.le_trans (bd _) (Nat.zero_le _)) (mono 0 i)⟩
    | succ b ih=>
      by_cases hit : ∃k,f k=b+1
      · obtain ⟨k,e⟩ := hit
        exact ⟨k,fun i=>Nat.le_antisymm (e ▸ bd _) (mono k i)⟩
      · exact ih (fun k=>by have no : f k≠b+1 := fun h=>hit ⟨k,h⟩; have := bd k; omega)
  · right; intro n m low
    have reaches : ∃j, m<f (n+j) := by
      apply Classical.byContradiction; intro no; apply bounded; refine ⟨max (f n) m,?_⟩
      intro k; by_cases nk : n≤k
      · have h : ¬m<f (n+(k-n)) := fun p=>no ⟨k-n,p⟩
        rw [Nat.add_sub_of_le nk] at h; omega
      · have kn : k≤n := by omega
        have h := mono k (n-k); rw [Nat.add_sub_of_le kn] at h; omega
    obtain ⟨j,large⟩ := reaches
    induction j with
    | zero=>simp at large; omega
    | succ j ih=>
      by_cases present : m<f (n+j)
      · exact ih present
      · have a := one (n+j)
        rw [←Nat.add_assoc n j 1] at large
        exact ⟨n+j,by omega,by omega,by omega⟩

noncomputable def counter {V : Type u} {N : Nat} (pos : 0<N) (visit : Fin N→V→Prop) : List V→Nat := by
  classical exact List.rec 0 (fun x _ n=>if visit ⟨n%N,Nat.mod_lt _ pos⟩ x then n+1 else n)
noncomputable def mode {V : Type u} {N : Nat} (pos : 0<N) (visit : Fin N→V→Prop) (l : List V) : Fin N :=
  ⟨counter pos visit l % N,Nat.mod_lt _ pos⟩

open Classical in
theorem counter_cons {V N} (pos : 0<N) (vs : Fin N→V→Prop) (x l) : counter pos vs (x::l)=
    (if vs (mode pos vs l) x then counter pos vs l+1 else counter pos vs l) := by
  classical rfl

namespace Arena.Dom
variable {V : Type u} {A : Arena V} {s : Bool} {W : Goal V}

noncomputable def trivialWin (A : Arena V) (s : Bool) (W : Goal V)
    (all : ∀w : Stream V,A.dom (w 0)→A.Play w→W.good s w) : A.Dom s W where
  zone := A.dom
  inside _ h:=h
  policy _ := A.defaultMove
  positional _ _ _ _:=rfl
  own _ z _ _:=⟨A.default_legal z,(A.default_legal z).1⟩
  other _ _ _ _ e:=e.1
  win w h p _ _:=all w h p

/-- Cycle through the finitely many rival conditions. If infinitely many
targets are reached the top condition wins; if the counter stops, the path
eventually follows one already certified smaller-colour subgame. The Rabin
winning side uses ONE child, so its combined strategy remains positional. -/
noncomputable def cycleWin {N : Nat} (pos : 0<N) (visit : Fin N→V→Prop) (single : s=true→N=1)
    (children : ∀j,(A.outside s (visit j)).Dom s W)
    (cover : ∀j x,(A.outside s (visit j)).dom x→(children j).zone x)
    (ifOften : ∀w : Stream V,A.dom (w 0)→A.Play w→(∀i,Often (fun n=>visit i (w n)))→W.good s w) :
    A.Dom s W := by
  classical
  let act (i : Fin N) (l : List V) (x : V) :=
    if A.Attr s (visit i) x then A.towards s (visit i) x else (children i).policy l x
  let run : Policy V := fun l x=>act (mode pos visit l) l x
  refine ⟨A.dom,fun _ h=>h,run,?_,?_,fun _ _ _ _ e=>e.1,?_⟩
  · intro own h k x
    have same : mode pos visit h=mode pos visit k := Fin.ext (by have h1 := (mode pos visit h).isLt; have h2 := (mode pos visit k).isLt; have := single own; omega)
    dsimp only [run]; rw [same]; dsimp only [act]; split; rfl; exact (children _).positional own _ _ _
  · intro x dx own l
    let i := mode pos visit l
    have legal : A.next x (act i l x) := by
      dsimp only [act]; split
      · exact A.towards_legal _ _ dx
      · rename_i no; exact (fun h=>⟨h.1.1,h.2⟩) ((children i).own _ (cover i x ⟨dx,no⟩) own l).1
    exact ⟨legal,legal.1⟩
  · intro w dw play pre uses
    let tick (n : Nat) := counter pos visit (past pre w n)
    let idx (n : Nat) := mode pos visit (past pre w n)
    have tickNext (n : Nat) : tick (n+1)=if visit (idx n) (w n) then tick n+1 else tick n := counter_cons _ _ _ _
    have dom (n) : A.dom (w n) := by cases n; exact dw; exact (play _).1
    rcases pulse_cases tick (fun n=>by rw [tickNext]; split <;> omega) with ⟨k,frozen⟩|cross
    · let i := idx k
      have settled (n) : idx (k+n)=i := Fin.ext (congrArg (·%N) (frozen n))
      have miss (n) : ¬visit i (w (k+n)) := by
        intro yes
        have aa := tickNext (k+n); rw [settled n,if_pos yes] at aa
        have bb := frozen n; have cc := frozen (n+1); rw [←Nat.add_assoc k n 1] at cc; omega
      have outside (n) : ¬A.Attr s (visit i) (w (k+n)) := by
        intro attr
        let m := k+n
        obtain ⟨j,hit,_⟩ := A.reaches (shift w m) attr (A.play_shift play m) (by
          intro j aj nj own
          have eq : idx (m+j)=i := by simpa [m,Nat.add_assoc] using settled (n+j)
          have aij : A.Attr s (visit i) (w (m+j)) := aj
          simpa only [run,show mode pos visit (past pre w (m+j))=i from eq,act,if_pos aij,shift,Nat.add_assoc] using uses (m+j) own)
        exact miss (n+j) (by simpa [shift,m,Nat.add_assoc] using hit)
      apply (W.tail s w k).1
      apply (children i).win (shift w k) (cover i _ ⟨dom k,outside 0⟩) (fun j=>⟨⟨dom _,outside (j+1)⟩,(play (k+j)).2⟩) (past pre w k)
      intro j own; rw [past_shift]
      have h := uses (k+j) own
      change w ((k+j)+1)=act (idx (k+j)) _ _ at h
      rw [settled j] at h
      simpa only [act,if_neg (outside j),shift,Nat.add_assoc] using h
    · apply ifOften w dw play
      intro i n
      let z := N*(tick n)+i.val
      have bound : tick n≤z := by
        have hh := Nat.mul_le_mul_right (tick n) (show 1≤N from pos)
        simp only [Nat.one_mul] at hh; dsimp [z]; omega
      obtain ⟨k,low,e,up⟩ := cross n z bound
      have eq : idx k=i := Fin.ext (by
        change tick k % N=i.val; rw [e]; simp [z,Nat.add_mod,Nat.mod_eq_of_lt i.isLt])
      have tr := tickNext k
      rw [eq] at tr
      exact ⟨k,low,Classical.byContradiction (fun no=>by rw [if_neg no] at tr; omega)⟩

end Arena.Dom
end ATLRabin.Game
