import ATLRabin.LTL.LinearGraph

namespace ATLRabin.Linear
open F Hue

/-- A finite walk with its exact number of edges (values after that bound
are never used). Includes zero-length walks for an already discharged debt. -/
structure Seg {X : Type} (E : X→X→Prop) (x : X) where
  len : Nat
  atN : Nat → X
  first : atN 0=x
  legal : ∀i,i<len → E (atN i) (atN (i+1))

namespace Seg
variable {X : Type} {E : X→X→Prop} {x : X}
def tip (s : Seg E x) := s.atN s.len
def nil (x : X) : Seg E x := ⟨0,fun _=>x,rfl,fun _ h=>by omega⟩
def step {x y : X} (xy : E x y) : Seg E x := ⟨1,fun n=>if n=0 then x else y,by simp,by
  intro i hi; have e : i=0 := by omega
  simpa [e] using xy⟩
def join (s : Seg E x) (t : Seg E s.tip) : Seg E x where
  len := s.len+t.len
  atN := fun i=>if i<s.len then s.atN i else t.atN (i-s.len)
  first := by
    split
    · exact s.first
    · rename_i h; have e : s.len=0 := by omega
      simpa [t.first,tip,e] using s.first
  legal := by
    intro i hi
    by_cases a : i+1<s.len
    · have b : i<s.len := by omega
      simpa [a,b] using s.legal i b
    · by_cases b : i<s.len
      · have e : i+1=s.len := by omega
        simpa [a,b,e,t.first,tip] using s.legal i b
      · have i' : (i+1)-s.len=(i-s.len)+1 := by omega
        simpa [a,b,i'] using t.legal (i-s.len) (by omega)

theorem left (s : Seg E x) (t : Seg E s.tip) {i} (h : i≤s.len) : (s.join t).atN i=s.atN i := by
  by_cases before : i<s.len
  · simp [join,before]
  · have ii : i=s.len := by omega
    simp [ii,join,t.first,tip]

theorem right (s : Seg E x) (t : Seg E s.tip) (i) : (s.join t).atN (s.len+i)=t.atN i := by
  simp [join,Nat.not_lt_of_ge (Nat.le_add_right _ _)]

end Seg

theorem walk_seg {s} {x y : Hue s} (w : Walk x y) : ∃b : Seg edge x,b.tip=y := by
  induction w with
  | nil=>exact ⟨Seg.nil _,rfl⟩
  | next old e ih=>
    obtain ⟨b,be⟩ := ih
    let t := Seg.step (be ▸ e : edge b.tip _)
    refine ⟨b.join t,?_⟩
    exact (b.right t t.len).trans (by simp [t,Seg.step])

def Releases {s} (x : Hue s) (f : F) := match f with
  | .until a b=>¬x.has (a.until b) ∨ x.has b
  | _=>True

theorem one_release {s} (x : Hue s) (f : F) (closed : ∀(a b : F),f=a.until b→b∈s) :
    ∃b : Seg edge x, ∃j,j≤b.len ∧ Releases (b.atN j) f := by
  classical
  cases f with
  | «until» a b=>
    by_cases yes : x.has (a.until b)
    · obtain ⟨y,xy,yb⟩ := x.pay yes (closed _ _ rfl)
      obtain ⟨seg,sy⟩ := walk_seg xy
      exact ⟨seg,seg.len,Nat.le_refl _,Or.inr (show seg.tip.has b from sy ▸ yb)⟩
    · exact ⟨Seg.nil _,0,Nat.le_refl _,Or.inl yes⟩
  | atom _ | top | neg _ | and _ _ | next _ => exact ⟨Seg.nil _,0,Nat.le_refl _,trivial⟩

theorem round_exists {s : List F} (fs : List F) (closed : ∀(a b : F),a.until b∈fs→b∈s) (x : Hue s) :
    ∃t : Seg edge x, 0<t.len ∧ ∀f,f∈fs→∃j,j≤t.len ∧ Releases (t.atN j) f := by
  induction fs generalizing x with
  | nil =>
    obtain ⟨y,xy⟩ := x.serial
    exact ⟨Seg.step xy,Nat.zero_lt_one,by simp⟩
  | cons f fs ih =>
    obtain ⟨b,j,jb,pay⟩ := one_release x f (fun a b eq=>closed a b (eq ▸ .head _))
    obtain ⟨t,more,rest⟩ := ih (fun a b h=>closed a b (.tail _ h)) b.tip
    refine ⟨b.join t,(by change 0<b.len+t.len; omega),?_⟩
    intro g mem; rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨j,Nat.le_trans jb (Nat.le_add_right _ _),b.left t jb ▸ pay⟩
    · obtain ⟨k,kt,h⟩ := rest g later
      exact ⟨b.len+k,Nat.add_le_add_left kt _,b.right t k ▸ h⟩

/-- Glue arbitrarily long but finite productive rounds on N, without adding
a large ordinal stage or counting a failed search as a witness. -/
structure Agenda (X : Type) (E : X→X→Prop) where
  chunk : (x : X) → Seg E x
  pos : ∀x,0<(chunk x).len

namespace Agenda
variable {X : Type} {E : X→X→Prop} (B : Agenda X E) (x : X)
def start : Nat→X
  | 0=>x | n+1=>(B.chunk (start n)).tip
def clock : Nat→Nat | 0=>0 | n+1=>clock n+(B.chunk (B.start x n)).len
theorem growth (n) : B.clock x n<B.clock x (n+1) := Nat.lt_add_of_pos_right (B.pos _)
theorem strict {n m} (nm : n<m) : B.clock x n<B.clock x m := by
  induction nm with
  | refl=>exact B.growth x _
  | step _ ih=>exact Nat.lt_trans ih (B.growth x _)
theorem floor (n) : n≤B.clock x n := by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (B.growth x n))
theorem index_spec (i) : ∃n,B.clock x n≤i ∧ i<B.clock x (n+1) := by
  induction i with
  | zero=>exact ⟨0,Nat.le_refl 0,B.growth x 0⟩
  | succ i ih=>
    obtain ⟨n,l,r⟩ := ih
    by_cases h : i+1<B.clock x (n+1)
    · exact ⟨n,by omega,h⟩
    · exact ⟨n+1,by omega,Nat.lt_of_le_of_lt r (B.growth x (n+1))⟩
noncomputable def ix (i) := (B.index_spec x i).choose
theorem ix_of {n i} (l : B.clock x n≤i) (r : i<B.clock x (n+1)) : B.ix x i=n := by
  obtain ⟨ll,rr⟩ := (B.index_spec x i).choose_spec
  change B.clock x (B.ix x i)≤i at ll
  change i<B.clock x (B.ix x i+1) at rr
  rcases Nat.lt_trichotomy (B.ix x i) n with a|a|a
  · have h := B.strict x (Nat.lt_succ_of_lt a)
    have k : B.clock x (B.ix x i+1)≤B.clock x n := by by_cases e : B.ix x i+1=n; exact e ▸ Nat.le_refl _; exact Nat.le_of_lt (B.strict x (by omega))
    omega
  · exact a
  · have k : B.clock x (n+1)≤B.clock x (B.ix x i) := by by_cases e : n+1=B.ix x i; exact e ▸ Nat.le_refl _; exact Nat.le_of_lt (B.strict x (by omega))
    omega
noncomputable def route (i) := (B.chunk (B.start x (B.ix x i))).atN (i-B.clock x (B.ix x i))

theorem at_inside (n i) (inside : i < (B.chunk (B.start x n)).len) :
    B.route x (B.clock x n+i)=(B.chunk (B.start x n)).atN i := by
  have ix := B.ix_of x (n:=n) (i:=B.clock x n+i) (by omega) (by change _<_+_; omega)
  unfold route; rw [ix]; simp
theorem at_base (n) : B.route x (B.clock x n)=B.start x n := by
  simpa using (B.at_inside x n 0 (B.pos _)).trans (B.chunk _).first
theorem at_closed (n i) (inside : i≤(B.chunk (B.start x n)).len) :
    B.route x (B.clock x n+i)=(B.chunk (B.start x n)).atN i := by
  rcases Nat.lt_or_eq_of_le inside with lt|rfl
  · exact B.at_inside x n i lt
  · exact B.at_base x (n+1)
theorem steps (i) : E (B.route x i) (B.route x (i+1)) := by
  obtain ⟨n,l,r⟩ := B.index_spec x i
  change i < B.clock x n+(B.chunk (B.start x n)).len at r
  let j := i-B.clock x n
  have l' : j < (B.chunk (B.start x n)).len := by dsimp [j]; omega
  have e : B.clock x n+j=i := by dsimp [j]; omega
  have e' : B.clock x n+(j+1)=i+1 := by omega
  have h := (B.chunk (B.start x n)).legal j l'
  rw [←(B.at_inside x n j l'),←(B.at_closed x n (j+1) (by omega)),e,e'] at h
  exact h

end Agenda
end ATLRabin.Linear
