import ATLRabin.Games.Priority

namespace ATLRabin.Game
universe u
structure Arena (V : Type u) where
  dom : V→Prop
  turn : V→Bool
  step : V→V→Prop
  serial : ∀x,dom x→∃y,dom y ∧ step x y
namespace Arena
variable {V : Type u} (A : Arena V)
def next (x y : V) : Prop := A.dom y ∧ A.step x y
def owns (side : Bool) (x : V) := A.turn x=side
def CPre (side : Bool) (D : V→Prop) (x : V) :=
  (A.owns side x→∃y,A.next x y ∧ D y) ∧ (¬A.owns side x→∀y,A.next x y→D y)
theorem cpre_mono {side P Q} (sub : ∀v,P v→Q v) {x : V} :
    A.CPre side P x→A.CPre side Q x := fun ⟨h,k⟩=>⟨fun own=>by
      obtain ⟨y,xy,py⟩ := h own; exact ⟨y,xy,sub y py⟩,fun oth y xy=>sub y (k oth y xy)⟩

noncomputable def defaultMove (x : V) : V := by
  classical exact if h : A.dom x then (A.serial x h).choose else x

theorem default_legal {x} (hx : A.dom x) : A.next x (A.defaultMove x) := by
  unfold defaultMove; rw [dif_pos hx]; exact (A.serial x hx).choose_spec

def layer (side : Bool) (T : V→Prop) (r : Rank V) : V→Prop :=
  Rank.rec (motive:=fun _=>V→Prop) (fun s _ ih x=> T x ∨ A.CPre side (fun y=>∃j,∃hj:s j,ih j hj y) x) r

def Attr (side : Bool) (T : V→Prop) (x : V) := A.dom x ∧ ∃r,A.layer side T r x

theorem target {s T x} (hx : A.dom x) (t : T x) : A.Attr s T x :=
  ⟨hx,Rank.zero V,Or.inl t⟩

/-- A single stage may require ALL the successors of x. For infinitely
many choices their reachability ranks have a set-sized supremum; no uniform
finite delay or finite branching premise. -/
theorem enter {s T x} (hx : A.dom x) (p : A.CPre s (A.Attr s T) x) : A.Attr s T x := by
  classical
  let H (y : V) := ∃r,A.layer s T r y
  let g (y : V) (h : H y) := h.choose
  refine ⟨hx,.sup H g,Or.inr (A.cpre_mono ?_ p)⟩
  intro y h; have t := h.2
  exact ⟨y,t,t.choose_spec⟩

noncomputable def height (s : Bool) (T : V→Prop) (x : V) : Rank V := by
  classical exact if h : A.Attr s T x then (Rank.min (fun r=>A.layer s T r x) h.2).choose else Rank.zero V

theorem height_spec {s T x} (h : A.Attr s T x) :
    A.layer s T (A.height s T x) x ∧ ∀r,A.layer s T r x→Rank.le (A.height s T x) r := by
  unfold height; rw [dif_pos h]; exact (Rank.min _ h.2).choose_spec

theorem decrease {s T x} (h : A.Attr s T x) (nt : ¬T x) :
    A.CPre s (fun y=>A.Attr s T y ∧ Rank.lt (A.height s T y) (A.height s T x)) x := by
  have l := (A.height_spec h).1
  cases e : A.height s T x with |sup b g=>
    rw [e] at l
    rcases l with yes|actions
    · exact (nt yes).elim
    · have rank {y : V} (hy : A.dom y) (sub : ∃j,∃bj:b j,A.layer s T (g j bj) y) :
          A.Attr s T y ∧ Rank.lt (A.height s T y) (.sup b g) := by
        obtain ⟨j,bj,inY⟩ := sub
        have mem : A.Attr s T y := ⟨hy,_,inY⟩
        exact ⟨mem,j,bj,(A.height_spec mem).2 _ inY⟩
      constructor
      · intro own; obtain ⟨y,xy,sub⟩ := actions.1 own
        exact ⟨y,xy,rank xy.1 sub⟩
      · intro oth y xy; exact rank xy.1 (actions.2 oth y xy)

noncomputable def towards (s : Bool) (T : V→Prop) (x : V) : V := by
  classical
  exact if h : A.Attr s T x ∧ ¬T x ∧ A.owns s x then ((A.decrease h.1 h.2.1).1 h.2.2).choose
    else A.defaultMove x

theorem towards_legal (s : Bool) (T : V→Prop) {x} (hx : A.dom x) : A.next x (A.towards s T x) := by
  classical
  unfold towards; split
  · rename_i h; exact ((A.decrease h.1 h.2.1).1 h.2.2).choose_spec.1
  · exact A.default_legal hx

theorem towards_progress {s T} {x y : V} (hx : A.Attr s T x) (nt : ¬T x) (xy : A.next x y)
    (follow : A.owns s x→y=A.towards s T x) :
    A.Attr s T y ∧ Rank.lt (A.height s T y) (A.height s T x) := by
  classical
  by_cases own : A.owns s x
  · rw [follow own,towards,dif_pos ⟨hx,nt,own⟩]
    exact ((A.decrease hx nt).1 own).choose_spec.2
  · exact (A.decrease hx nt).2 own y xy

theorem reaches {s T} (w : Nat→V) (start : A.Attr s T (w 0))
    (steps : ∀n,A.next (w n) (w (n+1)))
    (follow : ∀n,A.Attr s T (w n)→¬T (w n)→A.owns s (w n)→w (n+1)=A.towards s T (w n)) :
    ∃n,T (w n) ∧ ∀i,i<n→A.Attr s T (w i) := by
  classical
  have go (r : Rank V) : ∀n, A.Attr s T (w n) → A.height s T (w n)=r →
      ∃k,n≤k ∧ T (w k) ∧ ∀i,n≤i→i<k→A.Attr s T (w i) := by
    induction r using (Rank.wf V).induction with |h r ih=>
      intro n hx e; by_cases hit : T (w n)
      · exact ⟨n,Nat.le_refl _,hit,fun i l t=>by omega⟩
      · obtain ⟨hy,lower⟩ := A.towards_progress hx hit (steps n) (follow n hx hit)
        obtain ⟨k,l,t,g⟩ := ih _ (e ▸ lower) (n+1) hy rfl
        exact ⟨k,by omega,t,fun i ni ik=>by by_cases e : i=n; exact e ▸ hx; exact g i (by omega) ik⟩
  obtain ⟨k,_,hit,before⟩ := go _ 0 start rfl
  exact ⟨k,hit,fun _ h=>before _ (Nat.zero_le _) h⟩

/-- Outside an attractor its owner cannot enter; at opponent vertices
at least one legal move stays outside. These are the two trap clauses. -/
theorem escape {s T x} (dom : A.dom x) (out : ¬ A.Attr s T x) :
    (A.owns s x→∀y,A.next x y→¬A.Attr s T y) ∧
    (¬A.owns s x→∃y,A.next x y ∧ ¬A.Attr s T y) := by
  classical
  constructor
  · intro own y xy into
    exact out (A.enter dom ⟨fun _=>⟨y,xy,into⟩,fun n=>(n own).elim⟩)
  · intro oth; apply Classical.byContradiction; intro no
    exact out (A.enter dom ⟨fun h=>(oth h).elim,fun _ y xy=>Classical.byContradiction (fun o=>no ⟨y,xy,o⟩)⟩)

def outside (s : Bool) (T : V→Prop) : Arena V where
  dom x := A.dom x ∧ ¬A.Attr s T x
  turn := A.turn
  step := A.step
  serial := by
    intro x ⟨dom,out⟩
    obtain ⟨own,opp⟩ := A.escape dom out
    by_cases side : A.owns s x
    · obtain ⟨y,dy,xy⟩ := A.serial x dom
      exact ⟨y,⟨dy,own side y ⟨dy,xy⟩⟩,xy⟩
    · obtain ⟨y,xy,o⟩ := opp side; exact ⟨y,⟨xy.1,o⟩,xy.2⟩

end Arena
end ATLRabin.Game
