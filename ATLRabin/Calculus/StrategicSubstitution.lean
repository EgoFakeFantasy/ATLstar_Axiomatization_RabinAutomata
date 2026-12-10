import ATLRabin.Coalitions.NextCompleteness

/-! # Changing alphabets and conservativity for arbitrary nested formulas -/
namespace ATLRabin.Mixed
open Game Separation
namespace F
variable {k A B D}
def ren (f : A→B) (p : F k A) := p.subst (fun i=>.atom (f i))
theorem subst_comp (f : A→F k B) (g : B→F k D) (p : F k A) :
    (p.subst f).subst g=p.subst (fun i=>(f i).subst g) := by
  induction p <;> simp_all [subst]
theorem subst_id (p : F k A) : p.subst F.atom=p := by induction p <;> simp_all [subst]
theorem ren_back (f : A→B) (g : B→F k A) (h : ∀i,g (f i)=.atom i) (p : F k A) :
    (p.ren f).subst g=p := by rw [ren,subst_comp]; simpa only [subst,h] using p.subst_id
theorem p_next (c : Coalition k) {p : F k A} (hp:p.World) (np:p.NextOnly) : (P c p).NextOnly := by
  unfold P C; split
  · exact np
  · exact ⟨hp,np⟩
theorem next_subst (f : A→F k B) (ws:∀i,(f i).World) (ns:∀i,(f i).NextOnly) (p : F k A) (h:p.NextOnly) :
    (p.subst f).NextOnly := by
  induction p with
  | atom i=>exact ns i
  | top=>trivial
  | neg p ih | ex p ih | next p ih=>exact ih h
  | and a b ih jh | «until» a b ih jh=>exact ⟨ih h.1,jh h.2⟩
  | ability c p ih=>obtain ⟨a,rfl,wa,na⟩:=next_payload h; exact ⟨world_subst f ws a wa,ih na⟩
theorem rename_next (f : A→B) (p : F k A) (h:p.NextOnly) : (p.ren f).NextOnly :=
  next_subst (fun i=>.atom (f i)) (fun _=>trivial) (fun _=>trivial) p h
theorem rename_world (f : A→B) (p : F k A) (h:p.World) : (p.ren f).World :=
  world_subst (fun i=>.atom (f i)) (fun _=>trivial) p h
def dir (q : B→F k A) : Dir B→F k A
  | .atom i=>q i | .top=>.top | .neg a=>(dir q a).neg | .and a b=>(dir q a).and (dir q b)
  | .step a=>(dir q a).next | .until a b=>(dir q a).until (dir q b)
theorem dir_subst (q : B→F k A) (f : A→F k D) (a : Dir B) :
    (dir q a).subst f=dir (fun i=>(q i).subst f) a := by induction a <;> simp_all [dir,subst]
theorem dir_native (q : B→State k A) (p : Dir B) :
    path (Witness.pathOf q p)=dir (fun i=>state (q i)) p := by induction p <;> simp_all [Witness.pathOf,path,dir,state]
theorem dir_next (q : B→F k A) (h:∀i,(q i).NextOnly) (p : Dir B) : (dir q p).NextOnly := by
  induction p with
  | atom i=>exact h i | top=>trivial
  | neg _ ih | step _ ih =>exact ih
  | and _ _ ih jh | «until» _ _ ih jh=>exact ⟨ih,jh⟩

/-- A native path formula, used only for transport. Both directions of
the original two-sorted language are kept; no strengthening of syntax. -/
def nativePath : F k A→Path k A
  | .atom a=>.state (.atom a) | .top=>.state .top | .neg p=>.neg p.nativePath
  | .and p q=>.and p.nativePath q.nativePath | .next p=>.next p.nativePath
  | .until p q=>.until p.nativePath q.nativePath | .ability c p=>.state (.can c.val p.nativePath)
  | .ex p=>.state ((State.all p.nativePath.neg).neg)
end F
universe u v
variable {k A B} {X : Type u} (G : CGS.{u,v} k X)
theorem sat_native (V : A→X→Prop) (p : F k A) (w : Stream X) (i) :
    Sat G V p w i ↔ G.PathSat V p.nativePath w i := by
  induction p generalizing w i with
  | atom | top=>rfl
  | neg p ih=>exact not_congr (ih w i)
  | and p q ih jh=>exact and_congr (ih w i) (jh w i)
  | next p ih=>exact ih w (i+1)
  | «until» a b ih jh=>
    change (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_) ↔ (∃t,i≤t ∧ _ ∧ ∀m,i≤m→m<t→_); simp only [ih,jh]
  | ability c p ih=>exact Iff.of_eq (congrArg (fun P=>G.Can c.val.members P (w i)) (funext fun y=>propext (ih y 0)))
  | ex a ih=>
    change (∃v,v 0=w i ∧ G.PathLegal v ∧ _) ↔ ¬G.StateSat V (State.all a.nativePath.neg) (w i)
    rw [G.all_iff]; change (∃v,v 0=w i ∧ G.PathLegal v ∧ _) ↔ ¬∀v,v 0=w i→G.PathLegal v→¬G.PathSat V a.nativePath v 0
    simp only [ih]; grind
theorem sat_ren (f : A→B) (V : B→X→Prop) (p : F k A) (w : Stream X) (i) :
    Sat G V (p.ren f) w i ↔ Sat G (fun a=>V (f a)) p w i := sat_subst G V (fun a=>.atom (f a)) (fun _=>trivial) p w i

theorem edge_old (V : A→X→Prop) (lab : B→G.EdgeWorld→Prop) (p : F k A) (w : Stream G.EdgeWorld) (i) :
    Sat G.edgeGame (G.merged V lab) (p.ren Sum.inl) w i ↔ Sat G V p (fun j=>(w j).project) i := by
  rw [sat_ren,sat_native,sat_native]
  exact (Witness.path_reduct G.edgeGame Sum.inl (G.merged V lab) p.nativePath w i).symm.trans
    (G.edge_path V lab p.nativePath w i)
end ATLRabin.Mixed
