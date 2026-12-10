import ATLRabin.CTL.ModalReasoning

/-! # No last switch can refute a real witness

This is an object-calculus derivation, not an appeal to Kripke semantics.
A bad word either has no switch and a bad root, or has a last switch whose
old witness fails. If every path is bad, each marked switch must permit
another one (otherwise A¬ok contradicts Eok). LC now forces a path with
infinitely many switches, impossible for a bad word. -/

namespace ATLRabin.CT
open Separation Separation.Dir Derives
structure Switches (h : Nat) where
  flag : Fin h → F
  state : ∀i,(flag i).StateLike
  exclusive : ∀ (e : Val F) n i j,Word.At e (flag i) n → Word.At e (flag j) n → i=j
  ok : Fin h → F
  possible : ∀i,Derives (ok i).ex
namespace Switches
variable {h : Nat} (S : Switches h)
def anyFlag := F.any ((List.finRange h).map S.flag)
def lastFail (i : Fin h) := ((S.flag i).and ((S.anyFlag.neg.g.next).and (S.ok i).neg)).ev
def bad (p : F) := (S.anyFlag.neg.g.and p.neg).disj (F.any ((List.finRange h).map S.lastFail))

theorem any_state : S.anyFlag.StateLike := by
  have all (l : List (Fin h)) : (F.any (l.map S.flag)).StateLike := by
    induction l with | nil=>exact trivial | cons i l ih=>exact ⟨S.state i,ih⟩
  exact all _
theorem at_flag (e : Val F) (n) : Word.At e S.anyFlag n ↔ ∃i,Word.At e (S.flag i) n := by
  simp [anyFlag,List.mem_finRange]; grind
theorem bad_word (p : F) (e : Val F) (n) :
    Word.At e (S.bad p) n ↔
      ((∀t,n≤t → ¬Word.At e S.anyFlag t) ∧ ¬Word.At e p n) ∨
      ∃ (i : Fin h) (t : Nat),n≤t ∧ Word.At e (S.flag i) t ∧ (∀j,t<j → ¬Word.At e S.anyFlag j) ∧ ¬Word.At e (S.ok i) t := by
  change (_ ↔ _); rw [bad,Word.disj]; apply or_congr
  · simp
  · rw [Word.any]; constructor
    · rintro ⟨f,mem,hf⟩; obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      refine ⟨i,?_⟩; simpa [lastFail,Nat.lt_iff_add_one_le] using hf
    · rintro ⟨i,hi⟩; exact ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,by simpa [lastFail,Nat.lt_iff_add_one_le] using hi⟩
theorem bad_stops (p : F) : Derives ((S.bad p).imp S.anyFlag.ev.g.neg.g) := by
  apply ltl; intro e; apply (Word.imp ..).mpr; intro bad
  apply (Word.g ..).mpr; intro n _ live
  obtain (⟨nil,_⟩|⟨_,t,_,_,after,_⟩) := (S.bad_word ..).mp bad
  · obtain ⟨j,_,hj⟩ := (Word.ev ..).mp ((Word.g ..).mp live n (Nat.le_refl _))
    exact nil j (Nat.zero_le _) hj
  · obtain ⟨j,hj,hit⟩ := (Word.ev ..).mp ((Word.g ..).mp live (max n (t+1)) (Nat.le_max_left ..))
    exact after j (by omega) hit

theorem bad_requires (p : F) : Derives ((S.bad p).imp (p.imp S.anyFlag.ev)) := by
  apply ltl; intro e; simp only [Word.imp,Word.ev]; intro bad yes
  rcases (S.bad_word ..).mp bad with ⟨_,no⟩|⟨i,t,ht,flag,_,_⟩
  · exact (no yes).elim
  · exact ⟨t,ht,(S.at_flag ..).mpr ⟨i,flag⟩⟩

def lastImpl (i : Fin h) := (S.flag i).imp (S.anyFlag.neg.g.next.imp (S.ok i).neg)
theorem bad_last (p : F) (i : Fin h) : Derives ((S.bad p).imp (S.lastImpl i).g) := by
  apply ltl; intro e; simp only [Word.imp,Word.g]; intro bad n _
  change Word.At e ((S.flag i).imp (S.anyFlag.neg.g.next.imp (S.ok i).neg)) n
  simp only [Word.imp,Word.x,Word.g,Word.neg]; intro fi after
  obtain (⟨nil,_⟩|⟨j,t,_,fj,out,wrong⟩) := (S.bad_word ..).mp bad
  · exact (nil n (Nat.zero_le _) ((S.at_flag ..).mpr ⟨i,fi⟩)).elim
  · have eq : t=n := by
      rcases Nat.lt_trichotomy t n with lt|eq|lt
      · exact (out n lt ((S.at_flag ..).mpr ⟨i,fi⟩)).elim
      · exact eq
      · exact (after t lt ((S.at_flag ..).mpr ⟨j,fj⟩)).elim
    subst t; have ji := S.exclusive e n j i fj fi; subst j; exact wrong

theorem if_last_next (i : Fin h) :
    Derives ((S.lastImpl i).box.imp ((S.flag i).imp S.anyFlag.ev.next.ex)) := by
  let st := S.flag i; let n := S.anyFlag; let ok := S.ok i; let q := n.neg.g.next
  have failure : Derives (n.ev.next.ex.neg.imp q.box) := by
    have neg := lift1 (.c13 n.ev.next) (b:=n.ev.next.ex.neg.imp n.ev.next.neg.box) (by simp; grind)
    exact trans neg (monoA (ltl _ (by simp [q] <;> grind)))
  have a1 : Derives ((S.lastImpl i).box.imp (st.box.imp (q.imp ok.neg).box)) := .c9 st _
  have a2 : Derives ((q.imp ok.neg).box.imp (q.box.imp ok.neg.box)) := .c9 .. 
  have notAll : Derives ok.neg.box.neg := lift2 (S.possible i) (.c13 ok) (by simp; grind)
  have z := lift2 a1 (modal_stable (S.state i)) (c:=(S.lastImpl i).box.imp (st.imp (q.imp ok.neg).box)) (by simp; grind)
  have j := lift2 a2 notAll (c:=(q.imp ok.neg).box.imp q.box.neg) (by simp; grind)
  have go := lift2 z j (c:=(S.lastImpl i).box.imp (st.imp q.box.neg)) (by simp; grind)
  exact lift2 go failure (by simp; grind)

theorem can_continue (p : F) : Derives ((S.bad p).box.imp ((S.anyFlag.imp S.anyFlag.ev.next.ex).ag)) := by
  let bridge (i : Fin h) := (S.flag i).imp S.anyFlag.ev.next.ex
  let B := (S.bad p).box
  have each (i) : Derives (B.imp (bridge i).ag) :=
    trans (trans (monoA (S.bad_last p i)) (ag_every_box _)) (monoAG (S.if_last_next i))
  apply ag_lift ((List.finRange h).map bridge)
  · intro d he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; exact each i
  · apply ltl; intro e; simp only [Word.imp,Word.conj]; intro all hit
    obtain ⟨i,fi⟩ := (S.at_flag ..).mp hit
    exact (Word.imp ..).mp (all _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)) fi

/-- Derive the familiar infinite recurrence form using exactly the printed
    LC scheme (Eα, Eβ), with β=⊤. Non-state α is not allowed here. -/
theorem recurrence (p : F) (state : p.StateLike) :
    Derives ((p.imp p.ev.next.ex).ag.imp (p.imp p.ev.g.ex)) := by
  let u := F.top.ex.until p.ex
  have top : Derives F.top.ex := .mp (taut (a:=F.top) (fun _=>trivial)) (a_intro_e .top)
  have up : Derives (p.ev.imp u) := by
    apply ltl_from [F.top.ex,p.imp p.ex]
    · intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl; exact top; exact a_intro_e p
    · intro e hs; simp only [u,Word.imp,Word.ev,Word.u]; rintro ⟨j,le,yes⟩
      exact ⟨j,le,(Word.imp ..).mp (hs _ (by simp) j) yes,fun t _ _=>hs _ (by simp) t⟩
  have dn : Derives (u.imp p.ev) := by
    apply ltl_from [p.ex.imp p]
    · intro _ ha; rcases List.mem_singleton.mp ha with rfl; exact e_stable state
    · intro e hs; simp only [u,Word.imp,Word.ev,Word.u]; rintro ⟨j,le,yes,_⟩
      exact ⟨j,le,(Word.imp ..).mp (hs _ (by simp) j) yes⟩
  have lift := monoE (monoX up)
  have sub : Derives ((p.imp p.ev.next.ex).imp (p.ex.imp u.next.ex)) :=
    lift2 (e_stable state) lift (by simp; grind)
  have fromLC := trans (monoAG sub) (.lc p .top)
  have after := monoE (monoG dn)
  have within := lift2 fromLC (a_intro_e p) (c:=(p.imp p.ev.next.ex).ag.imp (p.imp u.g.ex)) (by simp; grind)
  exact lift2 within after (by simp; grind)

theorem impossible (p : F) : Derives ((S.bad p).box.imp p.neg) := by
  let n := S.anyFlag; let b := (S.bad p).box; let loop := (n.imp n.ev.next.ex).ag
  have cont : Derives (b.imp loop) := S.can_continue p
  have forced : Derives (b.imp (n.imp n.ev.g.ex).ag) := trans (trans cont (ag_ag _)) (monoAG (recurrence n S.any_state))
  have never : Derives (b.imp n.ev.g.neg.box.ag) := trans (monoA (S.bad_stops p)) (ag_every_box _)
  have notE : Derives (n.ev.g.neg.box.imp n.ev.g.ex.neg) := lift1 (.c13 n.ev.g) (by simp; grind)
  have ban := trans never (monoAG notE)
  have extinct : Derives (b.imp n.neg.ag) := by
    apply ag_lift [(n.imp n.ev.g.ex),n.ev.g.ex.neg]
    · intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl; exact forced; exact ban
    · apply taut; simp; grind
  have empty := trans extinct (monoA (ltl (n.neg.g.imp n.ev.neg) (by simp)))
  have root := trans (.c11 (S.bad p)) (S.bad_requires p)
  have nowhere := trans empty (.c11 n.ev.neg)
  exact lift2 root nowhere (by simp; grind)
end Switches
end ATLRabin.CT
