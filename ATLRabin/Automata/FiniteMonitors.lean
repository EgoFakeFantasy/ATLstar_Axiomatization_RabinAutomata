import ATLRabin.Automata.CompilerCertificates

import ATLRabin.Games.ConcurrentRabin

/-! # Finite deterministic pure-past monitors

Modes are all Boolean vectors over the subformula closure (unreachable
ones included). A descriptor is tested on the current mode; a compatibility
constraint is read on the *next* incoming edge. Time zero consumes the
first input letter rather than starting one transition too late. -/

namespace ATLRabin.Separation
open Dir Game
namespace Monitor
variable {A : Type} [DecidableEq A]

def nodes : Dir A → List (Dir A)
  | f@(.atom _) | f@(.top) => [f]
  | f@(.neg a) | f@(.step a) => f :: nodes a
  | f@(.and a b) | f@(.until a b) => f :: (nodes a ++ nodes b)

omit [DecidableEq A] in
theorem mem_nodes (d : Dir A) : d ∈ nodes d := by cases d <;> exact .head _
def covers (ds : List (Dir A)) := ds.flatMap nodes
def tests (ps : List (Pair A)) := ps.flatMap (fun p => [p.hit,p.avoid])
def closure (ps : List (Pair A)) := covers (tests ps)
abbrev Mode (L : List (Dir A)) := Fin L.length → Bool

def vectors : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (vectors n).flatMap (fun v => [Fin.cases false v,Fin.cases true v])
theorem vectors_full {n} (v : Fin n → Bool) : v ∈ vectors n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext (fun i=>Fin.elim0 i))
  | succ n ih =>
    let tail := fun i : Fin n => v i.succ
    have eq : Fin.cases (v 0) tail = v := funext (fun i => Fin.cases rfl (fun _=>rfl) i)
    apply List.mem_flatMap.mpr; refine ⟨tail,ih tail,?_⟩
    rw [←eq] at ⊢
    cases b : v 0 <;> simp 

def read (L : List (Dir A)) (m : Mode L) (f : Dir A) : Bool :=
  if h : L.idxOf f < L.length then m ⟨L.idxOf f,h⟩ else false

def initValue (input : A → Bool) : Dir A → Bool
  | .atom i => input i | .top => true | .neg a => !initValue input a
  | .and a b => initValue input a && initValue input b
  | .step _ => false | .until _ b => initValue input b

def nextValue (input : A → Bool) (last : Dir A → Bool) : Dir A → Bool
  | .atom i => input i | .top => true | .neg a => !nextValue input last a
  | .and a b => nextValue input last a && nextValue input last b
  | .step a => last a
  | .until a b => nextValue input last b || (nextValue input last a && last (.until a b))

def init (L : List (Dir A)) (letter : A → Bool) : Mode L := fun j => initValue letter L[j]
def update (L : List (Dir A)) (m : Mode L) (letter : A → Bool) : Mode L := fun j => nextValue letter (read L m) L[j]
def run (L : List (Dir A)) (w : Game.Stream (A → Bool)) := Reaction.memory (update L) (init L) w
def atomVal (w : Game.Stream (A → Bool)) : Val A := fun a n => w n a = true

omit [DecidableEq A] in
theorem init_correct (w : Game.Stream (A → Bool)) (a : Dir A) :
    initValue (w 0) a = true ↔ Past (atomVal w) a 0 := by
  induction a with
  | atom => rfl
  | top => simp [initValue,denote]
  | neg a ih => simp [initValue,denote,←ih]
  | and a b ha hb => simp [initValue,denote,ha,hb]
  | step a _ => exact iff_of_false Bool.noConfusion (step_base _)
  | «until» a b _ hb =>
    change initValue (w 0) b = true ↔ Until previous _ _ 0
    rw [until_unroll]; simpa using hb

omit [DecidableEq A] in
theorem update_correct (w : Game.Stream (A → Bool)) (last : Dir A → Bool) (n : Nat) (f : Dir A)
    (ok : ∀ t,t ∈ nodes f → (last t = true ↔ Past (atomVal w) t n)) :
    nextValue (w (n+1)) last f = true ↔ Past (atomVal w) f (n+1) := by
  induction f with
  | atom => rfl
  | top => simp [nextValue,denote]
  | neg a ih => simp [nextValue,denote,←ih (fun t h=>ok t (.tail _ h))]
  | and a b ia ib =>
    simp [nextValue,denote,ia (fun t h=>ok t (.tail _ (List.mem_append_left _ h))),
      ib (fun t h=>ok t (.tail _ (List.mem_append_right _ h)))]
  | step a _ =>
    exact (ok a (.tail _ (mem_nodes a))).trans (step_succ _ n).symm
  | «until» a b ia ib =>
    change (_ || (_ && last (.until a b)))=true ↔ Until previous _ _ (n+1)
    rw [until_unroll,step_succ,Bool.or_eq_true,Bool.and_eq_true]
    exact or_congr (ib (fun t h=>ok t (.tail _ (List.mem_append_right _ h))))
      (and_congr (ia (fun t h=>ok t (.tail _ (List.mem_append_left _ h)))) (ok _ (.head _)))

omit [DecidableEq A] in
theorem nodes_down (d : Dir A) {t} (h : t ∈ nodes d) : ∀ f, f∈nodes t → f∈nodes d := by
  induction d with
  | atom | top => obtain rfl := List.mem_singleton.mp h; exact fun _ e=>e
  | neg a ih | step a ih =>
    rcases List.mem_cons.mp h with rfl|sub
    · exact fun _ e=>e
    · exact fun f m => .tail _ (ih sub f m)
  | and a b ia ib | «until» a b ia ib =>
    rcases List.mem_cons.mp h with rfl|sub
    · exact fun _ e=>e
    · rcases List.mem_append.mp sub with l|r
      · exact fun f m => .tail _ (List.mem_append_left _ (ia l f m))
      · exact fun f m => .tail _ (List.mem_append_right _ (ib r f m))

omit [DecidableEq A] in
theorem covers_down {ds : List (Dir A)} {t} (h : t ∈ covers ds) {f} (m : f ∈ nodes t) : f ∈ covers ds := by
  obtain ⟨d,mem,inD⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨d,mem,nodes_down d inD f m⟩

theorem read_coordinate {L : List (Dir A)} {t} (h : t ∈ L) (m : Mode L) :
    read L m t = m ⟨L.idxOf t,List.idxOf_lt_length_of_mem h⟩ := dif_pos _

theorem run_correct (ds : List (Dir A)) (w : Game.Stream (A→Bool)) (n) :
    ∀ f, f ∈ covers ds → (read _ (run (covers ds) w n) f = true ↔ Past (atomVal w) f n) := by
  induction n with
  | zero =>
    intro f mem; rw [read_coordinate mem]
    change initValue (w 0) ((covers ds)[(covers ds).idxOf f]'(List.idxOf_lt_length_of_mem mem)) = true ↔ _
    rw [List.getElem_idxOf]; exact init_correct w f
  | succ n ih =>
    intro f mem; rw [read_coordinate mem]
    change nextValue (w (n+1)) (read _ (run (covers ds) w n)) ((covers ds)[(covers ds).idxOf f]'(List.idxOf_lt_length_of_mem mem)) = true ↔ _
    rw [List.getElem_idxOf]; exact update_correct w _ n f (fun g h=>ih _ (covers_down mem h))

theorem coordinate_correct (ds : List (Dir A)) (w : Game.Stream (A→Bool)) (n) (j : Fin (covers ds).length) :
    run (covers ds) w n j = true ↔ Past (atomVal w) (covers ds)[j] n := by
  cases n with
  | zero => exact init_correct w _
  | succ n => exact update_correct w _ n _ (fun f h => run_correct ds w n f (covers_down (List.getElem_mem j.isLt) h))

def machine (ps : List (Pair A)) : Rabin (Mode (closure ps)) where
  count := ps.length
  hit j m := read (closure ps) m ps[j].hit = true
  avoid j m := read (closure ps) m ps[j].avoid = true

omit [DecidableEq A] in
theorem hit_mem {ps : List (Pair A)} (p : Pair A) (h : p ∈ ps) : p.hit ∈ closure ps ∧ p.avoid ∈ closure ps := by
  have a : p.hit ∈ tests ps := List.mem_flatMap.mpr ⟨p,h,by simp⟩
  have b : p.avoid ∈ tests ps := List.mem_flatMap.mpr ⟨p,h,by simp⟩
  exact ⟨List.mem_flatMap.mpr ⟨_,a,mem_nodes _⟩,List.mem_flatMap.mpr ⟨_,b,mem_nodes _⟩⟩

theorem machine_correct (ps : List (Pair A)) (w : Game.Stream (A→Bool)) :
    (machine ps).Accepts id (run (closure ps) w) ↔ Pair.accepts (atomVal w) ps := by
  have ok (p : Pair A) (h : p∈ps) {f : Dir A} (mem : f∈closure ps) :
      Game.Often (fun n=>read _ (run (closure ps) w n) f=true) ↔ Inf (Past (atomVal w) f) :=
    inf_congr (fun n => run_correct (tests ps) w n f mem)
  constructor
  · rintro ⟨i,pos,no⟩; let p := ps[i.val]'i.isLt
    have mem : p∈ps := List.getElem_mem i.isLt
    obtain ⟨hc,ac⟩ := hit_mem p mem
    exact ⟨p,mem,(ok p mem hc).mp pos,fun h=>no ((ok p mem ac).mpr h)⟩
  · rintro ⟨p,mem,pos,no⟩; obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
    let j : Fin (machine ps).count := ⟨i,lt⟩
    obtain ⟨hc,ac⟩ := hit_mem p mem
    refine ⟨j,?_,?_⟩
    · change Game.Often (fun n=>read _ (run (closure ps) w n) ps[i].hit=true)
      rw [eq]; exact (ok p mem hc).mpr pos
    · change ¬Game.Often (fun n=>read _ (run (closure ps) w n) ps[i].avoid=true)
      rw [eq]; exact fun h=>no ((ok p mem ac).mp h)

theorem recognizes (f : Dir A) (w : Game.Stream (A→Bool)) :
    (machine f.pairs).Accepts id (run (closure f.pairs) w) ↔ Fut (atomVal w) f 0 :=
  (machine_correct f.pairs w).trans (rabin_normal_form f (atomVal w))

end Monitor
end ATLRabin.Separation
