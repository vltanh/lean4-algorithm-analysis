module
public import AlgorithmAnalysis.Graphs.Matching.Assignment
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Dense Hungarian algorithm. Row-indexed assignments, signed prices.
A reached column holds a shared list of assignments to change.
Each unreached row stores a column witnessing its minimum slack. -/
@[expose] public noncomputable section
namespace AlgorithmAnalysis.Hungarian
open Assignment Finset Function
abbrev SetN (n : ℕ) := Finset (Fin n)
abbrev Path (n : ℕ) := List (Fin n × Fin n)
structure Tree (n : ℕ) where
  a : Answer n
  seen : SetN n
  via : Fin n → Fin n
  ways : Fin n → Path n

variable {n : ℕ} {c : Cost n} {s : SetN n} {r : Fin n} {t : Tree n} {a : Answer n}

def applyPath (p : Fin n → Fin n) : Path n → Fin n → Fin n
  | [] => p
  | (j,i)::l => update (applyPath p l) j i

def reach (r : Fin n) (t : Tree n) := insert r (t.seen.image t.a.row)
def slack (c : Cost n) (a : Answer n) (j i : Fin n) := c j i - a.u j - a.v i
def key (c : Cost n) (t : Tree n) (j : Fin n) := slack c t.a j (t.via j)
def path (t : Tree n) (i : Fin n) := applyPath t.a.row (t.ways i)

structure Valid (c : Cost n) (s : SetN n) (a : Answer n) : Prop where
  inj : Set.InjOn a.row ↑s
  feasible : ∀ j i, 0 ≤ slack c a j i
  tight : ∀ j ∈ s, slack c a j (a.row j) = 0

structure State (c : Cost n) (s : SetN n) (r : Fin n) (t : Tree n) : Prop where
  ok : Valid c s t.a
  free : r ∉ s.image t.a.row
  sub : t.seen ⊆ s
  best : ∀ j ∉ t.seen, t.via j ∈ reach r t ∧ ∀ i ∈ reach r t, key c t j ≤ slack c t.a j i
  length : ∀ i ∈ reach r t, (t.ways i).length ≤ t.seen.card
  outside : ∀ i ∈ reach r t, ∀ j ∉ t.seen, path t i j = t.a.row j
  inside : ∀ i ∈ reach r t, ∀ j ∈ t.seen, path t i j ∈ reach r t ∧ slack c t.a j (path t i j) = 0
  cover : ∀ i ∈ reach r t, ∀ x ∈ insert r (s.image t.a.row),
    x=i ∨ ∃ j ∈ s, path t i j = x

def beginTree (a : Answer n) (r : Fin n) : Tree n := ⟨a,∅,fun _ => r,fun _ => []⟩

theorem begin_ok (g : Valid c s a) (h : r ∉ s.image a.row) :
    State c s r (beginTree a r) := by
  refine ⟨g,h,empty_subset _,?_,?_,?_,?_,?_⟩ <;>
    simp [beginTree,reach,path,applyPath,key,mem_image]
  exact fun i m => .inr ⟨i,m,rfl⟩

theorem fresh (g : State c s r t) {j : Fin n} (m : j ∈ s) (h : j ∉ t.seen) :
    t.a.row j ∉ reach r t := by
  intro z
  rcases mem_insert.mp z with e|e
  · exact g.free (mem_image.mpr ⟨j,m,e⟩)
  obtain ⟨u,b,l⟩ := mem_image.mp e
  exact h (g.ok.inj (g.sub b) m l ▸ b)

def shift (r : Fin n) (t : Tree n) (d : ℤ) : Tree n :=
  { t with a := {t.a with
      u := fun j => if j ∈ t.seen then t.a.u j - d else t.a.u j
      v := fun i => if i ∈ reach r t then t.a.v i + d else t.a.v i} }

theorem delta (r : Fin n) (t : Tree n) (c : Cost n) (d : ℤ) (j i : Fin n) :
    slack c (shift r t d).a j i = slack c t.a j i +
      (if j ∈ t.seen then d else 0) - (if i ∈ reach r t then d else 0) := by
  simp only [slack,shift]; split_ifs <;> omega

theorem raise (g : State c s r t) (d : ℤ) (p : 0 ≤ d) (b : ∀ j ∉ t.seen, d ≤ key c t j) :
    State c s r (shift r t d) := by
  have v : Valid c s (shift r t d).a := by
    refine ⟨g.ok.inj,?_,?_⟩
    · intro j i
      rw [delta]
      have := g.ok.feasible j i
      split_ifs with l h h
      · omega
      · omega
      · have := (b j l).trans ((g.best j l).2 i h); omega
      · omega
    · intro j m
      change slack _ _ j (t.a.row j) = _
      rw [delta,g.ok.tight j m]
      by_cases h : j ∈ t.seen
      · have a : t.a.row j ∈ reach r t := mem_insert_of_mem (mem_image_of_mem _ h)
        simp [a,h]
      · simp [h,fresh g m h]
  refine ⟨v,g.free,g.sub,?_,g.length,g.outside,?_,g.cover⟩
  · intro j h
    obtain ⟨m,u⟩ := g.best j h
    refine ⟨m,fun i l => ?_⟩
    change slack c (shift r t d).a j (t.via j) ≤ _
    change i ∈ reach r t at l
    rw [delta,delta,ite_eq_left l,ite_eq_left m]
    have a := u i l
    unfold key at a; omega
  · intro i h j m
    obtain ⟨z,k⟩ := g.inside i h j m
    change j ∈ t.seen at m
    refine ⟨z,?_⟩
    change slack _ _ j (path t i j) = _
    rw [delta,k,ite_eq_left m,ite_eq_left z]; omega

def improve (c : Cost n) (t : Tree n) (j : Fin n) : Tree n :=
  let i := t.a.row j
  {t with seen := insert j t.seen
          ways := update t.ways i ((j,t.via j)::t.ways (t.via j))
          via := fun y => if slack c t.a y i < key c t y then i else t.via y}

theorem reached (c : Cost n) (r : Fin n) (t : Tree n) (j : Fin n) :
    reach r (improve c t j) = insert (t.a.row j) (reach r t) := by
  simp [reach,improve,insert_comm]

theorem extended (g : State c s r t) {j : Fin n} (h : j ∉ t.seen)
    (m : j ∈ s) (z : key c t j=0) : State c s r (improve c t j) := by
  have f := fresh g m h
  have k := (g.best j h).1
  have a (i : Fin n) (u : i ∈ reach r t) :
      (improve c t j).ways i = t.ways i := by
    have b : i ≠ t.a.row j := by rintro rfl; contradiction
    simp [improve,b]
  have b (i : Fin n) (u : i ∈ reach r t) : path (improve c t j) i = path t i := by
    rw [path,a i u]; rfl
  have d : path (improve c t j) (t.a.row j) = update (path t (t.via j)) j (t.via j) := by
    simp [improve,path,applyPath]
  have l (i : Fin n) (u : i ∈ reach r t) : i ∈ reach r (improve c t j) := by
    rw [reached]; exact mem_insert_of_mem u
  refine ⟨g.ok,g.free,insert_subset m g.sub,?_,?_,?_,?_,?_⟩
  · intro y e
    change y ∉ insert j t.seen at e
    obtain ⟨v,w⟩ := g.best y (fun r => e (mem_insert_of_mem r))
    rw [reached]
    unfold key at *
    simp only [improve,mem_insert]
    split
    · next q =>
      refine ⟨.inl rfl,fun i e => ?_⟩
      rcases e with rfl|e
      · exact le_rfl
      exact q.le.trans (w _ e)
    · next q =>
      refine ⟨.inr v,fun i e => ?_⟩
      rcases e with rfl|e
      · exact le_of_not_gt q
      exact w _ e
  · intro i u
    rw [reached] at u
    change _ ≤ (insert j t.seen).card
    rw [card_insert_of_notMem h]
    rcases mem_insert.mp u with rfl|r
    · simpa [improve] using g.length _ k
    rw [a _ r]; exact (g.length _ r).trans (Nat.le_succ _)
  · intro i u y e
    rw [reached] at u
    change y ∉ insert j t.seen at e
    simp only [mem_insert,not_or] at e
    rcases mem_insert.mp u with rfl|r
    · rw [d,update_of_ne e.1]; exact g.outside _ k _ e.2
    rw [b _ r]; exact g.outside _ r _ e.2
  · intro i u y e
    rw [reached] at u
    change y ∈ insert j t.seen at e
    rcases mem_insert.mp u with rfl|r
    · rw [d]
      by_cases q : y=j
      · subst y; rw [update_self]; exact ⟨l _ k,z⟩
      rw [update_of_ne q]
      obtain ⟨p,w⟩ := g.inside _ k y ((mem_insert.mp e).resolve_left q)
      exact ⟨l _ p,w⟩
    rw [b _ r]
    rcases mem_insert.mp e with rfl|e
    · rw [g.outside _ r _ h,reached]; exact ⟨mem_insert_self _ _,g.ok.tight _ m⟩
    obtain ⟨p,w⟩ := g.inside _ r _ e
    exact ⟨l _ p,w⟩
  · intro i u x e
    rw [reached] at u
    rcases mem_insert.mp u with rfl|r
    · rw [d]
      rcases g.cover _ k x e with eq|⟨y,p,w⟩
      · exact .inr ⟨j,m,by rw [update_self,eq]⟩
      by_cases q : y=j
      · subst y; rw [g.outside _ k _ h] at w; exact .inl w.symm
      exact .inr ⟨y,p,by rw [update_of_ne q,w]⟩
    rw [b _ r]; exact g.cover _ r x e

def install (t : Tree n) (j : Fin n) : Answer n :=
  {t.a with row := update (path t (t.via j)) j (t.via j)}

theorem augment (g : State c s r t) {j : Fin n} (h : j ∉ s) (z : key c t j = 0) :
    Valid c (insert j s) (install t j) := by
  have f : j ∉ t.seen := fun e => h (g.sub e)
  have l := (g.best j f).1
  have p : insert r (s.image t.a.row) ⊆ (insert j s).image (install t j).row := by
    intro y e
    rcases g.cover _ l y e with eq|⟨x,u,v⟩
    · exact mem_image.mpr ⟨j,mem_insert_self _ _,by simp [install,eq]⟩
    have d : x ≠ j := fun a => h (a ▸ u)
    exact mem_image.mpr ⟨x,mem_insert_of_mem u,by simp [install,d,v]⟩
  refine ⟨card_image_iff.mp (le_antisymm card_image_le ?_),g.ok.feasible,?_⟩
  · have a := card_le_card p
    rwa [card_insert_of_notMem g.free,card_image_iff.mpr g.ok.inj,
      ←card_insert_of_notMem h] at a
  intro x u
  change slack c t.a x (update (path t (t.via j)) j (t.via j) x) = 0
  by_cases d : x = j
  · subst x; rw [update_self]; exact z
  rw [update_of_ne d]
  by_cases y : x ∈ t.seen
  · exact (g.inside _ l _ y).2
  rw [g.outside _ l _ y]; exact g.ok.tight _ ((mem_insert.mp u).resolve_left d)

def pick (s : SetN n) (f : Fin n → ℤ) (h : s.Nonempty) := (s.exists_min_image f h).choose

theorem minimum (s : SetN n) (f : Fin n → ℤ) (h : s.Nonempty) :
    pick s f h ∈ s ∧ ∀ j ∈ s, f (pick s f h) ≤ f j := (s.exists_min_image f h).choose_spec

structure Result (n : ℕ) where
  used : SetN n
  answer : Answer n
  steps : ℕ
  writes : ℕ

def seek (c : Cost n) (s : SetN n) (r : Fin n) : ℕ → Tree n → Result n
  | 0, t => ⟨s,t.a,0,0⟩
  | k+1,t =>
    if h : (univ \ t.seen).Nonempty then
      let j := pick _ (key c t) h
      let v := shift r t (key c t j)
      if j ∈ s then
        let b := seek c s r k (improve c v j)
        {b with steps := b.steps+1}
      else ⟨insert j s,install v j,1,(v.ways (v.via j)).length+1⟩
    else ⟨s,t.a,0,0⟩

theorem search (g : State c s r t) (p : s.card < n) (k : ℕ) (fuel : s.card < t.seen.card+k) :
    let z := seek c s r k t
    Valid c z.used z.answer ∧ z.used.card=s.card+1 ∧
      z.steps+t.seen.card ≤ s.card+1 ∧ z.writes ≤ s.card+1 := by
  induction k generalizing t with
  | zero => have := card_le_card g.sub; omega
  | succ k ih =>
    have b := card_le_card g.sub
    have l : (univ \ t.seen).Nonempty := by
      obtain ⟨x,m,u⟩ := exists_mem_notMem_of_card_lt_card
        (show t.seen.card < (univ : SetN n).card by simpa using b.trans_lt p)
      exact ⟨x,mem_sdiff.mpr ⟨m,u⟩⟩
    let j := pick _ (key c t) l
    obtain ⟨e,w⟩ := minimum _ (key c t) l
    have h : j ∉ t.seen := (mem_sdiff.mp e).2
    let v := shift r t (key c t j)
    have a : State c s r v := raise g _ (g.ok.feasible _ _)
      (fun x y => w x (mem_sdiff.mpr ⟨mem_univ _,y⟩))
    have m := (g.best j h).1
    have f : key c v j = 0 := by
      change slack c (shift r t (key c t j)).a j (t.via j) = 0
      rw [delta,ite_eq_right h,ite_eq_left m]; unfold key; omega
    rw [seek,dite_eq_left l]
    dsimp only
    by_cases d : j ∈ s
    · rw [ite_eq_left d]
      have size : (improve c v j).seen.card = t.seen.card+1 := card_insert_of_notMem h
      obtain ⟨i,y,o,u⟩ := ih (extended a h d f) (by rw [size]; omega)
      rw [size] at o
      exact ⟨i,y,by dsimp only; rw [add_right_comm]; exact o,u⟩
    rw [ite_eq_right d]
    have q := g.length _ m
    exact ⟨augment a d f,card_insert_of_notMem d,by dsimp; omega,Nat.succ_le_succ (q.trans b)⟩

def init (c : Cost n) : Answer n :=
  ⟨id,fun j => c j (pick univ (c j) ⟨j,mem_univ _⟩),fun _ => 0⟩

theorem initialized (c : Cost n) : Valid c ∅ (init c) := by
  refine ⟨by simp [Set.InjOn],fun j i => ?_,by simp⟩
  have e := (minimum univ (c j) ⟨j,mem_univ _⟩).2 i (mem_univ _)
  simp [init,slack,e]

def grow (c : Cost n) : ℕ → Result n
  | 0 => ⟨∅,init c,0,0⟩
  | k+1 =>
    let z := grow c k
    if h : (univ \ z.used.image z.answer.row).Nonempty then
      let r := h.choose
      let b := seek c z.used r (k+1) (beginTree z.answer r)
      {b with steps := z.steps+b.steps, writes := z.writes+b.writes}
    else z

theorem phases (c : Cost n) (k : ℕ) (l : k ≤ n) :
    let z := grow c k
    Valid c z.used z.answer ∧ z.used.card=k ∧
      2*z.steps ≤ k*(k+1) ∧ 2*z.writes ≤ k*(k+1) := by
  induction k with
  | zero => exact ⟨initialized c,rfl,by simp [grow],by simp [grow]⟩
  | succ k ih =>
    obtain ⟨g,u,a,b⟩ := ih (by omega)
    let z := grow c k
    have p : (univ \ z.used.image z.answer.row).Nonempty := by
      have q : z.used.card=k := u
      obtain ⟨x,m,h⟩ := exists_mem_notMem_of_card_lt_card
        (show (z.used.image z.answer.row).card < (univ : SetN n).card by
          rw [card_image_iff.mpr g.inj,q]; simp; omega)
      exact ⟨x,mem_sdiff.mpr ⟨m,h⟩⟩
    have h := (mem_sdiff.mp p.choose_spec).2
    obtain ⟨v,m,t,w⟩ := search (begin_ok g h) (by omega) (k+1) (by rw [u]; omega)
    rw [grow,dite_eq_left p]
    rw [u] at m t w
    simp only [beginTree,card_empty,add_zero] at t w
    refine ⟨v,m,?_,?_⟩ <;> dsimp only [beginTree] <;> nlinarith

def solve (c : Cost n) := grow c n

theorem cubic (c : Cost n) :
    let z := solve c
    Optimal c z.answer ∧ 2*(n*z.steps) ≤ n*n*(n+1) ∧ 2*z.writes ≤ n*(n+1) := by
  obtain ⟨g,u,b,d⟩ := phases c n le_rfl
  have l : (grow c n).used = univ := eq_univ_of_card _ (by simpa using u)
  have e : Tight c (grow c n).answer := by
    refine ⟨fun i j h => g.inj (by simp [l]) (by simp [l]) h,fun j i => ?_,fun j => ?_⟩
    · have := g.feasible j i; unfold slack at this; omega
    · have := g.tight j (by simp [l]); unfold slack at this; omega
  exact ⟨verified e,by unfold solve; nlinarith [Nat.mul_le_mul_left n b],d⟩

end AlgorithmAnalysis.Hungarian
