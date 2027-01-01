module
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith

/-! SMAWK on implicit matrices. The counter prices oracle reads,
including two per elimination comparison and one per window entry. -/
@[expose] public section
namespace AlgorithmAnalysis.Smawk
variable {α : Type} [LinearOrder α]
abbrev Mat (α : Type) := ℕ → ℕ → α

/-- Break ties towards the smaller column. -/
def key (A : Mat α) (i x : ℕ) : α ×ₗ ℕ := toLex (A i x,x)
def Total (A : Mat α) (r : ℕ) (c : Finset ℕ) :=
  ∀ i j, i ≤ j → j < r → ∀ x ∈ c, ∀ y ∈ c, x < y → A i y < A i x → A j y < A j x

def MinAt (A : Mat α) (c : Finset ℕ) (i x : ℕ) :=
  x ∈ c ∧ ∀ y ∈ c, key A i x ≤ key A i y

variable {A : Mat α} {c : Finset ℕ} {r : ℕ}
theorem right {i x y : ℕ} (l : x < y) : key A i y ≤ key A i x ↔ A i y < A i x := by
  simp [key,Prod.Lex.le_iff,not_le.mpr l]

theorem mono (t : Total A r c) {i j x y : ℕ} (a : i ≤ j) (b : j < r)
    (h : MinAt A c i x) (k : MinAt A c j y) : x ≤ y := by
  by_contra! l
  have e := t i j a b y k.1 x h.1 l ((right l).mp (h.2 _ k.1))
  have v := k.2 _ h.1
  simp [key,Prod.Lex.le_iff] at v
  grind

def push (A : Mat α) (r y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([y],0)
  | x::s =>
    if A s.length y < A s.length x then
      let z := push A r y s
      (z.1,z.2+1)
    else if s.length+1 < r then (y::x::s,1) else (x::s,1)

/-- Each stack entry is blocked on all rows strictly above its index. -/
def Good (A : Mat α) : List ℕ → Prop
  | [] => True
  | x::s => Good A s ∧ ∀ i < s.length, ∃ z ∈ s, z < x ∧ A i z ≤ A i x

def Keeps (A : Mat α) (r : ℕ) (c : Finset ℕ) (old new : List ℕ) :=
  ∀ i < r, ∀ z ∈ old, MinAt A c i z → z ∈ new

theorem blocked {i x y : ℕ} (m : MinAt A c i x) (a : y ∈ c) (l : y < x)
    (d : A i y ≤ A i x) : False := not_lt_of_ge d ((right l).mp (m.2 y a))

theorem insert (t : Total A r c) (p : 0 < r) (s : List ℕ) (y : ℕ)
    (m : y ∈ c) (g : Good A s) (a : s.length ≤ r)
    (u : ∀ x ∈ s, x ∈ c ∧ x < y) :
    let z := push A r y s
    Good A z.1 ∧ z.1.length ≤ r ∧ z.2 + z.1.length ≤ s.length + 2 ∧
      z.1 ⊆ y::s ∧ Keeps A r c (y::s) z.1 := by
  induction s with
  | nil =>
    simp only [push,Good,List.length_nil,List.length_cons]
    exact ⟨⟨trivial,by simp⟩,p,by decide,List.Subset.refl _,fun _ _ _ h _ => h⟩
  | cons x s ih =>
    obtain ⟨b,l⟩ := u x (by simp)
    obtain ⟨v,w⟩ := g
    rw [push]
    simp only [List.length_cons] at a
    split
    · next e =>
      obtain ⟨f,d,k,o,j⟩ := ih v (by omega) (fun i z => u i (by simp [z]))
      refine ⟨f,d,by simp only [List.length_cons]; omega,o.trans (by grind),?_⟩
      intro i h z n q
      apply j i h z _ q
      by_cases eq : z=x
      · subst z
        by_cases lt : i < s.length
        · obtain ⟨b',m',l',d'⟩ := w i lt
          exact (blocked q (u b' (by simp [m'])).1 l' d').elim
        have lt := t _ i (by omega) h x b y m l e
        have le := q.2 y m
        simp [key,Prod.Lex.le_iff] at le
        grind
      grind
    next e =>
      split
      · next room =>
        refine ⟨⟨⟨v,w⟩,?_⟩,room,by simp; omega,List.Subset.refl _,fun _ _ _ n _ => n⟩
        intro i hi
        exact ⟨x,by simp,l,le_of_not_gt (fun h =>
          e (t i _ (by simp only [List.length_cons] at hi; omega) (by omega) x b y m l h))⟩
      · refine ⟨⟨v,w⟩,a,by simp; omega,by grind,?_⟩
        intro i h z n q
        rcases List.mem_cons.mp n with rfl|n
        · exact (blocked q b l (le_of_not_gt (fun d => e (t i _ (by omega)
            (by omega) x b _ m l d)))).elim
        exact n

def trim (A : Mat α) (r : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],0)
  | y::xs =>
    let a := trim A r xs
    let z := push A r y a.1
    (z.1, a.2+z.2)

theorem reduce (t : Total A r c) (p : 0 < r) (xs : List ℕ)
    (m : ∀ x ∈ xs, x ∈ c) (s : xs.Pairwise (· > ·)) :
    let z := trim A r xs
    Good A z.1 ∧ z.1.length ≤ r ∧ z.2 + z.1.length ≤ 2*xs.length ∧
      z.1 ⊆ xs ∧ Keeps A r c xs z.1 := by
  induction xs with
  | nil => simp [trim,Good,Keeps]
  | cons y xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp s
    obtain ⟨g,l,h,u,w⟩ := ih (fun x e => m x (by simp [e])) b
    obtain ⟨v,j,k,f,d⟩ := insert t p _ y (m y (by simp)) g l
      (fun x e => ⟨m x (List.mem_cons_of_mem _ (u e)),a x (u e)⟩)
    rw [trim]
    refine ⟨v,j,by simp only [List.length_cons]; omega,f.trans (List.cons_subset_cons _ u),?_⟩
    intro i hi x e z
    exact d i hi x (List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (fun n => w i hi x n z))) z

def choose (A : Mat α) (c : Finset ℕ) (i : ℕ) :=
  ((c.sort).argmin (key A i)).getD 0

theorem chosen (A : Mat α) (m : c.Nonempty) (i : ℕ) :
    MinAt A c i (choose A c i) := by
  unfold choose
  cases e : (c.sort).argmin (key A i) with
  | none =>
    have h := List.argmin_eq_none.mp e
    obtain ⟨x,u⟩ := m
    have v : x ∈ c.sort := by simpa using u
    simp [h] at v
  | some x =>
    obtain ⟨a,b,_⟩ := List.argmin_eq_some_iff.mp e
    simpa [MinAt] using And.intro a b

def thin (A : Mat α) (r : ℕ) (c : Finset ℕ) :=
  let z := trim A r c.sort.reverse
  (z.1.toFinset,2*z.2)

theorem eliminated (t : Total A r c) (p : 0 < r) (m : c.Nonempty) :
    let z := thin A r c
    z.1 ⊆ c ∧ z.1.Nonempty ∧ z.1.card ≤ r ∧ z.2+2*z.1.card ≤ 4*c.card ∧
      ∀ i < r, ∀ x, MinAt A z.1 i x → MinAt A c i x := by
  obtain ⟨_,a,b,u,h⟩ := reduce t p c.sort.reverse (by simp)
    (List.pairwise_reverse.mpr c.sortedLT_sort.pairwise)
  simp only [List.length_reverse,Finset.length_sort] at b
  unfold thin
  have k := List.toFinset_card_le (l:=(trim A r c.sort.reverse).1)
  have sub : (trim A r c.sort.reverse).1.toFinset ⊆ c :=
    fun x e => by simpa using u (List.mem_toFinset.mp e)
  have w (i) (hi : i < r) : choose A c i ∈ (trim A r c.sort.reverse).1.toFinset :=
    List.mem_toFinset.mpr (h i hi _ (by simpa using (chosen A m i).1) (chosen A m i))
  exact ⟨sub,⟨_,w 0 p⟩,k.trans a,by dsimp; omega,fun i hi x q =>
    ⟨sub q.1,fun y e => (q.2 _ (w i hi)).trans ((chosen A m i).2 y e)⟩⟩

def lower (f : ℕ → ℕ) (j : ℕ) := if j=0 then 0 else f (j-1)
def window (r : ℕ) (c : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  c.filter (fun x => lower f j ≤ x ∧ (r/2 ≤ j ∨ x ≤ f j))
def rest (r : ℕ) (c : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  c.filter (fun x => j ≤ r/2 ∧ lower f j ≤ x)

def reads (r : ℕ) (c : Finset ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => reads r c f j + (window r c f j).card

theorem adjacent (r : ℕ) (c : Finset ℕ) (f : ℕ → ℕ) (j : ℕ)
    (inc : j < r/2 → lower f j ≤ f j) (b : j ≤ r/2) :
    (window r c f j).card + (rest r c f (j+1)).card ≤ (rest r c f j).card+1 := by
  rw [← Finset.card_union_add_card_inter]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro i m
    simp only [Finset.mem_union,window,rest,lower] at *
    grind
  · rw [Finset.card_le_one]
    simp only [Finset.mem_inter,window,rest,lower]
    grind

def odds (A : Mat α) : Mat α := fun j => A (2*j+1)

theorem sweep (t : Total A r c) {f : ℕ → ℕ}
    (o : ∀ j < r/2, MinAt (odds A) c j (f j)) (n : ℕ) (b : n ≤ (r+1)/2) :
    reads r c f n + (rest r c f n).card ≤ c.card+n := by
  induction n with
  | zero => simp [reads,rest,lower]
  | succ j ih =>
    specialize ih (by omega)
    have a := adjacent r c f j (fun h => by
      rw [lower]
      split
      · omega
      · exact mono t (i:=2*(j-1)+1) (j:=2*j+1) (by omega) (by omega)
          (o _ (by omega)) (o _ h)) (by omega)
    rw [reads]
    omega

def join (A : Mat α) (r : ℕ) (c : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i%2=1 then f (i/2) else choose A (window r c f (i/2)) i

theorem interpolate (t : Total A r c) (m : c.Nonempty) {f : ℕ → ℕ}
    (o : ∀ j < r/2, MinAt (odds A) c j (f j)) (i : ℕ) (hi : i < r) :
    MinAt A c i (join A r c f i) := by
  rw [join]
  split
  · have h : MinAt A c (2*(i/2)+1) (f (i/2)) := o _ (by omega)
    rwa [show 2*(i/2)+1=i by omega] at h
  have w := chosen A m i
  have v : choose A c i ∈ window r c f (i/2) := by
    refine Finset.mem_filter.mpr ⟨w.1,?_,?_⟩
    · rw [lower]; split
      · omega
      exact mono t (i:=2*(i/2-1)+1) (by omega) hi (o _ (by omega)) w
    · by_cases b : r/2 ≤ i/2
      · exact .inl b
      exact .inr (mono t (j:=2*(i/2)+1) (by omega) (by omega) w (o _ (by omega)))
  have q := chosen A (show (window r c f (i/2)).Nonempty from ⟨_,v⟩) i
  exact ⟨(Finset.mem_filter.mp q.1).1,fun y e => (q.2 _ v).trans (w.2 y e)⟩

/-- Return a row-indexed answer table and its oracle charge. -/
def solve (A : Mat α) (r : ℕ) (c : Finset ℕ) : (ℕ → ℕ) × ℕ :=
  if _h : r=0 then (fun _ => 0,0)
  else
    let z := thin A r c
    let o := solve (odds A) (r/2) z.1
    (join A r z.1 o.1,z.2 + o.2 + reads r z.1 o.1 ((r+1)/2))
termination_by r
decreasing_by omega

theorem linear {A : Mat α} {r : ℕ} {c : Finset ℕ} (t : Total A r c) (m : c.Nonempty) :
    (∀ i < r, MinAt A c i ((solve A r c).1 i)) ∧ (solve A r c).2 ≤ 4*c.card+7*r := by
  rw [solve]
  split
  · next e => simp [e]
  next e =>
    obtain ⟨sub,p,a,b,h⟩ := eliminated t (by omega) m
    have full : Total A r (thin A r c).1 :=
      fun i j l k x u y v => t i j l k x (sub u) y (sub v)
    have small : Total (odds A) (r/2) (thin A r c).1 := by
      intro i j l k
      exact full (2*i+1) (2*j+1) (by omega) (by omega)
    obtain ⟨v,d⟩ := linear small p
    have g := sweep full v _ le_rfl
    exact ⟨fun i hi => h i hi _ (interpolate full p v i hi),by dsimp only; omega⟩
termination_by r
decreasing_by omega

theorem leftmost (t : Total A r c) (m : c.Nonempty) {i : ℕ} (hi : i < r) :
    let x := (solve A r c).1 i
    x ∈ c ∧ ∀ y ∈ c, A i x ≤ A i y ∧ (A i x = A i y → x ≤ y) := by
  obtain ⟨a,b⟩ := (linear t m).1 i hi
  exact ⟨a,fun y hy => Prod.Lex.le_iff'.mp (b y hy)⟩

end AlgorithmAnalysis.Smawk
