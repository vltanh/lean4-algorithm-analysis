module
public import AlgorithmAnalysis.DataStructures.RangeRank

/-!
# Range selection from persistent frequency trees

Each new key rebuilds just its root-to-leaf path. A window uses the roots
before its two endpoints. Their count difference on the left branch is the
number of window elements routed left. Querying constructs no difference tree.
-/

@[expose] public section
namespace AlgorithmAnalysis.FrequencyVersions
open Measured RangeRank

inductive Tree where
  | empty
  | node (size : ℕ) (left right : Tree)
  deriving Repr

def size : Tree → ℕ
  | .empty => 0
  | .node n _ _ => n

def first : Tree → Tree
  | .empty => .empty
  | .node _ l _ => l

def second : Tree → Tree
  | .empty => .empty
  | .node _ _ r => r

def Represents (t : Tree) : ℕ → List ℕ → Prop
  | 0,xs => size t = xs.length
  | h+1,xs => size t = xs.length ∧
      Represents (first t) h (low (2^h) xs) ∧ Represents (second t) h (high (2^h) xs)

theorem empty (h : ℕ) : Represents .empty h [] := by
  induction h with
  | zero => rfl
  | succ _ ih => exact ⟨rfl,ih,ih⟩

theorem Represents.size_eq {t h xs} (r : Represents t h xs) : size t = xs.length := by
  cases h
  · exact r
  · exact r.1

inductive Allocation | node

def insert : ℕ → Tree → ℕ → Measured Allocation Tree
  | 0,t,_ => tick Allocation (.node (size t+1) .empty .empty)
  | h+1,t,x =>
    if x < 2^h then
      (insert h (first t) x).bind fun l => tick Allocation (.node (size t+1) l (second t))
    else
      (insert h (second t) (x-2^h)).bind fun r => tick Allocation (.node (size t+1) (first t) r)

theorem insert_cost (h : ℕ) (t : Tree) (x : ℕ) : (insert h t x).cost = h+1 := by
  induction h generalizing t x with
  | zero => rfl
  | succ h ih => rw [insert]; split <;> simp only [Measured.bind,tick_cost,ih]

theorem Represents.insert_spec {t h xs} (v : Represents t h xs) (x : ℕ) :
    Represents (insert h t x).value h (xs++[x]) := by
  induction h generalizing t xs x with
  | zero =>
    rw [Represents,List.length_append,List.length_singleton]
    exact congrArg Nat.succ v.size_eq
  | succ h ih =>
    obtain ⟨a,b,c⟩ := v
    rw [insert,Represents,low_append,high_append]
    split
    next lt =>
      simp only [Measured.bind,tick,List.length_append,List.length_singleton]
      rw [show low (2^h) [x]=[x] by simp [low,lt],
          show high (2^h) [x]=[] by simp [high,not_le_of_gt lt],List.append_nil]
      exact ⟨congrArg Nat.succ a,ih b _,c⟩
    next ge =>
      simp only [Measured.bind,tick,List.length_append,List.length_singleton]
      rw [show low (2^h) [x]=[] by simp [low,ge],
          show high (2^h) [x]=[x-2^h] by simp [high,le_of_not_gt ge],List.append_nil]
      exact ⟨congrArg Nat.succ a,b,ih c _⟩

def versions (h : ℕ) (t : Tree) : List ℕ → Measured Allocation (List Tree)
  | [] => .pure [t]
  | x::xs => (insert h t x).bind fun u => (versions h u xs).map (t::·)

theorem versions_spec (h : ℕ) (t : Tree) (xs : List ℕ) :
    let z := versions h t xs
    z.value = xs.scanl (fun u x => (insert h u x).value) t ∧
    z.cost = xs.length * (h+1) := by
  induction xs generalizing t with
  | nil => simp [versions,Measured.pure]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := ih (insert h t x).value
    simp only [versions,Measured.bind,Measured.map,List.scanl_cons,u,v,
      List.length_cons,insert_cost,Nat.succ_mul]
    exact ⟨trivial,Nat.add_comm _ _⟩

def build (h : ℕ) (xs : List ℕ) := (versions h .empty xs).map List.toArray

def Index (a : Array Tree) (h : ℕ) (xs : List ℕ) :=
  ∀ i ≤ xs.length, Represents (a[i]?.getD .empty) h (xs.take i)

theorem build_spec (h : ℕ) (xs : List ℕ) :
    let z := build h xs
    Index z.value h xs ∧ z.value.size = xs.length+1 ∧ z.cost = xs.length * (h+1) := by
  obtain ⟨v,c⟩ := versions_spec h .empty xs
  simp only [build,Measured.map,v,c,List.size_toArray,List.length_scanl]
  refine ⟨?_,trivial,trivial⟩
  intro i hi
  rw [List.getElem?_toArray,List.getElem?_scanl,ite_eq_left hi,Option.getD_some]
  generalize xs.take i = ys
  induction ys using List.reverseRecOn with
  | nil => exact empty h
  | append_singleton ys a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.insert_spec a

def split (s : Tree × Tree) : ℕ × (Tree × Tree) × (Tree × Tree) :=
  (size (first s.2) - size (first s.1), (first s.1,first s.2),(second s.1,second s.2))

def Between (s : Tree × Tree) (h : ℕ) (xs : List ℕ) :=
  ∃ ys, Represents s.1 h ys ∧ Represents s.2 h (ys++xs)

theorem split_spec (s : Tree × Tree) (h : ℕ) (xs : List ℕ) (v : Between s (h+1) xs) :
    (split s).1 = (low (2^h) xs).length ∧
    Between (split s).2.1 h (low (2^h) xs) ∧ Between (split s).2.2 h (high (2^h) xs) := by
  obtain ⟨ys,⟨_,a,b⟩,⟨_,c,d⟩⟩ := v
  rw [low_append] at c
  rw [high_append] at d
  exact ⟨by simp [split,c.size_eq,a.size_eq],⟨_,a,c⟩,⟨_,b,d⟩⟩

def query (a : Array Tree) (h l r k : ℕ) :=
  descend split h (a[l]?.getD .empty,a[r]?.getD .empty) k

theorem query_spec {a h xs} (v : Index a h xs) (b : Bounded h xs)
    {l r k : ℕ} (le : l ≤ r) (hi : r ≤ xs.length) (hk : k < r-l) :
    let z := query a h l r k
    Selects (slice xs l r) k z.value ∧ z.cost = h := by
  have w : Between (a[l]?.getD .empty,a[r]?.getD .empty) h (slice xs l r) :=
    ⟨_,v l (le.trans hi),by rw [partition le]; exact v r hi⟩
  exact descend_spec split Between split_spec w (b.slice_bound l r)
    (by rw [slice_length hi]; exact hk)

end AlgorithmAnalysis.FrequencyVersions
