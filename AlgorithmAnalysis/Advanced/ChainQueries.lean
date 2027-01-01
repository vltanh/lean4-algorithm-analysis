module
public import AlgorithmAnalysis.Advanced.Heavy
public import AlgorithmAnalysis.DataStructures.SegmentTree
public import Mathlib.Data.Nat.Log

/-! Heavy-light path products given a heavy-first numbering, subtree
sizes, chain-head and parent arrays. The head jumps skip entire heavy
chains. A route certifies the path by individual edges; the query runs
on the arrays alone. No arity bound is used. -/

@[expose] public section
namespace AlgorithmAnalysis.ChainQueries
open SegmentTree
variable {α : Type}
structure Index where
  top : ℕ → ℕ
  up : ℕ → ℕ
  count : ℕ → ℕ

variable (a : Index) (v : List α) (root : ℕ)

/-- The start vertex may be internal to a chain. Light steps have
a distinct sibling of at least the same size. -/
inductive Route : ℕ → ℕ → List α → Prop
  | start (ht : a.top root ≤ root) (pos : 0 < a.count root) (b : root < v.length) :
      Route root 0 [v[root]]
  | heavy {i l xs} (prev : Route i l xs)
      (par : a.up (i+1) = i) (same : a.top (i+1) = a.top i)
      (pos : 0 < a.count (i+1)) (small : a.count (i+1) < a.count i)
      (b : i+1 < v.length) : Route (i+1) l (xs ++ [v[i+1]])
  | light {i j l xs} (prev : Route i l xs) (lt : i < j)
      (par : a.up j = i) (head : a.top j = j)
      (sibling : ℕ) (big : a.count j ≤ sibling)
      (room : 1 + a.count j + sibling ≤ a.count i)
      (pos : 0 < a.count j) (b : j < v.length) : Route j (l+1) (xs ++ [v[j]])

abbrev Ranges := List (ℕ × ℕ)

def pieces (j : ℕ) : Ranges :=
  let s := a.top j
  if root < s ∧ a.up s < j then (s,j+1) :: pieces (a.up s)
  else [(root,j+1)]
termination_by j
decreasing_by exact (by assumption : root < a.top j ∧ a.up (a.top j) < j).2

def collect : Ranges → List α
  | [] => []
  | (i,j)::r => collect r ++ (v.take j).drop i

theorem layout {i l xs} (h : Route a v root i l xs) :
    root ≤ i ∧ a.top i ≤ i ∧ (root < a.top i → a.up (a.top i) < a.top i) ∧
    Heavy.Path (a.count root) (a.count i) l := by
  induction h with
  | start ht pos => exact ⟨le_rfl,ht,by omega,.stop _ pos⟩
  | @heavy i l xs _ par same pos small b ih =>
    refine ⟨by omega,by omega,by rw [same]; exact ih.2.2.1,?_⟩
    have extend {n d k : ℕ} (p : Heavy.Path n d k) (sm : a.count (i+1) < d) :
        Heavy.Path n (a.count (i+1)) k := by
      induction p with
      | stop => exact .heavy sm (.stop _ pos)
      | heavy s _ ih => exact .heavy s (ih sm)
      | light t u w _ ih => exact .light t u w (ih sm)
    exact extend ih.2.2.2 small
  | @light i j l xs _ lt par head sibling big room pos b ih =>
    refine ⟨by omega,by omega,by rw [head,par]; omega,?_⟩
    have extend {n d k : ℕ} (p : Heavy.Path n d k) (sm : 1+a.count j+sibling ≤ d) :
        Heavy.Path n (a.count j) (k+1) := by
      induction p with
      | stop => exact .light sibling big sm (.stop _ pos)
      | heavy s _ ih => exact .heavy s (ih sm)
      | light t u w _ ih => exact .light t u w (ih sm)
    exact extend ih.2.2.2 room

theorem endpoints {i j : ℕ} (b : j < v.length) (l : i ≤ j) :
    (v.take (j+1)).drop i = (v.take j).drop i ++ [v[j]] := by
  rw [List.take_succ_eq_append_getElem b,List.drop_append_of_le_length]
  rw [List.length_take]; omega

theorem singleton {i : ℕ} (b : i < v.length) :
    (v.take (i+1)).drop i = [v[i]] := by
  rw [endpoints v b le_rfl,List.drop_take]
  simp

theorem extract {i l xs} (h : Route a v root i l xs) :
    collect v (pieces a root i) = xs ∧ (pieces a root i).length = l+1 := by
  induction h with
  | start ht pos b =>
    rw [pieces]
    simp [show ¬root < a.top root by omega,collect,singleton v b]
  | @heavy i l xs prev par same pos small b ih =>
    obtain ⟨low,high,good,_⟩ := layout a v root prev
    rw [pieces] at ih ⊢
    dsimp only at ih ⊢
    rw [same]
    by_cases e : root < a.top i
    · have lt := good e
      simp only [e,show a.up (a.top i) < i by omega,
        show a.up (a.top i) < i+1 by omega,and_self,ite_true,collect,List.length_cons] at ih ⊢
      rw [endpoints v b (by omega),← List.append_assoc,ih.1]
      exact ⟨rfl,ih.2⟩
    · simp only [e,false_and,ite_false,collect,List.nil_append,List.length_cons] at ih ⊢
      rw [endpoints v b (by omega),ih.1]
      exact ⟨rfl,ih.2⟩
  | @light i j l xs prev lt par head sibling big room pos b ih =>
    have low := (layout a v root prev).1
    rw [pieces]
    simp [head,par,show root < j by omega,lt,collect,singleton v b,ih]


variable [Monoid α]

/-- Each call charges segment tree combinations and one product for
adjoining the fragment to the product of preceding fragments. -/
def evaluate (h : ℕ) (t : SegmentTree.Tree α) : Ranges → α × ℕ
  | [] => (1,0)
  | (i,j)::r =>
    let u := evaluate h t r
    let z := query h t i j
    (u.1*z.value,u.2+z.cost+1)

theorem ranges (h : ℕ) (t : SegmentTree.Tree α) (ok : Valid h t) (r : Ranges) :
    (evaluate h t r).1 = (collect (values t) r).prod ∧
    (evaluate h t r).2 ≤ r.length * (2*h+1) := by
  induction r with
  | nil => simp [evaluate,collect]
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨x,y⟩ := query_spec h t ok i j
    simp only [evaluate,collect,List.prod_append,ih.1,x,List.length_cons]
    rw [Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def solve (h : ℕ) (t : SegmentTree.Tree α) (endPt : ℕ) :=
  evaluate h t (pieces a root endPt)

theorem path_product {h i l : ℕ} {xs : List α} {t : SegmentTree.Tree α}
    (ok : Valid h t) (route : Route a (values t) root i l xs) :
    (solve a root h t i).1 = xs.prod ∧
    (pieces a root i).length ≤ Nat.log 2 (a.count root + 1) ∧
    (solve a root h t i).2 ≤ Nat.log 2 (a.count root + 1) * (2*h+1) := by
  have eq := extract a _ _ route
  obtain ⟨p,b⟩ := ranges h t ok (pieces a root i)
  rw [eq.1] at p
  obtain ⟨u,w⟩ := Heavy.bound (layout a _ _ route).2.2.2
  have len : (pieces a root i).length ≤ Nat.log 2 (a.count root + 1) := by
    rw [eq.2]
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ (by omega)).trans w
  exact ⟨p,len,b.trans (Nat.mul_le_mul_right _ len)⟩

theorem two_sides {h i j l r : ℕ} {xs ys : List α} {t : SegmentTree.Tree α}
    (ok : Valid h t) (left : Route a (values t) root i l xs)
    (right : Route a (values t) root j r ys) :
    (solve a root h t i).2 + (solve a root h t j).2 ≤
      2 * Nat.log 2 (a.count root + 1) * (2*h+1) := by
  have x := (path_product a root ok left).2.2
  have y := (path_product a root ok right).2.2
  rw [mul_assoc]; omega

end AlgorithmAnalysis.ChainQueries
