module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Root-to-descendant paths in largest-child heavy-light decomposition.
The path records subtree sizes and a sibling witness for each light edge. -/

@[expose] public section
namespace AlgorithmAnalysis.Heavy

/-- Each step records actual sizes along a root path. A light child
has a distinct sibling at least as large, including ties. -/
inductive Path : ℕ → ℕ → ℕ → Prop
  | stop (n : ℕ) (h : 0 < n) : Path n n 0
  | heavy {p c d l} (small : c < p) (tail : Path c d l) : Path p d l
  | light {p c d l} (sibling : ℕ) (big : c ≤ sibling) (room : 1+c+sibling ≤ p)
      (tail : Path c d l) : Path p d (l+1)

theorem bound {n d l : ℕ} (path : Path n d l) :
    0 < d ∧ 2^l * (d+1) ≤ n+1 := by
  induction path with
  | stop _ pos => exact ⟨pos,by simp⟩
  | heavy _ _ ih => exact ⟨ih.1,by omega⟩
  | light _ _ _ _ ih =>
    rw [pow_succ,mul_comm _ 2,mul_assoc]
    exact ⟨ih.1,by omega⟩

theorem sharp (l : ℕ) : Path (2^(l+1)-1) 1 l := by
  induction l with
  | zero => exact .stop 1 (by decide)
  | succ l ih =>
    refine .light (2^(l+1)-1) le_rfl ?_ ih
    rw [pow_succ 2 (l+1)]
    have := Nat.two_pow_pos (l+1)
    omega

/-- Price chain queries on the two sides of a path separately.
The common ancestor can occur in both fragments. -/
theorem query {n d e l r k : ℕ} (a : Path n d l) (b : Path n e r)
    (size : n+1 < 2^(k+1)) (cost : ℕ) (work : cost ≤ (l+r+2)*(2*k)) :
    cost ≤ 4*k*k := by
  have lt {x j} (p : Path n x j) : j+1 ≤ k := by
    obtain ⟨h,q⟩ := bound p
    by_contra no
    have h' : 2^(k+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ 2 j] at h'
    exact (Nat.not_le.mpr size)
      (h'.trans ((Nat.mul_le_mul_left _ (show 2 ≤ x+1 by omega)).trans q))
  calc
    _ ≤ _ := work
    _ ≤ (2*k)*(2*k) := Nat.mul_le_mul_right _ (by have := lt a; have := lt b; omega)
    _ = _ := by ring


inductive Tree
  | leaf
  | fork (l r : Tree)

def size : Tree → ℕ
  | .leaf => 1
  | .fork l r => 1 + size l + size r

theorem positive (t : Tree) : 0 < size t := by
  cases t <;> simp [size]

/-- A Boolean directs the descent. Ties favor the left child.
Directions past a leaf are ignored. -/
def lightCount : Tree → List Bool → ℕ
  | .fork l r,false::ds =>
    if size r ≤ size l then lightCount l ds else lightCount l ds + 1
  | .fork l r,true::ds =>
    if size r ≤ size l then lightCount r ds + 1 else lightCount r ds
  | _,_ => 0

theorem path (t : Tree) (ds : List Bool) : ∃ d, Path (size t) d (lightCount t ds) := by
  induction t generalizing ds with
  | leaf => exact ⟨_,.stop _ (positive .leaf)⟩
  | fork l r a b =>
    cases ds with
    | nil => exact ⟨_,.stop _ (positive (.fork l r))⟩
    | cons x ds =>
      obtain ⟨i,u⟩ := a ds
      obtain ⟨j,v⟩ := b ds
      cases x <;> simp only [size,lightCount] <;> split
      · exact ⟨i,.heavy (by omega) u⟩
      · exact ⟨i,.light (size r) (by omega) (by omega) u⟩
      · exact ⟨j,.light (size l) (by omega) (by omega) v⟩
      · exact ⟨j,.heavy (by omega) v⟩

theorem chain_count (t : Tree) (ds : List Bool) :
    2^(lightCount t ds + 1) ≤ size t + 1 := by
  obtain ⟨_,p⟩ := path t ds
  obtain ⟨q,h⟩ := bound p
  rw [pow_succ]
  exact (Nat.mul_le_mul_left _ (by omega)).trans h

end AlgorithmAnalysis.Heavy
