module
public import AlgorithmAnalysis.DataStructures.LiChao
import Mathlib.Algebra.Order.Ring.Int

/-! Query depth at a fixed number of insertions. An input made of copies
of any one line simultaneously maximizes construction visits and the cost
of a query at the left endpoint of the domain. -/

@[expose] public section
namespace AlgorithmAnalysis.LiChao

theorem query_nodes (a x c : ℤ) (h : ℕ) (t : Tree) :
    (query a x c h t).cost ≤ nodes t := by
  induction h generalizing a t with
  | zero => cases t <;> simp [query,nodes,Measured.pure]
  | succ h ih =>
    cases t with
    | empty => exact le_rfl
    | node f l r =>
      simp only [query,nodes]
      split
      · have := ih a l
        omega
      · have := ih (a+2^h) r
        omega

theorem query_bound (a x c : ℤ) (h : ℕ) (fs : List Line) :
    (query a x c h (build a h fs).value).cost ≤ min fs.length (h+1) :=
  le_min ((query_nodes _ _ _ _ _).trans (build_bound _ _ _).2) (query_cost _ _ _ _ _)

theorem query_fixed (a c : ℤ) (f : Line) (h n : ℕ) :
    (query a a c h (build a h (List.replicate n f)).value).cost = min n (h+1) := by
  rw [sharp]
  dsimp only
  induction h generalizing n with
  | zero => cases n <;> simp [spine,query,Measured.pure]
  | succ h ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have pos : (0 : ℤ) < 2^h := pow_pos (by decide) _
      simp only [spine,query,ite_eq_left (show a < a+2^h by omega),ih]
      omega

end AlgorithmAnalysis.LiChao
