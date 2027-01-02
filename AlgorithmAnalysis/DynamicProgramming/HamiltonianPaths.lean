module
public import AlgorithmAnalysis.DynamicProgramming.MaskTable
public import Mathlib.Data.Fin.SuccPred

/-!
# Hamiltonian path counts with parallel arcs

The initial vertex is outside the mask. A permutation of the others
contributes the product of successive edge multiplicities if it ends at
the requested destination. The empty continuation contributes one
exactly at the destination.
-/
@[expose] public section
namespace AlgorithmAnalysis.HamiltonianPaths
open MaskTable Finset
variable {n : ℕ}

abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Arcs (n : ℕ) := Vertex n → Vertex n → ℕ
abbrev Row (n : ℕ) := Vertex n → ℕ

def weight (a : Arcs n) (goal : Vertex n) : Vertex n → List (Vertex n) → ℕ
  | x,[] => if x = goal then 1 else 0
  | x,y::ys => a x y * weight a goal y ys

def row (a : Arcs n) (start goal : Vertex n) : Rule Minimize.Trial n (Row n) := fun s prev =>
  if s = ∅ then .pure (fun x => if x = goal then 1 else 0) else
    Measured.tabulate fun x => collect s fun i =>
      let y := start.succAbove i
      a x y * prev i y

def count (a : Arcs n) (start goal : Vertex n) :=
  (solve (fun _ => 0) (row a start goal)).map (· start)

def total (a : Arcs n) (start goal : Vertex n) (s : Mask n) (x : Vertex n) :=
  ∑ ys ∈ orders s, weight a goal x (ys.map start.succAbove)

theorem row_spec (a : Arcs n) (start goal : Vertex n) (s : Mask n) (prev : Fin n → Row n)
    (ih : ∀ i ∈ s, prev i = total a start goal (s.erase i)) :
    (row a start goal s prev).value = total a start goal s ∧
    (row a start goal s prev).cost = (n+1)*s.card := by
  by_cases empty : s = ∅
  · subst s
    simp [row,Measured.pure,total,weight,funext_iff]
  rw [row,ite_eq_right empty,Measured.tabulate_value,Measured.tabulate_cost]
  constructor
  · funext x
    rw [(collect_spec _ _).1,total,split_orders s empty]
    apply sum_congr rfl
    intro i mem
    simp only [ih i mem,total,mul_sum,List.map_cons,weight]
  · simp only [fun f => (collect_spec s f).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

private theorem remaining_order (start : Vertex n) (xs : List (Vertex n)) (h : start ∉ xs) :
    ∃ ys : List (Fin n), ys.map start.succAbove = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    have ⟨ne,tail⟩ : start ≠ x ∧ start ∉ xs := by simpa using h
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
    obtain ⟨ys,rfl⟩ := ih tail
    exact ⟨i::ys,rfl⟩

theorem orders_image (start : Vertex n) :
    (orders univ).image (List.map start.succAbove) = orders (univ.erase start) := by
  ext xs
  rw [mem_image,mem_orders]
  constructor
  · rintro ⟨ys,h,rfl⟩
    obtain ⟨d,all⟩ := mem_orders.mp h
    refine ⟨d.map Fin.succAbove_right_injective,?_⟩
    ext x
    simp only [List.mem_toFinset,List.mem_map,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact Fin.succAbove_ne _ _
    · intro ne
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨i,List.mem_toFinset.mp (by rw [all]; exact mem_univ _),rfl⟩
  · rintro ⟨d,all⟩
    have miss : start ∉ xs := by
      intro m
      exact notMem_erase _ _ (all ▸ List.mem_toFinset.mpr m)
    obtain ⟨ys,rfl⟩ := remaining_order start xs miss
    refine ⟨ys,mem_orders.mpr ⟨d.of_map _,?_⟩,rfl⟩
    ext i
    have mem : start.succAbove i ∈ (ys.map start.succAbove).toFinset := by
      rw [all]
      exact mem_erase.mpr ⟨Fin.succAbove_ne _ _,mem_univ _⟩
    obtain ⟨j,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rw [← Fin.succAbove_right_injective e]
    simp [m]

theorem count_spec (a : Arcs n) (start goal : Vertex n) :
    (count a start goal).value = ∑ xs ∈ orders (univ.erase start), weight a goal start xs ∧
    (count a start goal).cost = (n+1)*(n*2^(n-1)) := by
  obtain ⟨eq,cost⟩ := solve_spec (fun _ => 0) (row a start goal) (n+1)
    (fun s p => p = total a start goal s) (row_spec a start goal)
  refine ⟨?_,cost⟩
  rw [count,Measured.map,eq,total,← orders_image,
    sum_image (List.map_injective_iff.mpr Fin.succAbove_right_injective).injOn]

theorem routes {start : Vertex n} {xs : List (Vertex n)} :
    xs ∈ orders (univ.erase start) ↔ (start::xs).Perm (List.finRange (n+1)) := by
  rw [← all_orders,cons_order]
  simp

end AlgorithmAnalysis.HamiltonianPaths
