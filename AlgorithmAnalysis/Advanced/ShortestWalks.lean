module
public import AlgorithmAnalysis.Advanced.WalkBudget

/-!
# The k shortest walks

Enumerating a source ticket and extending every shorter walk once
preserves parallel edge occurrences. Positive lengths bound the number
of edges at any fixed cost threshold. The heap algorithm matches the
truncated counts of this enumeration at every threshold.
-/
@[expose] public section
namespace AlgorithmAnalysis.WalkQueue
open Finset Measured
variable {V : Type}

def Positive (g : Rows V) := ∀ x y w, (y,w) ∈ g x → 0 < w

/-- One ticket per walk of at most j edges, including the empty walk. -/
def enumerate (g : Rows V) (s : V) : ℕ → List (Ticket V)
  | 0 => [offer s 0]
  | j+1 => offer s 0 :: (enumerate g s j).flatMap (emit g)

theorem enumerate_paths {g : Rows V} {s : V} (j : ℕ) (a : Ticket V)
    (m : a ∈ enumerate g s j) : feasible g s a := by
  induction j generalizing a with
  | zero => rw [enumerate,List.mem_singleton] at m; subst a; exact .start
  | succ j ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact .start
    obtain ⟨b,h,l⟩ := List.mem_flatMap.mp e
    exact (emit_spec (ih _ h) l).1

theorem Walk.enumerated {g : Rows V} {s x : V} {d : ℕ} (w : Walk g s x d)
    (pos : Positive g) (j : ℕ) (cap : d ≤ j) : offer x d ∈ enumerate g s j := by
  induction w generalizing j with
  | start => cases j <;> exact List.mem_cons_self
  | @step x y d w r m ih =>
    have := pos _ _ _ m
    cases j with
    | zero => omega
    | succ j =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨_,ih _ (by omega : d ≤ j),List.mem_map.mpr ⟨_,m,rfl⟩⟩)

variable [LinearOrder V]

def incoming (u v : V) (b : ℕ) (xs : List (Ticket V)) (e : V × ℕ) :=
  if e.1 = v ∧ e.2 ≤ b then below u (b-e.2) xs else 0

theorem incoming_cons (u v : V) (b : ℕ) (xs : List (Ticket V)) (a : Ticket V)
    (row : List (V × ℕ)) :
    (row.map (incoming u v b (a::xs))).sum =
      (row.map (incoming u v b xs)).sum +
        if dst a=u then below v b (row.map fun e => offer e.1 (price a+e.2)) else 0 := by
  induction row with
  | nil => simp [below]
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.map_cons,below_cons]
    simp only [incoming,below_cons,dst,price,offer,ofLex_toLex]
    split_ifs <;> first | omega | grind

theorem cap_add {k a b c d : ℕ} (h : min k a = min k c) (j : min k b = min k d) :
    min k (a+b) = min k (c+d) := by omega

theorem cap_list {α : Type} {k : ℕ} (xs : List α) (a b : α → ℕ)
    (h : ∀ i ∈ xs, min k (a i) = min k (b i)) :
    min k (xs.map a).sum = min k (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact cap_add (h x List.mem_cons_self) (ih (fun i e => h _ (List.mem_cons_of_mem _ e)))

theorem cap_sum {α : Type} [DecidableEq α] {k : ℕ} (xs : Finset α) (a b : α → ℕ)
    (h : ∀ i, min k (a i) = min k (b i)) :
    min k (∑ i ∈ xs, a i) = min k (∑ i ∈ xs, b i) := by
  induction xs using Finset.induction_on with
  | empty => simp
  | insert i s m ih =>
    rw [sum_insert m,sum_insert m]
    exact cap_add (h i) ih

variable [Fintype V] {g : Rows V} {s : V} {k : ℕ} {xs : List (Ticket V)}

theorem emission (g : Rows V) (v : V) (b : ℕ) (xs : List (Ticket V)) :
    below v b (xs.flatMap (emit g)) =
      ∑ u, ((g u).map (incoming u v b xs)).sum := by
  induction xs with
  | nil =>
    have h (u : V) : incoming u v b [] = fun _ => 0 := by
      funext e
      simp [incoming,below]
    simp [h,below]
  | cons a xs ih =>
    rw [List.flatMap_cons,below_append,ih]
    simp only [incoming_cons,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    rw [Nat.add_comm]
    rfl

theorem cap_emission (pos : Positive g) (v : V) (b : ℕ) {ys : List (Ticket V)}
    (h : ∀ u d, d < b → min k (below u d xs) = min k (below u d ys)) :
    min k (below v b (xs.flatMap (emit g))) = min k (below v b (ys.flatMap (emit g))) := by
  rw [emission,emission]
  refine cap_sum _ _ _ (fun u => cap_list _ _ _ (fun e m => ?_))
  unfold incoming
  split
  · exact h _ _ (by have := pos _ _ _ m; omega)
  · rfl

theorem Complete.count (h : Complete g s k xs) (pos : Positive g)
    (j : ℕ) (v : V) (b : ℕ) (cap : b ≤ j) :
    below v b xs = min k (below v b (enumerate g s j)) := by
  induction j generalizing v b with
  | zero =>
    rw [h.balance,enumerate,below_cons,below_cons]
    exact cap_add (cap_emission (xs := xs) (ys := []) pos v b (by intros; omega)) rfl
  | succ j ih =>
    rw [h.balance,enumerate,below_cons,below_cons]
    refine cap_add (cap_emission pos _ _ (fun u d hd => ?_)) rfl
    rw [min_eq_right ((below_le u d xs).trans (h.quota u))]
    exact ih u d (by omega)

def costs (v : V) (xs : List (Ticket V)) :=
  ((xs.filter (fun a => decide (dst a=v))).map price).reverse

def shortest (g : Rows V) (s v : V) (k : ℕ) := (solve g s k).map (costs v)

theorem shortest_spec (pos : Positive g) (s v : V) (k : ℕ) :
    (shortest g s v k).Ensures (bound k (edges g)) fun ds =>
      ds.Pairwise (· ≤ ·) ∧ ds.length ≤ k ∧ ∀ j b, b ≤ j →
        ds.countP (fun d => decide (d ≤ b)) = min k (below v b (enumerate g s j)) := by
  obtain ⟨c,h⟩ := solve_spec g s k
  refine ⟨c,?_,?_,fun j b hi => ?_⟩
  · exact List.Pairwise.reverse (List.pairwise_map.mpr (h.ordered.filter _))
  · simpa only [shortest,Measured.map,costs,List.length_reverse,List.length_map,
      hits,List.countP_eq_length_filter] using h.quota v
  · rw [← h.count pos j v b hi]
    simp [shortest,Measured.map,costs,List.countP_map,List.countP_filter,below,Function.comp_def,
      Bool.and_comm]

end AlgorithmAnalysis.WalkQueue
