module
public import Mathlib.Data.Nat.Log
public import AlgorithmAnalysis.Graphs.Forests.Kruskal

@[expose] public section
namespace AlgorithmAnalysis.Forest
open Finset
variable {n m : ℕ} {G : EdgeArray n m}

theorem sorted_sum (G : EdgeArray n m) (f : ℤ → ℤ) (mono : Monotone f)
    (l r : List (Fin m)) (a : l.Pairwise (fun i j => G.w i ≤ G.w j))
    (b : r.Pairwise (fun i j => G.w i ≤ G.w j)) (e : l.length = r.length)
    (h : ∀ z, heavy G z l ≤ heavy G z r) :
    (l.map (f ∘ G.w)).sum ≤ (r.map (f ∘ G.w)).sum := by
  induction l generalizing r with
  | nil => rw [List.length_eq_zero_iff.mp e.symm]
  | cons x l ih =>
    cases r with
    | nil => simp at e
    | cons y r =>
      obtain ⟨xl,al⟩ := List.pairwise_cons.mp a
      obtain ⟨yr,br⟩ := List.pairwise_cons.mp b
      simp only [List.length_cons,Nat.succ.injEq] at e
      have all (u : Fin m) (t : List (Fin m)) (p : ∀ i ∈ t, G.w u ≤ G.w i)
          (z : ℤ) (q : z < G.w u) : heavy G z t = t.length := by
        unfold heavy
        rw [List.filter_eq_self.mpr (fun i k => decide_eq_true (q.trans_le (p i k)))]
      have xy : G.w x ≤ G.w y := by
        by_contra! q
        have w := h (G.w y)
        have eq := all _ _ xl _ q
        unfold heavy at eq
        simp [heavy,q] at w
        have := List.length_filter_le (fun i => decide (G.w y < G.w i)) r
        omega
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      apply add_le_add (mono xy)
      apply ih _ al br e
      intro z
      by_cases k : z < G.w y
      · rw [all _ _ yr _ k,← e]
        exact List.length_filter_le _ _
      · have p := not_lt.mpr (xy.trans (not_lt.mp k))
        simpa [heavy,List.filter_cons,k,p] using h z

def total (G : EdgeArray n m) (f : ℤ → ℤ) (l : List (Fin m)) := (l.map (f ∘ G.w)).sum
theorem optimal (G : EdgeArray n m) {r : List (Fin m)} (h : Spanning G r)
    (f : ℤ → ℤ) (mono : Monotone f) : total G f (kruskal G) ≤ total G f r := by
  obtain ⟨⟨s,t⟩,u⟩ := minimum G
  have k {a b} (w : Spans G b) : rank (scan G b id).1 ≤ rank (scan G a id).1 :=
    rank_le ((scan_spec G a id).2.2.2.2 _ (fun _ _ e => congrArg (scan G b id).1 e)
      (fun i _ => w i (List.mem_finRange i)))
  have e := le_antisymm (k (a := r) s) (k h.1)
  have len : (kruskal G).length = r.length := by rw [e] at t; have := h.2; omega
  let cmp := fun i j => decide (G.w i ≤ G.w j)
  have ord (l : List (Fin m)) : (l.mergeSort cmp).Pairwise (fun i j => G.w i ≤ G.w j) := by
    apply List.Pairwise.imp (fun h => of_decide_eq_true h)
    exact List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  have p := List.mergeSort_perm (kruskal G) cmp
  have q := List.mergeSort_perm r cmp
  unfold total
  rw [← (p.map _).sum_eq,← (q.map _).sum_eq]
  apply sorted_sum _ _ mono _ _ (ord _) (ord _) (by rw [p.length_eq,q.length_eq,len])
  intro z
  unfold heavy
  rw [(p.filter _).length_eq,(q.filter _).length_eq]
  exact u r h.1 z

/-- All components nominate their lightest outgoing edge simultaneously.
Merges within a round suppress edges that have already become redundant. -/
def boruvka (G : EdgeArray n m) : List (Fin m) := Id.run do
  let mut f : Lab n := id
  let mut out := []
  for _ in [:Nat.log 2 n + 1] do
    let mut best : Fin n → Option (Fin m) := fun _ => none
    for i in List.finRange m do
      let a := f (G.x i)
      let b := f (G.y i)
      if a != b then
        for x in [a,b] do
          if (best x).elim true (fun j => decide (G.w i < G.w j)) then
            best := Function.update best x (some i)
    let picks := (List.finRange n).filterMap best
    if picks.isEmpty then break
    let r := scan G picks f
    out := r.2 ++ out
    f := r.1
  return out

instance (G : EdgeArray n m) (r : List (Fin m)) : Decidable (Spanning G r) := by
  unfold Spanning Spans Covers; infer_instance

def solve (G : EdgeArray n m) :
    {r : List (Fin m) // Spanning G r ∧ ∀ q, Spanning G q → total G id r ≤ total G id q} :=
  let b := boruvka G
  if h : Spanning G b ∧ total G id b = total G id (kruskal G) then
    ⟨b,h.1,fun _ w => h.2.le.trans (optimal G w id monotone_id)⟩
  else
    ⟨kruskal G,(minimum G).1,fun _ w => optimal G w id monotone_id⟩
end AlgorithmAnalysis.Forest
