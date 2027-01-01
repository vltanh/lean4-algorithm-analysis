module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring

/-! Gonzalez farthest-first. Each new center triggers one cached sweep
over the clients. Ties and the first center are arbitrary. -/

@[expose] public section
namespace AlgorithmAnalysis.Centers
open Finset
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℕ
inductive Distance

variable (d : Fin n → Fin n → ℕ) (start : Fin n)

noncomputable def farthest (r : Row n) :=
  (exists_max_image univ r ⟨start,mem_univ _⟩).choose

theorem far (r : Row n) (i : Fin n) : r i ≤ r (farthest start r) :=
  (exists_max_image univ r ⟨start,mem_univ _⟩).choose_spec.2 i (mem_univ _)

/-- k is the number of additional centers after the initial choice. -/
noncomputable def run : ℕ → Measured Distance (List (Fin n) × Row n)
  | 0 => (Measured.materialize Distance (fun i => d i start)).map (fun r => ([start],r))
  | k+1 =>
    let p := run k
    let a := farthest start p.value.2
    let t := Measured.materialize Distance (fun i => min (p.value.2 i) (d i a))
    ⟨(a :: p.value.1,t.value),p.cost+t.cost⟩

structure Valid (k : ℕ) (l : List (Fin n)) (r : Row n) : Prop where
  count : l.length = k+1
  witness : ∀ i, ∃ a ∈ l, d i a = r i
  nearest : ∀ i a, a ∈ l → r i ≤ d i a
  separation : ∀ i, l.Pairwise (fun a b => r i ≤ d a b)

theorem run_spec (k : ℕ) :
    let p := run d start k
    p.cost = (k+1)*n ∧ Valid d k p.value.1 p.value.2 := by
  induction k with
  | zero =>
    simp only [run,Measured.materialize_exact,Measured.map]
    exact ⟨by simp,rfl,fun i => ⟨_,List.mem_cons_self,by simp⟩,
      by simp,fun _ => List.pairwise_singleton _ _⟩
  | succ k ih =>
    obtain ⟨cost,valid⟩ := ih
    simp only [run,Measured.materialize_exact, cost, Nat.succ_mul]
    refine ⟨trivial,?_,?_,?_,?_⟩
    · simp [valid.count]
    · intro i
      rw [cache_at]
      obtain ⟨a,h,e⟩ := valid.witness i
      rcases min_choice ((run d start k).value.2 i) (d i (farthest start (run d start k).value.2)) with p | p
      · exact ⟨_,List.mem_cons_of_mem _ h,e.trans p.symm⟩
      · exact ⟨_,List.mem_cons_self,p.symm⟩
    · intro i a h
      rw [cache_at]
      rcases List.mem_cons.mp h with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (valid.nearest _ _ h)
    · intro i
      simp only [cache_at]
      refine List.pairwise_cons.mpr ⟨?_,(valid.separation i).imp (fun h => (min_le_left _ _).trans h)⟩
      intro a h
      exact (min_le_left _ _).trans ((far start _ i).trans (valid.nearest _ a h))

theorem approximation (symm : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) (k radius : ℕ)
    (centers : Fin (k+1) → Fin n) (cover : ∀ i, ∃ j, d i (centers j) ≤ radius) (x : Fin n) :
    ∃ a ∈ (run d start k).value.1, d x a ≤ 2*radius := by
  have h := (run_spec d start k).2
  obtain ⟨a,ha,e⟩ := h.witness x
  refine ⟨a,ha,?_⟩
  rw [e]
  by_contra bad
  choose f hf using cover
  have sep : (x::(run d start k).value.1).Pairwise (fun i j => 2*radius < d i j) := by
    exact List.pairwise_cons.mpr ⟨fun j hj => (lt_of_not_ge bad).trans_le (h.nearest _ _ hj),
      (h.separation x).imp (fun p => (lt_of_not_ge bad).trans_le p)⟩
  have nd : ((x::(run d start k).value.1).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply sep.imp
    intro i j gap eq
    have b := tri i j (centers (f i))
    have u := hf i
    rw [eq] at b u
    rw [symm (centers (f j)) j] at b
    have := hf j
    omega
  have b := nd.length_le_card
  rw [List.length_map,List.length_cons,h.count,Fintype.card_fin] at b
  omega

end AlgorithmAnalysis.Centers
