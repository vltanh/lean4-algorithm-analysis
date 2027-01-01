module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Sort

/-! One machine. Jobs have nonnegative processing times and arbitrary
signed deadlines. The bound on maximum lateness may itself be negative. -/

@[expose] public section
namespace AlgorithmAnalysis.DueDates

structure Job where
  duration : ℕ
  due : ℤ

def meets (limit : ℤ) (time : ℕ) : List Job → Prop
  | [] => True
  | j::js => (↑(time + j.duration) : ℤ) ≤ j.due + limit ∧
    meets limit (time + j.duration) js

def demand (d : ℤ) (js : List Job) :=
  (js.map (fun j => if j.due ≤ d then j.duration else 0)).sum

def feasible (limit : ℤ) (time : ℕ) (js : List Job) :=
  ∀ j ∈ js, (↑(time + demand j.due js) : ℤ) ≤ j.due + limit

theorem necessary (limit : ℤ) (time : ℕ) (js : List Job) (h : meets limit time js)
    (d : ℤ) (existsJob : ∃ j ∈ js, j.due ≤ d) :
    (↑(time + demand d js) : ℤ) ≤ d + limit := by
  induction js generalizing time with
  | nil => simp at existsJob
  | cons j js ih =>
    obtain ⟨a,b⟩ := h
    by_cases e : ∃ k ∈ js, k.due ≤ d
    · have bound := ih _ b e
      simp only [demand,List.map_cons,List.sum_cons] at *
      split <;> omega
    · have eq : demand d js = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        exact ite_eq_right (fun hd => e ⟨k,hk,hd⟩)
      obtain ⟨k,hk,hd⟩ := existsJob
      rcases List.mem_cons.mp hk with rfl|hk
      · simp only [demand,List.map_cons,List.sum_cons] at *
        rw [eq,ite_eq_left hd]
        omega
      · exact False.elim (e ⟨k,hk,hd⟩)

theorem sufficient (limit : ℤ) (time : ℕ) (js : List Job)
    (order : js.Pairwise (fun i j => i.due ≤ j.due)) (ok : feasible limit time js) :
    meets limit time js := by
  induction js generalizing time with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp order
    constructor
    · have h := ok j List.mem_cons_self
      simp [demand] at h
      omega
    · apply ih _ b
      intro k hk
      have h := ok k (List.mem_cons_of_mem _ hk)
      simp [demand,a k hk,add_assoc] at h ⊢
      exact h

def schedule (js : List Job) := js.mergeSort (fun i j => decide (i.due ≤ j.due))

theorem optimal (js : List Job) :
    (schedule js).Perm js ∧ ∀ alt, List.Perm alt js → ∀ limit,
      meets limit 0 alt → meets limit 0 (schedule js) := by
  have p : (schedule js).Perm js := List.mergeSort_perm _ _
  refine ⟨p,?_⟩
  intro alt perm limit h
  apply sufficient
  · have ord := List.pairwise_mergeSort (le := fun i j : Job => decide (i.due ≤ j.due))
      (by simp; intros; omega) (by simp; intros; omega) js
    simpa [schedule] using ord
  · intro j hj
    have e := p.trans perm.symm
    have b := necessary limit 0 alt h j.due ⟨j,e.subset hj,le_rfl⟩
    unfold demand
    rw [(e.map _).sum_eq]
    exact b

end AlgorithmAnalysis.DueDates
