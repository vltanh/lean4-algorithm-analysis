module
public import AlgorithmAnalysis.DynamicProgramming.Grundy
public import AlgorithmAnalysis.Graphs.Paths.Topological

/-! Evaluate an impartial game in reverse topological order.
Position k has a list of options strictly below k. -/
@[expose] public section
namespace AlgorithmAnalysis.GameTable
open Topological Grundy Finset Measured

variable (g : Incoming)

def moves (i : ℕ) := (g i).map Fin.val

theorem earlier {i j : ℕ} (m : j ∈ moves g i) : j < i := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  exact k.isLt

def label (i : ℕ) : ℕ :=
  (mex ((g i).map fun k => label k.val)).value
termination_by i
decreasing_by exact k.isLt

theorem labels : Values (fun i j => j ∈ moves g i) (label g) := by
  apply from_mex (moves g)
  intro i
  rw [label]
  simp [moves,Function.comp_def]

theorem losing (lost : ℕ → Prop)
    (rule : ∀ i, lost i ↔ ∀ j, j ∈ moves g i → ¬lost j) (i : ℕ) :
    lost i ↔ label g i = 0 :=
  outcome (labels g) (Subrelation.wf (fun m => earlier g m) Nat.lt_wfRel.wf) lost rule i

def row (k : ℕ) (v : Vector ℕ k) :=
  mex ((g k).map v.get)
def table (n : ℕ) := fill (row g) n

theorem table_spec (n : ℕ) :
    let z := table g n
    Entries (fun i x => x = label g i) z.value ∧
      z.cost = n + ∑ i ∈ range n, label g i ∧ z.cost ≤ n + edges g n := by
  have localStep (k : ℕ) (v : Vector ℕ k) (e : Entries (fun i x => x = label g i) v) :
      (row g k v).cost = 1+label g k ∧ (row g k v).value = label g k := by
    have eq : v.get = fun i => label g i.val := funext fun i => e _ i.isLt
    have h := (mex_spec ((g k).map v.get)).2.2.1
    unfold row
    rw [h,eq,label.eq_1 g k,Nat.add_comm]
    exact ⟨rfl,rfl⟩
  obtain ⟨cost,entries⟩ := fill_exact (row g) (fun i x => x = label g i)
    (fun i => 1+label g i) localStep n
  have val : (table g n).cost = n + ∑ i ∈ range n, label g i := by
    simpa [table,sum_add_distrib] using cost
  refine ⟨entries,val,val.trans_le (Nat.add_le_add_left ?_ _)⟩
  apply sum_le_sum
  intro i _
  rw [label.eq_1 g i]
  obtain ⟨_,_,c,b⟩ := mex_spec ((g i).map fun k => label g k.val)
  rw [List.length_map] at b
  omega

/-- The complete descending DAG realizes every possible label bound. -/
def full : Incoming := List.finRange

theorem full_label (i : ℕ) : label full i = i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [label]
    have eq : (full i).map (fun k => label full k.val) = List.range i := by
      have e : (fun k : Fin i => label full k.val) = Fin.val := funext fun k => ih _ k.isLt
      rw [e]; simp [full]
    rw [eq]
    have c := (mex_spec (List.range i)).2.2.1
    rw [mex_sharp] at c
    omega

theorem sharp (n : ℕ) : (table full n).cost = n + edges full n := by
  rw [(table_spec full n).2.1]
  simp [edges,full_label,show ∀ i, (full i).length = i by intro i; simp [full]]

end AlgorithmAnalysis.GameTable
