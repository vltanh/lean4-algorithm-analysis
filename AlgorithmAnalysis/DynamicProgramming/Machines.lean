module
public import AlgorithmAnalysis.DynamicProgramming.MachineScan

/-!
# Interval scheduling on identical machines

Schedule a maximum-cardinality submultiset of the given jobs on at most
`k` machines. Each output row lists the bookings of one used machine in
chronological order. Positive durations and half-open intervals allow an
arrival exactly at a previous departure.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines
open List Fenwick
variable {α : Type} (start finish : α → ℕ)

structure BestSchedule (k : ℕ) (xs : List α) (rows : Rooms.Schedule α) : Prop where
  chosen : rows.flatten <+~ xs
  feasible : ∀ r ∈ rows, Scheduling.Feasible start finish r
  machines : rows.length ≤ k
  most : ∀ ys, ys <+~ xs → Fits start finish k ys → ys.length ≤ rows.flatten.length

def onSorted (k : ℕ) (xs : List α) : Joint Event (Rooms.Schedule α) :=
  let v := Frequency.vector (xs.map finish)
  (Joint.atEvent .addition (initialTree xs.length k)).bind fun tree =>
  (scan start v 0 tree xs).map Program.rows

theorem onSorted_spec (k : ℕ) (xs : List α) (pos : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise (fun x y => finish x ≤ finish y)) :
    let z := onSorted start finish k xs
    BestSchedule start finish k xs z.value ∧
    z.cost .compare ≤ xs.length * Nat.clog 2 (xs.length+1) ∧
    z.cost .cell ≤ xs.length * (4 * bits (xs.length+1)) ∧
    z.cost .addition + RankCarry.pop (xs.length+1) = xs.length+1 ∧
    z.cost .link = z.value.flatten.length := by
  let v := Frequency.vector (xs.map finish)
  have mono : Monotone v.get := Frequency.vector_mono (List.pairwise_map.mpr order)
  have align : Aligned finish v 0 xs := by
    simp [Aligned,v,Frequency.vector_list]
  obtain ⟨init,cost,slots⟩ := initialTree_spec xs.length k
  have index : LiveRanks.Holds (initialTree xs.length k).value
      ((xs.map finish).length+1) (replicate k 0) := by rwa [List.length_map]
  obtain ⟨⟨ys,plan,shape,links⟩,tests,cells,adds⟩ :=
    scan_spec start finish mono pos align index slots
  rw [List.map_replicate,release] at plan
  obtain ⟨sub,_,upper⟩ := plan.optimal pos order
  obtain ⟨⟨perm,legal⟩,size⟩ := shape.output
  simp only [onSorted,Joint.bind,Joint.map,Joint.atEvent,Pi.add_apply,Pi.single_apply,
    reduceCtorEq,↓reduceIte,Nat.zero_add]
  refine ⟨⟨perm.subperm.trans sub,legal,size,fun ws incl ok =>
    (upper ws incl ok).trans_eq perm.length_eq.symm⟩,?_,?_,?_,links.trans perm.length_eq.symm⟩
  · simpa only [List.length_map] using tests
  · simpa only [List.length_map] using cells
  · simpa only [v,adds,Nat.add_zero] using cost

def solve (k : ℕ) (xs : List α) : Joint Event (Rooms.Schedule α) :=
  (Joint.atEvent .compare (ordered finish xs)).bind (onSorted start finish k)

theorem solve_spec (k : ℕ) (xs : List α) (pos : ∀ x ∈ xs, start x < finish x) :
    let z := solve start finish k xs
    BestSchedule start finish k xs z.value ∧
    z.cost .compare ≤ Frequency.sortBudget xs.length + xs.length * Nat.clog 2 (xs.length+1) ∧
    z.cost .cell ≤ xs.length * (4 * bits (xs.length+1)) ∧
    z.cost .addition + RankCarry.pop (xs.length+1) = xs.length+1 ∧
    z.cost .link = z.value.flatten.length := by
  obtain ⟨perm,order,bill⟩ := ordered_spec finish xs
  obtain ⟨ok,tests,cells,adds,links⟩ := onSorted_spec start finish k _
    (fun x m => pos x (perm.subset m)) order
  rw [perm.length_eq] at tests cells adds
  simp only [solve,Joint.bind,Joint.atEvent,Pi.add_apply,Pi.single_apply,
    reduceCtorEq,↓reduceIte,Nat.zero_add]
  exact ⟨⟨ok.chosen.trans perm.subperm,ok.feasible,ok.machines,fun ys sub =>
    ok.most ys (sub.trans perm.symm.subperm)⟩,Nat.add_le_add bill tests,cells,adds,links⟩

theorem all_iff (k : ℕ) (xs : List α) (pos : ∀ x ∈ xs, start x < finish x) :
    (solve start finish k xs).value.flatten.length = xs.length ↔
      ∀ t, Rooms.depth start finish xs t ≤ k := by
  have v := (solve_spec start finish k xs pos).1
  constructor
  · intro len t
    exact (Rooms.depth_bound _ _ ⟨v.chosen.perm_of_length_le len.ge,v.feasible⟩ t).trans v.machines
  · intro h
    obtain ⟨ok,⟨t,e⟩,_⟩ := (Rooms.schedule_spec start finish xs pos).2
    exact le_antisymm v.chosen.length_le
      (v.most xs (Subperm.refl _) ⟨_,ok,e.symm.le.trans (h t)⟩)

end AlgorithmAnalysis.Machines
