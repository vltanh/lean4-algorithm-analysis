module
public import AlgorithmAnalysis.Sequences.Boundary

/-!
# Interval scheduling

The greedy algorithm reads jobs by finish time. The weighted algorithm
reads them by start time and tabulates optimal suffixes. A job may start
at the previous finish time. The sublist specifications retain the input
order even for tied keys and zero durations.

Charges count compatibility tests, binary-search probes and comparisons
of total rewards. Presorting, list access, arithmetic and storage are
outside these counts.
-/

@[expose] public section
namespace AlgorithmAnalysis.Scheduling
variable {α : Type} (start finish : α → ℕ)

def Feasible (xs : List α) := xs.Pairwise fun x y => finish x ≤ start y

inductive Test | compatible | reward

def greedy : ℕ → List α → Measured Test (List α)
  | _, [] => .pure []
  | t,x::xs =>
    (Measured.mk (decide (t ≤ start x)) 1).bind fun ok =>
      if ok then (greedy (finish x) xs).map (x::·) else greedy t xs

theorem greedy_from (xs : List α) (proper : ∀ x ∈ xs, start x ≤ finish x)
    (order : xs.Pairwise fun x y => finish x ≤ finish y) (t : ℕ) :
    let z := greedy start finish t xs
    z.cost = xs.length ∧ z.value.Sublist xs ∧ Feasible start finish z.value ∧
      (∀ x ∈ z.value, t ≤ start x) ∧
      ∀ ys, ys.Sublist xs → Feasible start finish ys → (∀ y ∈ ys, t ≤ start y) →
        ys.length ≤ z.value.length := by
  induction xs generalizing t with
  | nil => simp [greedy, Measured.pure, Feasible, List.sublist_nil]
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    have tail := ih (fun y hy => proper y (List.mem_cons_of_mem _ hy)) rest
    by_cases ok : t ≤ start x
    · obtain ⟨cost, sub, feasible, ready, best⟩ := tail (finish x)
      simp only [greedy, Measured.bind, Measured.map, decide_eq_true ok, ite_true]
      refine ⟨by rw [List.length_cons, cost, Nat.add_comm], sub.cons_cons x,
        List.pairwise_cons.mpr ⟨ready, feasible⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ok
        · exact (ok.trans (proper x List.mem_cons_self)).trans (ready _ hy)
      · rintro (_ | ⟨y, ys⟩) comp allowed _
        · exact Nat.zero_le _
        have xy : finish x ≤ finish y := by
          rcases List.mem_cons.mp (comp.subset List.mem_cons_self) with rfl | hy
          · exact le_rfl
          · exact first y hy
        obtain ⟨release, feasibleTail⟩ := List.pairwise_cons.mp allowed
        exact Nat.succ_le_succ (best ys comp.tail feasibleTail fun z hz =>
          xy.trans (release z hz))
    · obtain ⟨cost, sub, feasible, ready, best⟩ := tail t
      simp only [greedy, Measured.bind, decide_eq_false ok, Bool.false_eq_true, ite_false]
      refine ⟨by rw [List.length_cons, cost, Nat.add_comm], sub.cons x, feasible, ready, ?_⟩
      intro ys comp allowed available
      rcases List.sublist_cons_iff.mp comp with skip | ⟨zs, rfl, _⟩
      · exact best ys skip allowed available
      · exact False.elim (ok (available x List.mem_cons_self))

theorem greedy_spec (xs : List α) (proper : ∀ x ∈ xs, start x ≤ finish x)
    (order : xs.Pairwise fun x y => finish x ≤ finish y) :
    let z := greedy start finish 0 xs
    z.cost = xs.length ∧ z.value.Sublist xs ∧ Feasible start finish z.value ∧
      ∀ ys, ys.Sublist xs → Feasible start finish ys → ys.length ≤ z.value.length := by
  obtain ⟨cost, sub, feasible, _, best⟩ := greedy_from start finish xs proper order 0
  exact ⟨cost, sub, feasible, fun ys h f => best ys h f fun _ _ => Nat.zero_le _⟩

def after (xs : List α) (t i : ℕ) :=
  match xs[i]? with
  | none => true
  | some x => decide (t ≤ start x)

def next (xs : List α) (t : ℕ) := Boundary.binary (after start xs t) 0 xs.length

theorem after_mono (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y)
    (t : ℕ) : Monotone (after start xs t) := by
  intro i j le
  apply Bool.le_iff_imp.mpr
  intro yes
  by_cases hj : j < xs.length
  · rcases le.eq_or_lt with rfl | lt
    · exact yes
    have hi := lt.trans hj
    simp only [after, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      decide_eq_true_eq] at yes ⊢
    exact yes.trans (List.pairwise_iff_getElem.mp order i j hi hj lt)
  simp [after, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem next_cut (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y) (t : ℕ) :
    let z := next start xs t
    z.cost ≤ Nat.clog 2 (xs.length+1) ∧ z.value ≤ xs.length ∧
      xs.drop z.value = xs.filter (fun x => t ≤ start x) := by
  have mono := after_mono start xs order t
  let k := (next start xs t).value
  obtain ⟨cost, _, bound, before, atCut⟩ := Boundary.binary_spec mono 0 xs.length
  rw [Nat.zero_add] at bound atCut
  let p := fun x => decide (t ≤ start x)
  have no : (xs.take k).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    have small : i < xs.length := by omega
    have test := before i (Nat.zero_le _) (show i < k by omega)
    rw [List.getElem_take]
    simpa [p, after, List.getElem?_eq_getElem small] using test
  have yes : (xs.drop k).filter p = xs.drop k := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hi
    have small : k+i < xs.length := by omega
    have hit : after start xs t k = true := atCut (show k < xs.length by omega)
    have test := Bool.le_iff_imp.mp (mono (Nat.le_add_right k i)) hit
    rw [List.getElem_drop]
    simpa [p, after, List.getElem?_eq_getElem small] using test
  refine ⟨cost, bound, ?_⟩
  change xs.drop k = xs.filter p
  conv_rhs => rw [← List.take_append_drop k xs, List.filter_append, no, yes, List.nil_append]

theorem next_spec (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y) (t : ℕ) :
    let z := next start xs t
    z.cost ≤ Nat.clog 2 (xs.length+1) ∧
      xs.drop z.value = xs.filter (fun x => t ≤ start x) := by
  obtain ⟨cost, _, eq⟩ := next_cut start xs order t
  exact ⟨cost, eq⟩

variable (reward : α → ℕ)
abbrev Entry (α : Type) := ℕ × List α

def table : List α → Measured Test (List (Entry α))
  | [] => .pure [(0,[])]
  | x::xs =>
    (table xs).bind fun rows =>
      ((next start xs (finish x)).reprice Test 1).bind fun k =>
        let a := rows[k]?.getD (0,[])
        let b := rows.headD (0,[])
        let takeIt := (reward x + a.1,x :: a.2)
        (Measured.mk (decide (b.1 ≤ takeIt.1)) 1).map fun ok =>
          (if ok then takeIt else b) :: rows

def solve (xs : List α) := (table start finish reward xs).map (·.headD (0,[]))

def Optimal (xs : List α) (p : Entry α) :=
  p.2.Sublist xs ∧ Feasible start finish p.2 ∧ p.1 = (p.2.map reward).sum ∧
    ∀ ys, ys.Sublist xs → Feasible start finish ys → (ys.map reward).sum ≤ p.1

theorem optimal_cons (x : α) (xs : List α) (a b : Entry α)
    (take : Optimal start finish reward (xs.filter fun y => finish x ≤ start y) a)
    (skip : Optimal start finish reward xs b) :
    Optimal start finish reward (x :: xs)
      (if b.1 ≤ reward x + a.1 then (reward x + a.1, x :: a.2) else b) := by
  obtain ⟨subA, feasibleA, valueA, boundA⟩ := take
  obtain ⟨subB, feasibleB, valueB, boundB⟩ := skip
  have cap (ys : List α) (sub : ys.Sublist (x :: xs)) (good : Feasible start finish ys) :
      (ys.map reward).sum ≤ max b.1 (reward x + a.1) := by
    rcases List.sublist_cons_iff.mp sub with h | ⟨zs, rfl, h⟩
    · exact (boundB _ h good).trans (le_max_left _ _)
    obtain ⟨ready, rest⟩ := List.pairwise_cons.mp good
    have eligible := h.filter (fun y => decide (finish x ≤ start y))
    rw [List.filter_eq_self.mpr fun y hy => decide_eq_true (ready y hy)] at eligible
    rw [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left (boundA zs eligible rest) _).trans (le_max_right _ _)
  split
  · next le =>
    refine ⟨(subA.trans List.filter_sublist).cons_cons x,
      List.pairwise_cons.mpr ⟨?_, feasibleA⟩, ?_, ?_⟩
    · intro y hy
      exact of_decide_eq_true (List.mem_filter.mp (subA.subset hy)).2
    · simp [valueA]
    · simpa only [max_eq_right le] using cap
  · next gt =>
    refine ⟨subB.cons x, feasibleB, valueB, ?_⟩
    simpa only [max_eq_left (Nat.le_of_not_ge gt)] using cap

theorem head_entry (rows : List (Entry α)) :
    rows.headD (0,[]) = rows[0]?.getD (0,[]) := by cases rows <;> rfl

theorem table_spec (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y) :
    let z := table start finish reward xs
    z.value.length = xs.length + 1 ∧ z.cost ≤ xs.length * (1 + Nat.clog 2 xs.length) ∧
      ∀ i, i ≤ xs.length → Optimal start finish reward (xs.drop i) (z.value[i]?.getD (0,[])) := by
  induction xs with
  | nil =>
    simp [table, Measured.pure, Optimal, Feasible, List.sublist_nil]
  | cons x xs ih =>
    have sorted := (List.pairwise_cons.mp order).2
    obtain ⟨length, prev, opt⟩ := ih sorted
    obtain ⟨search, inRange, cutoff⟩ := next_cut start xs sorted (finish x)
    let z := table start finish reward xs
    let k := next start xs (finish x)
    let a := z.value[k.value]?.getD (0,[])
    let b := z.value.headD (0,[])
    let e := if b.1 ≤ reward x + a.1 then (reward x + a.1, x :: a.2) else b
    have take : Optimal start finish reward (xs.filter fun y => finish x ≤ start y) a := by
      rw [← cutoff]
      exact opt _ inRange
    have skip : Optimal start finish reward xs b := by
      unfold b
      rw [head_entry]
      exact opt 0 (Nat.zero_le _)
    have row : Optimal start finish reward (x :: xs) e :=
      optimal_cons start finish reward x xs a b take skip
    have eq : table start finish reward (x :: xs) =
        ⟨e :: z.value, z.cost + (k.cost+1)⟩ := by
      simp [table, Measured.bind, Measured.map, Measured.reprice, e, a, b, z, k]
    rw [eq]
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg Nat.succ length
    · change z.cost + (k.cost + 1) ≤ (xs.length+1) * (1 + Nat.clog 2 (xs.length+1))
      have raise := Nat.mul_le_mul_left xs.length
        (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.le_succ xs.length)) 1)
      change z.cost ≤ _ at prev
      change k.cost ≤ _ at search
      rw [Nat.succ_mul]
      exact Nat.add_le_add (prev.trans raise) (by rw [Nat.add_comm]; exact Nat.add_le_add_left search _)
    · rintro (_ | i) le
      · exact row
      · rw [List.drop_succ_cons, List.getElem?_cons_succ]
        exact opt i (Nat.le_of_succ_le_succ le)

theorem solve_spec (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y) :
    (solve start finish reward xs).Ensures (xs.length * (1 + Nat.clog 2 xs.length))
      (Optimal start finish reward xs) := by
  obtain ⟨_, cost, opt⟩ := table_spec start finish reward xs order
  refine ⟨cost, ?_⟩
  simp only [solve, Measured.map, head_entry]
  exact opt 0 (Nat.zero_le _)

section Positive

/-- A strictly increasing selection embeds as a sublist of any sorted
input containing its elements. Each match may use the first occurrence. -/
theorem strict_sublist (key : α → ℕ) {xs ys : List α}
    (sorted : xs.Pairwise fun x y => key x ≤ key y)
    (strict : ys.Pairwise fun x y => key x < key y)
    (sub : ys ⊆ xs) : ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.nil_sublist _
    | cons y ys => exact False.elim (List.not_mem_nil (sub List.mem_cons_self))
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    cases ys with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp strict
      by_cases same : y = x
      · subst y
        apply List.Sublist.cons_cons
        apply ih tail rest
        intro z hz
        have mem := sub (List.mem_cons_of_mem x hz)
        exact (List.mem_cons.mp mem).resolve_left
          (by rintro rfl; exact (first _ hz).false)
      · have hy := (List.mem_cons.mp (sub List.mem_cons_self)).resolve_left same
        apply List.Sublist.cons
        apply ih tail (List.pairwise_cons.mpr ⟨first, rest⟩)
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · have mem := sub (List.mem_cons_of_mem y hz)
          exact (List.mem_cons.mp mem).resolve_left
            (by rintro rfl; exact (first _ hz).not_ge (head y hy))

/-- With positive durations, any feasible arrangement of input jobs
has strictly increasing finish times. -/
theorem greedy_positive (xs : List α) (positive : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise fun x y => finish x ≤ finish y) :
    let z := greedy start finish 0 xs
    z.cost = xs.length ∧ z.value.Sublist xs ∧ Feasible start finish z.value ∧
      ∀ ys, ys ⊆ xs → Feasible start finish ys → ys.length ≤ z.value.length := by
  obtain ⟨cost, sub, usable, best⟩ := greedy_spec start finish xs
    (fun x hx => (positive x hx).le) order
  refine ⟨cost, sub, usable, ?_⟩
  intro ys inside ok
  refine best ys (strict_sublist finish order ?_ inside) ok
  exact List.Pairwise.imp_of_mem (fun _ hy le => le.trans_lt (positive _ (inside hy))) ok

/-- With positive durations, the weighted optimum dominates even
competitors allowed to rearrange the input jobs. -/
theorem solve_positive (xs : List α) (positive : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise fun x y => start x ≤ start y) :
    let p := (solve start finish reward xs).value
    p.2.Sublist xs ∧ Feasible start finish p.2 ∧ p.1 = (p.2.map reward).sum ∧
      ∀ ys, ys ⊆ xs → Feasible start finish ys → (ys.map reward).sum ≤ p.1 := by
  obtain ⟨sub, usable, total, best⟩ := (solve_spec start finish reward xs order).2
  refine ⟨sub, usable, total, ?_⟩
  intro ys inside ok
  refine best ys (strict_sublist start order ?_ inside) ok
  exact List.Pairwise.imp_of_mem (fun hx _ le => (positive _ (inside hx)).trans_le le) ok

end Positive

/-- Binary-search costs in input order. A row probes the suffix
following its own job. -/
def probes : List α → List ℕ
  | [] => []
  | x :: xs => (next start xs (finish x)).cost :: probes xs

theorem table_cost (xs : List α) :
    (table start finish reward xs).cost = xs.length + (probes start finish xs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [table, Measured.bind, Measured.map, Measured.reprice, probes, List.length_cons,
      List.sum_cons, ih, Nat.one_mul]
    omega

def probeBudget (n : ℕ) := ((List.range n).map fun i => Nat.clog 2 (i+1)).sum

theorem probeBudget_succ (n : ℕ) :
    probeBudget (n+1) = probeBudget n + Nat.clog 2 (n+1) := by
  simp [probeBudget, List.range_succ]

theorem solve_budget (xs : List α) (order : xs.Pairwise fun x y => start x ≤ start y) :
    (solve start finish reward xs).cost ≤ xs.length + probeBudget xs.length := by
  change (table start finish reward xs).cost ≤ _
  rw [table_cost]
  apply Nat.add_le_add_left
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have sorted := (List.pairwise_cons.mp order).2
    rw [probes, List.sum_cons, List.length_cons, probeBudget_succ, Nat.add_comm]
    exact Nat.add_le_add (ih sorted) (next_spec start xs sorted _).1

/-- Tests outside the search interval cannot affect the worst case
in which every job is incompatible. -/
theorem binary_missed (p : ℕ → Bool) (s n : ℕ)
    (miss : ∀ i, s ≤ i → i < s+n → p i = false) :
    Boundary.binary p s n = Boundary.binary (fun _ => false) s n := by
  rw [← Boundary.binaryTree_run, ← Boundary.binaryTree_run]
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [Boundary.binaryTree]; rfl
    | succ n =>
      have rest := ih (n-n/2) (by omega) (s+n/2+1)
        (fun i lo hi => miss i (by omega) (by omega))
      rw [Boundary.binaryTree]
      simp only [Boundary.Tree.run, Measured.bind, miss (s+n/2) (by omega) (by omega),
        Bool.false_eq_true, ite_false, rest]

/-- Identical positive-duration jobs force the rightmost cutoff on
every suffix. This attains the sum of the separate probe budgets. -/
theorem solve_sharp (x : α) (positive : start x < finish x) (n : ℕ) :
    (solve start finish reward (List.replicate n x)).cost = n + probeBudget n := by
  change (table start finish reward _).cost = _
  rw [table_cost, List.length_replicate]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    have miss (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+n) :
        after start (List.replicate n x) (finish x) i = false := by
      simp [after, show i < n by omega, positive]
    rw [List.replicate_succ, probes, List.sum_cons, ih, probeBudget_succ,
      next, List.length_replicate, binary_missed _ _ _ miss, Boundary.sharp, Nat.add_comm]

end AlgorithmAnalysis.Scheduling
