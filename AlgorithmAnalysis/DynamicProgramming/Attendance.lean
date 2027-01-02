module
public import AlgorithmAnalysis.Sequences.Frequency
public import AlgorithmAnalysis.DynamicProgramming.Rooms

/-! Closed arrivals and open departures. Merge the two sorted streams
with departures first on ties. The count tracks endpoint comparisons. -/
@[expose] public section
namespace AlgorithmAnalysis.Attendance
open Measured AlgorithmAnalysis.Ordering
inductive Event | compare

def scan : List ℕ → List ℕ → Measured Event ℕ
  | [],_ => .pure 0
  | x::xs,[] => .pure (xs.length+1)
  | x::xs,y::ys =>
    if x < y then
      let z := scan xs (y::ys)
      ⟨z.value+1,z.cost+1⟩
    else
      let z := scan (x::xs) ys
      ⟨z.value-1,z.cost+1⟩
termination_by xs ys => xs.length + ys.length

def seen (xs : List ℕ) (t : ℕ) := (xs.filter fun x => decide (x ≤ t)).length

theorem seen_cons (x : ℕ) (xs : List ℕ) (t : ℕ) :
    seen (x::xs) t = seen xs t + if x ≤ t then 1 else 0 := by
  by_cases h : x ≤ t <;> simp [seen,h]

theorem before {xs : List ℕ} {t : ℕ} (h : ∀ x ∈ xs, t < x) : seen xs t = 0 := by
  have e : (xs.filter fun x => decide (x ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [not_le_of_gt (h x hx)]
  simp [seen,e]

structure Peak (xs ys : List ℕ) (v : ℕ) : Prop where
  bound : ∀ t, seen xs t ≤ seen ys t + v
  exact : 0 < v → ∃ t, seen xs t = seen ys t + v

private theorem le_sum (xs : List ℕ) (x : ℕ) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem scan_spec (xs ys : List ℕ) (sx : xs.Pairwise (· ≤ ·)) (sy : ys.Pairwise (· ≤ ·)) :
    Peak xs ys (scan xs ys).value ∧ (scan xs ys).cost ≤ xs.length + ys.length - 1 := by
  match xs,ys with
  | [],ys =>
    simp only [scan,Measured.pure]
    exact ⟨⟨by simp [seen],by omega⟩,Nat.zero_le _⟩
  | x::xs,[] =>
    simp only [scan,Measured.pure]
    refine ⟨⟨fun t => ?_,fun _ => ⟨(x::xs).sum,?_⟩⟩,Nat.zero_le _⟩
    · simpa [seen] using (List.length_filter_le (fun v => decide (v ≤ t)) (x::xs))
    · have h : ∀ v ∈ x::xs, v ≤ (x::xs).sum := le_sum _
      unfold seen
      rw [List.filter_eq_self.mpr (fun v hv => decide_eq_true (h v hv))]
      simp
  | x::xs,y::ys =>
    obtain ⟨ax,tx⟩ := List.pairwise_cons.mp sx
    obtain ⟨ay,ty⟩ := List.pairwise_cons.mp sy
    rw [scan]
    split
    next lt =>
      obtain ⟨p,c⟩ := scan_spec xs (y::ys) tx sy
      refine ⟨⟨fun t => ?_,fun _ => ?_⟩,by simp only [List.length_cons] at c ⊢; omega⟩
      · have := p.bound t
        rw [seen_cons]
        dsimp only
        split <;> omega
      · by_cases pos : 0 < (scan xs (y::ys)).value
        · obtain ⟨t,e⟩ := p.exact pos
          have le : x ≤ t := by
            by_contra bad
            have z : seen xs t = 0 := before (fun v hv => by have := ax v hv; omega)
            omega
          exact ⟨t,by rw [seen_cons,ite_eq_left le,e]; rfl⟩
        · have z : seen (y::ys) x = 0 := before (by
            intro v hv
            rcases List.mem_cons.mp hv with rfl|m
            · exact lt
            · exact lt.trans_le (ay v m))
          have := p.bound x
          refine ⟨x,?_⟩
          rw [seen_cons,ite_eq_left le_rfl]
          dsimp only
          omega
    next ge =>
      obtain ⟨p,c⟩ := scan_spec (x::xs) ys sx ty
      refine ⟨⟨fun t => ?_,fun pos => ?_⟩,by simp only [List.length_cons] at c ⊢; omega⟩
      · have := p.bound t
        rw [seen_cons y]
        dsimp only
        split
        · omega
        next h =>
          have z : seen (x::xs) t = 0 := before (fun v hv => by
            rcases List.mem_cons.mp hv with rfl|m
            · omega
            · have := ax v m; omega)
          omega
      · dsimp only at pos ⊢
        obtain ⟨t,e⟩ := p.exact (by omega)
        have le : y ≤ t := by
          by_contra bad
          have z : seen (x::xs) t = 0 := before (fun v hv => by
            rcases List.mem_cons.mp hv with rfl|m
            · omega
            · have := ax v m; omega)
          omega
        exact ⟨t,by rw [seen_cons y,ite_eq_left le]; omega⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp


variable {α : Type} (start finish : α → ℕ)

theorem events (jobs : List α) (ok : ∀ j ∈ jobs, start j ≤ finish j) (t : ℕ) :
    seen (jobs.map start) t = seen (jobs.map finish) t + Rooms.depth start finish jobs t := by
  induction jobs with
  | nil => simp [seen,Rooms.depth]
  | cons j js ih =>
    have h := ok j (by simp)
    specialize ih (fun v hv => ok v (by simp [hv]))
    rw [List.map_cons,List.map_cons,seen_cons,seen_cons,ih]
    unfold Rooms.depth
    rw [List.filter_cons]
    simp only [Rooms.active,decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

def solve (jobs : List α) :=
  scan (mergeSort (jobs.map start)).value (mergeSort (jobs.map finish)).value

theorem solve_spec (jobs : List α) (ok : ∀ j ∈ jobs, start j ≤ finish j) :
    let z := solve start finish jobs
    (∀ t, Rooms.depth start finish jobs t ≤ z.value) ∧
    (∃ t, Rooms.depth start finish jobs t = z.value) ∧
    z.cost ≤ 2*jobs.length-1 ∧
    (mergeSort (jobs.map start)).cost + (mergeSort (jobs.map finish)).cost ≤
      2 * Frequency.sortBudget jobs.length := by
  obtain ⟨px,sx⟩ := (mergeSort_spec (jobs.map start)).2
  obtain ⟨py,sy⟩ := (mergeSort_spec (jobs.map finish)).2
  obtain ⟨peak,c⟩ := scan_spec _ _ sx sy
  have e (t : ℕ) : seen (mergeSort (jobs.map start)).value t =
      seen (mergeSort (jobs.map finish)).value t + Rooms.depth start finish jobs t := by
    unfold seen
    rw [(px.filter _).length_eq,(py.filter _).length_eq]
    exact events start finish jobs ok t
  have bound (t : ℕ) := (Nat.le_of_add_le_add_left ((e t).symm.le.trans (peak.bound t)))
  refine ⟨bound,?_,?_,?_⟩
  · by_cases pos : 0 < (solve start finish jobs).value
    · obtain ⟨t,h⟩ := peak.exact pos
      exact ⟨t,Nat.add_left_cancel ((e t).symm.trans h)⟩
    · have h : Rooms.depth start finish jobs 0 ≤ (solve start finish jobs).value := bound 0
      exact ⟨0,by omega⟩
  · rw [px.length_eq,py.length_eq,List.length_map,List.length_map,← Nat.two_mul] at c
    exact c
  · have x := mergeSort_comparisons (jobs.map start)
    have y := mergeSort_comparisons (jobs.map finish)
    simp only [List.length_map] at x y
    unfold Frequency.sortBudget
    omega

theorem room_count (jobs : List α) (ok : ∀ j ∈ jobs, start j < finish j) :
    (solve start finish jobs).value = (Rooms.schedule start finish jobs).value.length := by
  obtain ⟨v,⟨t,ht⟩,_⟩ := (Rooms.schedule_spec start finish jobs ok).2
  obtain ⟨upper,⟨u,hu⟩,_⟩ := solve_spec start finish jobs (fun j h => (ok j h).le)
  exact le_antisymm (hu.symm.le.trans (Rooms.depth_bound _ _ v u)) (ht.symm.le.trans (upper t))

def times (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => a::times (a+1) n

theorem times_spec (a n : ℕ) :
    (times a n).length = n ∧ (times a n).Pairwise (· ≤ ·) ∧ ∀ v ∈ times a n, a ≤ v := by
  induction n generalizing a with
  | zero => simp [times]
  | succ n ih =>
    obtain ⟨l,s,h⟩ := ih (a+1)
    simp only [times,List.length_cons,l,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨trivial,⟨fun v hv => (Nat.le_succ _).trans (h v hv),s⟩,le_rfl,
      fun v hv => (Nat.le_succ _).trans (h v hv)⟩

theorem sharp (a n : ℕ) :
    (scan (times a n) (times (a+1) n)).cost = 2*n-1 := by
  cases n with
  | zero => simp [times,scan,Measured.pure]
  | succ n =>
    induction n generalizing a with
    | zero => simp [times,scan,Measured.pure]
    | succ n ih =>
      have cons (v j : ℕ) : times v (j+1) = v::times (v+1) j := rfl
      rw [cons a (n+1),cons (a+1) (n+1),scan,ite_eq_left (Nat.lt_succ_self _)]
      dsimp only
      rw [cons (a+1) n,scan,ite_eq_right (Nat.lt_irrefl _)]
      have h := ih (a+1)
      rw [cons (a+1) n] at h
      dsimp only
      omega

theorem solve_sharp (a n : ℕ) :
    (times a n).length = n ∧ (solve id Nat.succ (times a n)).cost = 2*n-1 := by
  have next (i k : ℕ) : (times i k).map Nat.succ = times (i+1) k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp [times,ih]
  have same (i : ℕ) : (mergeSort (times i n)).value = times i n := by
    obtain ⟨perm,order⟩ := (mergeSort_spec (times i n)).2
    exact perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) order (times_spec i n).2.1
  refine ⟨(times_spec a n).1,?_⟩
  rw [solve,List.map_id,next,same,same,sharp]

end AlgorithmAnalysis.Attendance
