module
public import AlgorithmAnalysis.Core.History
public import AlgorithmAnalysis.Graphs.Traversal.Bucket

/-!
# Tables on topologically numbered vertices

The incoming adjacency list at vertex `k` contains indices in `Fin k`. Every
predecessor therefore has a computed entry. Each table charges a visit to
each vertex and a read per incoming list entry. These charges exclude the
local combination rule, including arithmetic on large counts.
-/

@[expose] public section
namespace AlgorithmAnalysis.Topological
open Measured Finset

abbrev Incoming := (k : ℕ) → List (Fin k)
inductive Visit where | vertex | arc

/-- Read a finite table of predecessor lists in topological order. -/
def fromRows {n : ℕ} (parents : Bucket.Row n)
    (earlier : ∀ v u, u ∈ parents v → u.val < v.val) : Incoming := fun k =>
  if h : k < n then
    (parents ⟨k,h⟩).attach.map fun u => ⟨u.val.val, earlier _ _ u.property⟩
  else []

theorem fromRows_spec {n : ℕ} (parents : Bucket.Row n)
    (earlier : ∀ v u, u ∈ parents v → u.val < v.val) (i : Fin n) :
    ((fromRows parents earlier) i.val).map Fin.val = (parents i).map Fin.val := by
  simp [fromRows, i.isLt, List.map_map, Function.comp_def]

variable (g : Incoming) {α : Type}

def edges (n : ℕ) := ∑ k ∈ range n, (g k).length

def evaluate (rule : ℕ → List α → α) (n : ℕ) : Measured Visit (Vector α n) :=
  fill (fun k v => ⟨rule k ((g k).map v.get), 1 + (g k).length⟩) n

/-- It suffices to prove the local recurrence against any intended specification. -/
theorem evaluate_spec (rule : ℕ → List α → α) (answer : ℕ → α)
    (eq : ∀ k, rule k ((g k).map fun j => answer j.val) = answer k) (n : ℕ) :
    (evaluate g rule n).cost = n + edges g n ∧
    ∀ i : Fin n, (evaluate g rule n).value[i.val] = answer i.val := by
  let step (k : ℕ) (v : Vector α k) : Measured Visit α :=
    ⟨rule k ((g k).map v.get), 1 + (g k).length⟩
  have localStep (k : ℕ) (v : Vector α k) (h : Entries (fun i x => x = answer i) v) :
      (step k v).cost = 1 + (g k).length ∧ (step k v).value = answer k := by
    have same : v.get = fun j => answer j.val := funext fun j => h j.val j.isLt
    exact ⟨rfl, by simp [step, same, eq]⟩
  obtain ⟨cost,valid⟩ := fill_exact step (fun i x => x = answer i) _ localStep n
  exact ⟨by simpa [evaluate, step, edges, sum_add_distrib] using cost, fun i => valid _ _⟩

/-- A route lists the predecessors in reverse order, omitting the destination. -/
inductive Route (s : ℕ) : ℕ → List ℕ → Prop
  | origin : Route s s []
  | step {k : ℕ} {j : Fin k} {tail : List ℕ} (edge : j ∈ g k)
      (path : Route s j.val tail) : Route s k (j.val :: tail)

/-- A specification by enumeration. The counting algorithm stores only numbers. -/
def routes (s k : ℕ) : List (List ℕ) :=
  (if k = s then [[]] else []) ++
    (g k).flatMap fun j => (routes s j.val).map (j.val :: ·)
termination_by k
decreasing_by exact j.isLt

theorem mem_routes (s k : ℕ) (xs : List ℕ) :
    xs ∈ routes g s k ↔ Route g s k xs := by
  rw [routes, List.mem_append]
  constructor
  · rintro (h | h)
    · split at h
      · rename_i e
        subst k
        obtain rfl := List.mem_singleton.mp h
        exact .origin
      · contradiction
    obtain ⟨j,edge,sub⟩ := List.mem_flatMap.mp h
    obtain ⟨tail,path,rfl⟩ := List.mem_map.mp sub
    exact .step edge ((mem_routes s _ _).mp path)
  · intro path
    cases path with
    | origin => simp
    | @step k j tail edge h =>
      exact .inr (List.mem_flatMap.mpr ⟨j,edge,List.mem_map.mpr
        ⟨tail,(mem_routes s _ _).mpr h,rfl⟩⟩)
termination_by k
decreasing_by all_goals omega

theorem routes_nodup (simple : ∀ k, (g k).Nodup) (s k : ℕ) :
    (routes g s k).Nodup := by
  rw [routes, List.nodup_append]
  refine ⟨by split <;> simp, List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro j _
    exact (routes_nodup simple s j.val).map (by intro a b h; exact (List.cons.inj h).2)
  · apply (simple k).imp
    intro i j ne z a b
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨v,_,eq⟩ := List.mem_map.mp b
    exact ne (Fin.ext (List.cons.inj eq).1.symm)
  · intro x hx y hy
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨tail,_,rfl⟩ := List.mem_map.mp h
    split at hx <;> simp_all
termination_by k
decreasing_by exact Fin.isLt _

def count (s n : ℕ) : Measured Visit (Vector ℕ n) :=
  evaluate g (fun k ns => (if k = s then 1 else 0) + ns.sum) n

theorem count_spec (s n : ℕ) :
    (count g s n).cost = n + edges g n ∧
    ∀ i : Fin n, (count g s n).value[i.val] = (routes g s i.val).length := by
  unfold count
  apply evaluate_spec (answer := fun k => (routes g s k).length)
  intro k
  rw [routes, List.length_append, List.length_flatMap]
  simp
  split <;> rfl

variable (duration : ℕ → ℕ)

/-- Lengths of dependency chains ending at each job, including that job's duration. -/
inductive Chain : ℕ → ℕ → Prop
  | single (k : ℕ) : Chain k (duration k)
  | append {k : ℕ} {j : Fin k} {t : ℕ} (edge : j ∈ g k) (earlier : Chain j.val t) :
      Chain k (t + duration k)

def Feasible {n : ℕ} (finish : Vector ℕ n) :=
  ∀ i : Fin n, duration i.val ≤ finish[i.val] ∧
    ∀ j ∈ g i.val, finish[j.val]'(j.isLt.trans i.isLt) + duration i.val ≤ finish[i.val]

theorem chain_bound {n : ℕ} {finish : Vector ℕ n} (ok : Feasible g duration finish)
    {k t : ℕ} (chain : Chain g duration k t) (hk : k < n) : t ≤ finish[k] := by
  induction chain with
  | single k => exact (ok ⟨k,hk⟩).1
  | @append k j t arc _ ih =>
    exact (Nat.add_le_add_right (ih (j.isLt.trans hk)) _).trans ((ok ⟨k,hk⟩).2 j arc)

def endTime (k : ℕ) : ℕ :=
  (((g k).map fun j => endTime j.val).max?).getD 0 + duration k
termination_by k
decreasing_by exact j.isLt

theorem attained (k : ℕ) : Chain g duration k (endTime g duration k) := by
  rw [endTime]
  cases e : ((g k).map fun j => endTime g duration j.val).max? with
  | none => simpa using (Chain.single k : Chain g duration k (duration k))
  | some t =>
    obtain ⟨j,edge,rfl⟩ := List.mem_map.mp (List.max?_mem e)
    exact .append edge (attained j.val)
termination_by k
decreasing_by exact Fin.isLt _

/-- Earliest completion times with unlimited parallelism and finish-to-start dependencies. -/
def criticalPath (n : ℕ) : Measured Visit (Vector ℕ n) :=
  evaluate g (fun k times => times.max?.getD 0 + duration k) n

theorem criticalPath_spec (n : ℕ) :
    let z := criticalPath g duration n
    z.cost = n + edges g n ∧ Feasible g duration z.value ∧
    (∀ i : Fin n, Chain g duration i.val z.value[i.val]) ∧
    ∀ other : Vector ℕ n, Feasible g duration other →
      ∀ i : Fin n, z.value[i.val] ≤ other[i.val] := by
  obtain ⟨cost,entry⟩ := evaluate_spec g
    (fun k times => times.max?.getD 0 + duration k) (endTime g duration)
    (fun k => (endTime.eq_1 g duration k).symm) n
  let z := criticalPath g duration n
  have e : ∀ i : Fin n, z.value[i.val] = endTime g duration i.val := entry
  have paths (i : Fin n) : Chain g duration i.val z.value[i.val] := e i ▸ attained g duration i.val
  refine ⟨cost,?_,paths,fun _ ok i => chain_bound g duration ok (paths i) i.isLt⟩
  intro i
  change duration i.val ≤ z.value[i.val] ∧ _
  constructor
  · rw [e i, endTime]
    omega
  intro j hj
  change z.value[j.val]'(j.isLt.trans i.isLt) + duration i.val ≤ z.value[i.val]
  have low := e ⟨j.val,j.isLt.trans i.isLt⟩
  change z.value[j.val]'(j.isLt.trans i.isLt) = endTime g duration j.val at low
  rw [low, e i, endTime.eq_1 g duration i.val]
  have mem : endTime g duration j.val ∈ (g i.val).map (fun k => endTime g duration k.val) :=
    List.mem_map.mpr ⟨j,hj,rfl⟩
  cases h : ((g i.val).map (fun k => endTime g duration k.val)).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at mem; contradiction
  | some v => exact Nat.add_le_add_right ((List.max?_eq_some_iff.mp h).2 _ mem) _

def makespan (n : ℕ) : Measured Visit ℕ :=
  (criticalPath g duration n).bind fun v => ⟨v.toList.max?.getD 0,n⟩

/-- A deadline is attainable exactly when it covers the computed makespan. -/
theorem makespan_spec (n : ℕ) :
    (makespan g duration n).cost = n + edges g n + n ∧
    ∀ deadline, (makespan g duration n).value ≤ deadline ↔
      ∃ v : Vector ℕ n, Feasible g duration v ∧ ∀ i : Fin n, v[i.val] ≤ deadline := by
  obtain ⟨cost,valid,_,least⟩ := criticalPath_spec g duration n
  let v := (criticalPath g duration n).value
  simp only [makespan, Measured.bind, cost]
  refine ⟨trivial, fun d => ?_⟩
  change v.toList.max?.getD 0 ≤ d ↔ _
  cases h : v.toList.max? with
  | none =>
    have e := List.max?_eq_none_iff.mp h
    have : n = 0 := by simpa using congrArg List.length e
    exact ⟨fun _ => ⟨_,valid, fun i => by have lt := i.isLt; omega⟩, fun _ => Nat.zero_le _⟩
  | some m =>
    obtain ⟨mem,upper⟩ := List.max?_eq_some_iff.mp h
    constructor
    · intro good
      exact ⟨_,valid, fun i => (upper _ (Vector.mem_toList_iff.mpr
        (Vector.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩))).trans good⟩
    · rintro ⟨w,ok,done⟩
      obtain ⟨k,hk,rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mem)
      exact (least w ok ⟨k,hk⟩).trans (done ⟨k,hk⟩)

end AlgorithmAnalysis.Topological
