module
public import Mathlib.Algebra.Order.Monoid.WithTop
public import AlgorithmAnalysis.Graphs.Traversal.Metrics
public import AlgorithmAnalysis.Graphs.Traversal.Postorder
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Graphs.Traversal.Cost
public import Mathlib.Tactic.DeriveFintype

/-!
# Shortest directed routes from reverse breadth-first search

Following a decreasing label chooses the first eligible outgoing neighbor
at each step. The counters record queue operations and entries inspected
while reconstructing the route. They exclude transpose construction.
-/

@[expose] public section
namespace AlgorithmAnalysis.Routes
open Bucket Search Bounds Postorder
variable {n : ℕ}
inductive Work | queue | inspect
  deriving DecidableEq, Fintype

def pick (d : Fin n → WithTop ℕ) (k : ℕ) : List (Fin n) → Measured Work (Option (Fin n))
  | [] => .pure none
  | x::l => (Measured.mk (decide (d x = k)) 1).bind fun ok =>
      if ok then .pure (some x) else pick d k l

def follow (a : Row n) (d : Fin n → WithTop ℕ) :
    ℕ → Fin n → Measured Work (Option (List (Fin n)))
  | 0, x => .pure (some [x])
  | k+1, x => (pick d k (a x)).bind fun next =>
      match next with
      | none => .pure none
      | some y => (follow a d k y).map (Option.map (x::·))

def fromLabels (a : Row n) (s : Fin n) (d : Fin n → WithTop ℕ) :=
  match (show Option ℕ from d s) with
  | none => Measured.pure none
  | some k => follow a d k s

def shortest (a : Row n) (s t : Fin n) :=
  (Joint.atEvent Work.queue (traverse ⟨fun _ => [],transpose a⟩ [t])).bind fun d =>
    Joint.atEvent Work.inspect (fromLabels a s (fun x => d[x]))

def Shortest (a : Row n) (s t : Fin n) (l : List (Fin n)) :=
  l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup ∧
  l.IsChain (fun x y => y ∈ a x) ∧ distance a s t = ↑(l.length - 1)

section
variable {a : Row n} {s t x y : Fin n} {k : ℕ}

theorem transpose_hops : Hops (transpose a) x y k ↔ Hops a y x k := by
  constructor
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih =>
      rw [Nat.add_comm]
      simp [transpose] at e
      exact (Hops.step .root e).append ih
  · intro p
    induction p with
    | root => exact .root
    | @step u v j _ e ih =>
      rw [Nat.add_comm]
      have edge : u ∈ transpose a v := by simpa [transpose] using e
      exact (Hops.step .root edge).append ih

theorem transpose_distance (a : Row n) (s t : Fin n) :
    distance (transpose a) t s = distance a s t := by
  apply le_antisymm
  · by_cases h : distance a s t = ⊤
    · simp [h]
    obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← eq]
    exact distance_le_iff.mpr ⟨k, le_rfl, transpose_hops.mpr (distance_attained eq.symm)⟩
  · by_cases h : distance (transpose a) t s = ⊤
    · simp [h]
    obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← eq]
    exact distance_le_iff.mpr ⟨k, le_rfl, transpose_hops.mp (distance_attained eq.symm)⟩

theorem tail_distance (h : distance a x t = ↑(k+1)) (edge : y ∈ a x)
    (tail : Hops a y t k) : distance a y t = ↑k := by
  have bound : distance a y t ≤ ↑k := distance_le_iff.mpr ⟨k, le_rfl, tail⟩
  obtain ⟨j, eq, le⟩ := WithTop.le_coe_iff.mp bound
  change j ≤ k at le
  have alt : Hops a x t (j+1) := by
    rw [Nat.add_comm]
    exact (Hops.step .root edge).append (distance_attained eq)
  have upper : distance a x t ≤ ↑(j+1) := distance_le_iff.mpr ⟨_, le_rfl, alt⟩
  rw [h] at upper
  have down : k+1 ≤ j+1 := WithTop.coe_le_coe.mp upper
  rwa [show j = k by omega] at eq

theorem next_exists (h : distance a x t = ↑(k+1)) :
    ∃ y ∈ a x, distance a y t = ↑k := by
  have p := transpose_hops.mpr (distance_attained h)
  cases p with
  | step q edge =>
    simp [transpose] at edge
    exact ⟨_, edge, tail_distance h edge (transpose_hops.mp q)⟩

theorem pick_spec (d : Fin n → WithTop ℕ) (l : List (Fin n))
    (ok : ∃ y ∈ l, d y = ↑k) :
    ∃ y ∈ l, d y = ↑k ∧ (pick d k l).value = some y ∧ (pick d k l).cost ≤ l.length ∧
      (l.Pairwise (· ≤ ·) → ∀ z ∈ l, d z = ↑k → y ≤ z) := by
  induction l with
  | nil => simp at ok
  | cons x l ih =>
    by_cases hit : d x = ↑k
    · refine ⟨x, List.mem_cons_self, hit, ?_, ?_, ?_⟩
      · simp [pick, Measured.bind, Measured.pure, hit]
      · simp [pick, Measured.bind, Measured.pure, hit]
      · intro order z hz _
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp order).1 z hz
    · have rest : ∃ y ∈ l, d y = ↑k := by
        obtain ⟨y, hy, eq⟩ := ok
        exact ⟨y, (List.mem_cons.mp hy).resolve_left (by rintro rfl; contradiction), eq⟩
      obtain ⟨y, hy, eq, out, cost, least⟩ := ih rest
      refine ⟨y, List.mem_cons_of_mem _ hy, eq, ?_, ?_, ?_⟩
      · simp [pick, Measured.bind, hit, out]
      · simp [pick, Measured.bind, hit]
        omega
      · intro order z hz matchZ
        rcases List.mem_cons.mp hz with rfl | hz
        · contradiction
        · exact least (List.pairwise_cons.mp order).2 z hz matchZ

theorem follow_spec (a : Row n) (t : Fin n) (d : Fin n → WithTop ℕ)
    (ok : ∀ x, d x = distance a x t) (label : d s = ↑k) :
    ∃ l, (follow a d k s).value = some l ∧ Shortest a s t l ∧ l.length = k+1 ∧
      (∀ x ∈ l, d x ≤ ↑k) ∧ (follow a d k s).cost ≤ (l.map fun x => (a x).length).sum := by
  induction k generalizing s with
  | zero =>
    have dist := (ok s).symm.trans label
    have eq : s = t := by cases distance_attained dist; rfl
    subst t
    exact ⟨[s], rfl, ⟨rfl, rfl, by simp, List.isChain_singleton _, dist⟩, rfl,
      by simpa using label.le, Nat.zero_le _⟩
  | succ k ih =>
    have dist := (ok s).symm.trans label
    obtain ⟨y, edge, eq, picked, scanned, _⟩ := pick_spec d (a s) (k := k)
      (by simpa only [ok] using next_exists dist)
    obtain ⟨l, out, ⟨head, last, nd, path, _⟩, len, low, cost⟩ := ih eq
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp head
    have fresh : s ∉ y :: ys := by
      intro mem
      have small := low s mem
      rw [label] at small
      exact (Nat.not_succ_le_self k) (WithTop.coe_le_coe.mp small)
    refine ⟨s :: y :: ys, ?_, ⟨rfl, ?_, List.nodup_cons.mpr ⟨fresh, nd⟩,
      List.isChain_cons_cons.mpr ⟨edge, path⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp [follow, Measured.bind, Measured.map, picked, out]
    · rwa [List.getLast?_cons_cons]
    · rwa [List.length_cons, len, Nat.add_sub_cancel]
    · rw [List.length_cons, len]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact label.le
      · exact (low x hx).trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))
    · rw [follow]
      simp only [Measured.bind, Measured.map, picked, List.map_cons, List.sum_cons] at cost ⊢
      exact Nat.add_le_add scanned cost

end

theorem labels_spec (a : Row n) (s t : Fin n) (d : Fin n → WithTop ℕ)
    (ok : ∀ x, d x = distance a x t) :
    (fromLabels a s d).Ensures (∑ x, (a x).length) (fun r =>
      (∀ l, r = some l → Shortest a s t l) ∧ (r = none ↔ ¬ Path a s t)) := by
  by_cases top : d s = ⊤
  · have fail : ¬ Path a s t := fun path =>
      distance_finite_iff.mpr path ((ok s).symm.trans top)
    have empty : fromLabels a s d = Measured.pure none := by
      unfold fromLabels
      rw [top]
    simp [empty, Measured.Ensures, Measured.pure, fail]
  obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp top
  have path := distance_finite_iff.mp (show distance a s t ≠ ⊤ by rwa [← ok])
  have start : fromLabels a s d = follow a d k s := by
    unfold fromLabels
    rw [← eq]
  obtain ⟨l, found, answer, _, _, cost⟩ := follow_spec a t d ok eq.symm
  rw [← List.sum_toFinset _ answer.2.2.1] at cost
  rw [start]
  refine ⟨cost.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)), ?_⟩
  simp [found, answer, path]

theorem shortest_spec (a : Row n) (s t : Fin n) :
    let z := shortest a s t
    z.cost .queue ≤ 1 + 2 * Bucket.arcs ⟨fun _ => [],transpose a⟩ ∧
    z.cost .inspect ≤ (∑ x, (a x).length) ∧
    (∀ l, z.value = some l → Shortest a s t l) ∧ (z.value = none ↔ ¬ Path a s t) := by
  let g : Net n := ⟨fun _ => [], transpose a⟩
  let q := traverse g [t]
  let d : Fin n → WithTop ℕ := fun x => q.value[x]
  have labels (x : Fin n) : d x = distance a x t := transpose_distance a x t
  have info := labels_spec a s t d labels
  have first : (shortest a s t).cost .queue = q.cost := by
    simp [shortest, Joint.bind, Joint.atEvent, q, g]
  have second : (shortest a s t).cost .inspect = (fromLabels a s d).cost := by
    simp [shortest, Joint.bind, Joint.atEvent, d, q, g]
  exact ⟨first.trans_le (traverse_spec g [t]).1, second.trans_le info.1, info.2⟩

section
variable {a : Row n} {s t x y : Fin n} {k : ℕ} {l : List (Fin n)}

theorem chain_hops (path : (s :: l).IsChain (fun x y => y ∈ a x))
    (last : (s :: l).getLast? = some t) : Hops a s t l.length := by
  induction l generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj last
    subst t
    exact .root
  | cons y l ih =>
    obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp path
    rw [List.length_cons, Nat.add_comm]
    exact (Hops.step .root edge).append (ih tail (by rwa [← List.getLast?_cons_cons (a := s)]))

theorem follow_least (order : ∀ x, (a x).Pairwise (· ≤ ·)) (d : Fin n → WithTop ℕ)
    (ok : ∀ x, d x = distance a x t) (label : d s = ↑k)
    (out : (follow a d k s).value = some l) {ys : List (Fin n)}
    (path : (s :: ys).IsChain (fun x y => y ∈ a x)) (last : (s :: ys).getLast? = some t)
    (len : ys.length = k) : l ≤ s :: ys := by
  induction k generalizing s l ys with
  | zero =>
    have eq := List.length_eq_zero_iff.mp len
    subst ys
    exact (Option.some.inj out).symm.le
  | succ k ih =>
    have dist := (ok s).symm.trans label
    obtain ⟨y, edge, eq, picked, _, least⟩ := pick_spec d (a s) (k := k)
      (by simpa only [ok] using next_exists dist)
    simp only [follow, Measured.bind, Measured.map, picked, Option.map_eq_some_iff] at out
    obtain ⟨tail, result, rfl⟩ := out
    apply List.cons_le_cons
    cases ys with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨arc, chain⟩ := List.isChain_cons_cons.mp path
      rw [List.getLast?_cons_cons] at last
      have size : zs.length = k := Nat.succ.inj len
      have walk := chain_hops chain last
      rw [size] at walk
      have labelZ := (ok z).trans (tail_distance dist arc walk)
      rcases (least (order _) z arc labelZ).eq_or_lt with rfl | lt
      · exact ih eq result chain last size
      · obtain ⟨p, h, head, _⟩ := follow_spec a t d ok eq
        have hd : tail.head? = some y := by
          rw [result] at h
          rw [Option.some.inj h]
          exact head.1
        obtain ⟨us, rfl⟩ := List.head?_eq_some_iff.mp hd
        exact (List.lex_lt.mp (.rel lt)).le

/-- Sorted adjacency rows make the returned route lexicographically
least among all shortest routes with these endpoints. -/
theorem shortest_least (order : ∀ x, (a x).Pairwise (· ≤ ·))
    (out : (shortest a s t).value = some l) {p : List (Fin n)}
    (competitor : Shortest a s t p) : l ≤ p := by
  obtain ⟨head, last, _, path, dist⟩ := competitor
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp head
  rw [List.length_cons, Nat.add_sub_cancel] at dist
  let d := distance (transpose a) t
  have labels (x : Fin n) : d x = distance a x t := transpose_distance a x t
  have label := (labels s).trans dist
  change (fromLabels a s d).value = some l at out
  have start : fromLabels a s d = follow a d ys.length s := by
    unfold fromLabels
    rw [label]
    rfl
  rw [start] at out
  exact follow_least order d labels label out path last rfl

theorem self_distance (a : Row n) (x : Fin n) : distance a x x = 0 := by
  have h : distance a x x ≤ ↑(0 : ℕ) := distance_le_iff.mpr ⟨0, le_rfl, .root⟩
  obtain ⟨k, eq, le⟩ := WithTop.le_coe_iff.mp h
  have zero : k = 0 := Nat.eq_zero_of_le_zero le
  simpa [zero] using eq

/-- A walk attaining the distance is simple and splits optimally at
each of its vertices. -/
theorem chain_optimal (path : (s :: l).IsChain (fun x y => y ∈ a x))
    (last : (s :: l).getLast? = some t) (dist : distance a s t = ↑l.length) :
    (s :: l).Nodup ∧
    ∀ x ∈ s :: l, distance a s x + distance a x t = distance a s t := by
  induction l generalizing s with
  | nil => simp [self_distance]
  | cons y ys ih =>
    obtain ⟨edge, chain⟩ := List.isChain_cons_cons.mp path
    rw [List.getLast?_cons_cons] at last
    rw [List.length_cons] at dist
    have tail := tail_distance dist edge (chain_hops chain last)
    obtain ⟨nd, split⟩ := ih chain last tail
    have fresh : s ∉ y :: ys := by
      intro mem
      have small : distance a s t ≤ distance a y t := by
        rw [← split s mem]
        exact le_add_self
      rw [dist, tail] at small
      exact (Nat.not_succ_le_self _) (WithTop.coe_le_coe.mp small)
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [self_distance]
    have unit : distance a s y ≤ ↑(1 : ℕ) := distance_le_iff.mpr ⟨1, le_rfl, .step .root edge⟩
    apply le_antisymm _ (distance_triangle a s x t)
    calc
      _ ≤ (distance a s y + distance a y x) + distance a x t :=
        add_le_add_left (distance_triangle a s y x) _
      _ = distance a s y + distance a y t := by rw [add_assoc, split x hx]
      _ ≤ ↑(1 : ℕ) + distance a y t := add_le_add_left unit _
      _ = distance a s t := by rw [dist, tail, Nat.cast_add, add_comm]

theorem prepend_hops (p : Hops a s x k)
    (path : (x :: l).IsChain (fun u v => v ∈ a u)) (last : (x :: l).getLast? = some t) :
    ∃ ys, (s :: ys).IsChain (fun u v => v ∈ a u) ∧ (s :: ys).getLast? = some t ∧
      ys.length = k + l.length ∧ ∀ v ∈ x :: l, v ∈ s :: ys := by
  induction p generalizing l with
  | root => exact ⟨l, path, last, (Nat.zero_add _).symm, fun _ => id⟩
  | @step u v i _ edge ih =>
    obtain ⟨ys, chain, ht, length, keep⟩ := ih (l := v :: l)
      (List.isChain_cons_cons.mpr ⟨edge, path⟩) (by rwa [List.getLast?_cons_cons])
    rw [List.length_cons] at length
    exact ⟨ys, chain, ht, by omega, fun z hz => keep z (List.mem_cons_of_mem _ hz)⟩

theorem via_hops {i j : ℕ} (p : Hops a s x i) (q : Hops a x t j)
    (dist : distance a s t = ↑(i+j)) : ∃ l, Shortest a s t l ∧ x ∈ l := by
  obtain ⟨tail, path, last, size, _⟩ := prepend_hops (l := []) q
    (List.isChain_singleton _) (t := t) rfl
  obtain ⟨ys, chain, ht, len, keep⟩ := prepend_hops p path last
  have hops : ys.length = i+j := by simp [len, size]
  rw [← hops] at dist
  refine ⟨s :: ys, ⟨rfl, ht, (chain_optimal chain ht dist).1, chain, ?_⟩,
    keep x List.mem_cons_self⟩
  rwa [List.length_cons, Nat.add_sub_cancel]

end

/-- Vertices lying on at least one shortest directed route. The two BFS
tables give the distances from the source and to the target. -/
def through (a : Row n) (s t : Fin n) : List (Fin n) :=
  let f := distance a s
  let g := distance (transpose a) t
  if f t = ⊤ then [] else
    (List.finRange n).filter fun x => f x + g x == f t

section
variable {a : Row n} {s t x : Fin n} {i k : ℕ}

theorem through_labels :
    x ∈ through a s t ↔ distance a s t ≠ ⊤ ∧
      distance a s x + distance (transpose a) t x = distance a s t := by
  by_cases h : distance a s t = ⊤ <;> simp [through, h]

theorem through_iff : x ∈ through a s t ↔ ∃ l, Shortest a s t l ∧ x ∈ l := by
  rw [through_labels, transpose_distance]
  constructor
  · rintro ⟨finite, eq⟩
    rw [← eq, WithTop.add_ne_top] at finite
    obtain ⟨i, left⟩ := WithTop.ne_top_iff_exists.mp finite.1
    obtain ⟨j, right⟩ := WithTop.ne_top_iff_exists.mp finite.2
    apply via_hops (distance_attained left.symm) (distance_attained right.symm)
    rw [← eq, ← left, ← right]
    exact (WithTop.coe_add i j).symm
  · rintro ⟨l, ⟨head, last, _, chain, dist⟩, mem⟩
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp head
    rw [List.length_cons, Nat.add_sub_cancel] at dist
    exact ⟨dist ▸ WithTop.coe_ne_top, (chain_optimal chain last dist).2 x mem⟩

theorem split_hops (h : Hops a s t k) (le : i ≤ k) :
    ∃ x, Hops a s x i ∧ Hops a x t (k-i) := by
  induction h with
  | root =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_, .root, .root⟩
  | @step u v j p arc ih =>
    by_cases endAt : i = j+1
    · rw [endAt, Nat.sub_self]
      exact ⟨v, .step p arc, .root⟩
    obtain ⟨x, left, right⟩ := ih (by omega)
    rw [show j + 1 - i = j - i + 1 by omega]
    exact ⟨x, left, .step right arc⟩

/-- Every level through the optimum admits a meeting of forward and
reverse searches on a shortest route. -/
theorem through_at (dist : distance a s t = ↑k) (le : i ≤ k) :
    ∃ x ∈ through a s t, distance a s x = ↑i ∧ distance (transpose a) t x = ↑(k-i) := by
  obtain ⟨x, left, right⟩ := split_hops (distance_attained dist) le
  have p : distance a s x ≤ WithTop.some i := distance_le_iff.mpr ⟨_, le_rfl, left⟩
  have q : distance a x t ≤ WithTop.some (k-i) := distance_le_iff.mpr ⟨_, le_rfl, right⟩
  obtain ⟨u, hu, lu⟩ := WithTop.le_coe_iff.mp p
  obtain ⟨v, hv, lv⟩ := WithTop.le_coe_iff.mp q
  have cmp := distance_triangle a s x t
  rw [dist, hu, hv, ← WithTop.coe_add] at cmp
  have lower : k ≤ u+v := WithTop.coe_le_coe.mp cmp
  have mem := (through_iff (a := a) (s := s) (t := t) (x := x)).mpr
    (via_hops left right (by rwa [Nat.add_sub_of_le le]))
  rw [show u = i by omega] at hu
  rw [show v = k-i by omega] at hv
  exact ⟨x, mem, hu, (transpose_distance a x t).trans hv⟩

theorem midpoint (dist : distance a s t = ↑k) :
    ∃ x ∈ through a s t, distance a s x = ↑(k/2) ∧
      distance (transpose a) t x = ↑((k+1)/2) := by
  rw [show (k+1)/2 = k - k/2 by omega]
  exact through_at dist (Nat.div_le_self _ _)

end

/-- Sum the one-based positions of the chosen neighbors. Each row scan
ends at the first copy of its chosen vertex. -/
def inspections (a : Row n) : List (Fin n) → ℕ
  | x :: y :: l => ((a x).idxOf y + 1) + inspections a (y :: l)
  | _ => 0

theorem pick_inspections {d : Fin n → WithTop ℕ} {k : ℕ} {l : List (Fin n)} {y : Fin n}
    (ok : (pick d k l).value = some y) :
    d y = ↑k ∧ (pick d k l).cost = l.idxOf y + 1 := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases hit : d x = ↑k
    · simp [pick, Measured.bind, Measured.pure, hit] at ok
      subst y
      simp [pick, Measured.bind, Measured.pure, hit]
    · simp [pick, Measured.bind, hit] at ok
      obtain ⟨correct, cost⟩ := ih ok
      have ne : x ≠ y := by rintro rfl; contradiction
      refine ⟨correct, ?_⟩
      rw [List.idxOf_cons_ne l ne]
      simp [pick, Measured.bind, hit, cost]
      omega

theorem follow_inspections {a : Row n} {d : Fin n → WithTop ℕ} {s : Fin n} {k : ℕ}
    {l : List (Fin n)} (ok : (follow a d k s).value = some l) :
    l.head? = some s ∧ (follow a d k s).cost = inspections a l := by
  induction k generalizing s l with
  | zero =>
    obtain rfl := Option.some.inj ok
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases chosen : (pick d k (a s)).value with
    | none => simp [follow, Measured.bind, Measured.pure, chosen] at ok
    | some y =>
      simp only [follow, Measured.bind, chosen, Measured.map, Option.map_eq_some_iff] at ok
      obtain ⟨xs, out, rfl⟩ := ok
      obtain ⟨head, tail⟩ := ih out
      obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp head
      refine ⟨rfl, ?_⟩
      rw [follow, inspections]
      simp only [Measured.bind, Measured.map, chosen, (pick_inspections chosen).2, tail]

theorem shortest_inspections (a : Row n) (s t : Fin n) :
    let z := shortest a s t
    z.cost .inspect = (z.value.map (inspections a)).getD 0 := by
  let d := distance (transpose a) t
  have info (x : Fin n) : d x = distance a x t := transpose_distance a x t
  have charge : (shortest a s t).cost .inspect = (fromLabels a s d).cost := by
    simp [shortest, Joint.bind, Joint.atEvent]
    rfl
  change (shortest a s t).cost .inspect =
    ((fromLabels a s d).value.map (inspections a)).getD 0
  rw [charge]
  by_cases top : d s = ⊤
  · unfold fromLabels
    rw [top]
    rfl
  obtain ⟨k, label⟩ := WithTop.ne_top_iff_exists.mp top
  obtain ⟨l, out, _⟩ := follow_spec a t d info label.symm
  have start : fromLabels a s d = follow a d k s := by
    unfold fromLabels
    rw [← label]
  rw [start, out]
  exact (follow_inspections out).2

/-- The queue cost of both distance tables excludes transposition and filtering. -/
def measuredThrough (a : Row n) (s t : Fin n) :=
  (distanceRow a s).bind fun f => (distanceRow (transpose a) t).map fun g =>
    if f t = ⊤ then [] else (List.finRange n).filter fun x => f x + g x == f t

theorem measuredThrough_spec (a : Row n) (s t : Fin n) :
    (measuredThrough a s t).Ensures
      (2 + 2 * (arcs ⟨fun _ => [],a⟩ + arcs ⟨fun _ => [],transpose a⟩))
      (· = through a s t) := by
  refine ⟨?_, rfl⟩
  have left := (distanceRow_spec a s).1
  have right := (distanceRow_spec (transpose a) t).1
  simp only [measuredThrough, Measured.bind, Measured.map]
  omega

end AlgorithmAnalysis.Routes
