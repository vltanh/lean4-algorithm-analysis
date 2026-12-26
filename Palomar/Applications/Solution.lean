module
public import AlgorithmAnalysis

/-! # Proofs of the graph algorithm specifications -/

@[expose] public section
open AlgorithmAnalysis

namespace ApplicationChallenge
open AlgorithmAnalysis.RAM AlgorithmAnalysis.FlatArcs Dijkstra

/-- Shortest walks with any source mask and any compatible signed reweighting. -/
theorem multisource :
    ∃ P : Program, ∀ (G : Graph) (s : Memory), Input G s →
      ∃ k t, Runs P s k t ∧ k ≤ 303*G.m + 265*G.n + 92*(G.n*Nat.log 2 G.n) + 39 ∧
      ∀ c h : ℕ → ℝ, (∀ i < G.m, G.wt i = h (G.src i) + c i - h (G.dst i)) →
        ∀ v < G.n,
        (t.realArray "r" v < t.real "D" ↔ ∃ u L, sources s u ∧ SignedWalk G c u v L) ∧
        (t.realArray "r" v < t.real "D" → ∃ u L, sources s u ∧ SignedWalk G c u v L ∧
          h u + L = t.realArray "r" v + h v) ∧
        ∀ u L, sources s u → SignedWalk G c u v L → t.realArray "r" v + h v ≤ h u + L := by
  refine ⟨Dijkstra.dijkstra, fun G s input => ?_⟩
  obtain ⟨k, t, run, bound, exactRow⟩ := Dijkstra.verified input
  exact ⟨k, t, run, bound, fun _ _ eq _ hv => Dijkstra.potential exactRow eq hv⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.RAM AlgorithmAnalysis.FlatArcs SW Finset

/-- A minimum cut in the original vertex names under pairwise capacity symmetry. -/
theorem globalCut :
    ∃ P : Program, ∀ (G : Graph) (s : Memory), Input G s → 2 ≤ G.n →
      (∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x) →
      ∃ k t, Runs P s k t ∧
        k ≤ 3*G.n + 4 + ∑ i ∈ range (G.n-1),
          (299*G.m + 255*(i+2) + 10*G.n + 92*((i+2)*Nat.log 2 (i+2)) + 37) ∧
        G.Split (marked t) ∧ t.real "opt" = G.cut (marked t) ∧
        ∀ c, G.Split c → t.real "opt" ≤ G.cut c := by
  refine ⟨stoerWagner, fun G s input hn sym => ?_⟩
  obtain ⟨k, t, run, bound, _, result⟩ := SW.verified input hn (G.symmetric_iff.mpr sym)
  refine ⟨k, t, run, ?_, result⟩
  unfold SW.time remaining price at bound
  omega

end ApplicationChallenge

namespace ApplicationChallenge
open Repair

/-- The next layer suffices. Some simple graph forces its full cost. -/
theorem simpleRepair {n k a : ℕ} (hn : 2 ≤ n) (ha : a ≤ k+1) (an : a < n) :
    (∀ B l, MA n B → mincut n l B → min l (k+1) = a →
      Fixes n k B (keep B (k+1)) ∧ extra n k B (keep B (k+1)) ≤ cost n k a) ∧
    ∃ B, MA n B ∧ mincut n a B ∧ mincut n (min a k) (keep B k) ∧
      ∀ A, Fixes n k B A → extra n k B A = cost n k a := by
  exact ⟨fun _ _ order cut eq => eq ▸ Repair.upper order cut, (Repair.sharp hn ha an).2⟩

end ApplicationChallenge

namespace ApplicationChallenge
open Multi

/-- Parallel copies have distinct IDs. The worst minimum cost is sharp for every cap. -/
theorem parallelRepair {n k a : ℕ} (hn : 2 ≤ n) (ha : a ≤ k+1) :
    (∀ (G : Scan n) l, conn G (graph G) l → min l (k+1) = a →
      Good G k (pre G (k+1)) ∧ (pre G (k+1) \ pre G k).card ≤ cost n k a) ∧
    ∃ G : Scan n, conn G (graph G) a ∧ ∀ A, Good G k A → cost n k a ≤ (A \ pre G k).card := by
  exact ⟨fun G _ cut eq => eq ▸ Multi.upper G hn cut, (Multi.sharp hn ha).2⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket

/-- Exact binary distances, removals, arc visits and bounds on shifts and peak occupancy. -/
theorem traversal {n : ℕ} (G : Net n) (S : List (Fin n)) :
    let d := (run G S).1
    Exact G S d ∧ ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] d p e v j m ∧
      p = S.length + e ∧ e = visited G d ∧ e ≤ arcs G ∧
      v ≤ e ∧ j ≤ v ∧ m ≤ p ∧ p+j ≤ 2*(S.length+arcs G) := by
  exact ⟨verified G S, work G S⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- One key per strongly connected component, monotone along paths. -/
theorem components {n : ℕ} (a : Row n) (x y : Fin n) :
    (number a x = number a y ↔ Path a x y ∧ Path a y x) ∧
    (Path a x y → number a x ≤ number a y) := by
  exact ⟨number_iff, number_mono⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- Exact criterion for attaining the worst total number of stack pops. -/
theorem closureCost {n : ℕ} (a : Row n) :
    let G : Net n := ⟨a, fun _ => []⟩
    allPops G ≤ n * (1 + arcs G) ∧
    (allPops G = n * (1 + arcs G) ↔ (∀ x, a x = []) ∨ (∀ i x, Path a i x)) := by
  intro G
  obtain ⟨_, _, _, _, _, _, _, bound⟩ := allPops_work G
  exact ⟨bound, closure_work_eq_iff a⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- The residual vertices of source deletion are precisely those downstream of a cycle. -/
theorem blocked {n : ℕ} (a : Row n) (v : Fin n) :
    v ∈ (kahn a).2 ↔ ∃ x y, y ∈ a x ∧ Path a y x ∧ Path a x v := by
  exact kahn_blocked a v

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure AlgorithmAnalysis.MatrixRAM

/-- The program computes all integer threshold tests from arbitrary scratch pages. -/
theorem matrixTime {n : ℕ} (g : Input n) (b : Bank) (u v : Table n) :
    (program g b u v).2 = 11*n^3 + 10*n^2 + 9*n + 4 ∧ ∀ x y z,
      le (read (program g b u v).1 x y) z ↔ ∃ w ≤ z, Walk g x y w := by
  exact AlgorithmAnalysis.MatrixRAM.verified g b u v

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure AlgorithmAnalysis.MatrixRAM

/-- Bellman–Ford agrees with the matrix program and detects every affected destination. -/
theorem signedPaths {n : ℕ} (g : Input n) (s y : Fin n) (b : Bank) (u v : Table n) :
    bellmanFord g s y = read (program g b u v).1 s y ∧
    (bellmanFord g s y = Cost.neg ↔
      ∃ p a d c, Walk g s p a ∧ Walk g p p c ∧ c < 0 ∧ Walk g p y d) := by
  rw [(AlgorithmAnalysis.MatrixRAM.run g b u v).1]
  exact ⟨congrFun (bellmanFord_eq_floyd g s) y, bellmanFord_neg_iff g s y⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure

/-- The computed potential is feasible exactly when all closed walks are nonnegative. -/
theorem johnsonPotential {n : ℕ} (g : Input n) :
    feasible g (potential g) ↔ ∀ p c, Walk g p p c → 0 ≤ c := by
  exact potential_feasible_iff g

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Forest

/-- Threshold dominance against spanning lists and simultaneous monotone optimality. -/
theorem kruskal {n m : ℕ} (G : AlgorithmAnalysis.EdgeArray n m) :
    Spanning G (kruskal G) ∧
    (∀ q, Spans G q → ∀ z, heavy G z (kruskal G) ≤ heavy G z q) ∧
    ∀ q, Spanning G q → ∀ f : ℤ → ℤ, Monotone f → total G f (kruskal G) ≤ total G f q := by
  exact ⟨(minimum G).1, (minimum G).2, fun _ h => optimal G h⟩

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Flow

/-- The augmentation counter is bounded by both the cut value and the remaining potential. -/
theorem shortestAugmentations {n : ℕ} (c : Mat n) (s t : Fin n)
    (nonneg : ∀ i j, 0 ≤ c i j) (st : s ≠ t) :
    let r := shortestFlow c s t
    Optimal c s t r.1 ∧ r.2 ≤ min (budget c s t) (cut c r.1.side).toNat := by
  exact edmonds_karp nonneg st

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Matching

/-- A cover and a list of possibly overlapping sets bound every matching. -/
theorem matchingBound {n : ℕ} (g : Graph n) (m : Edges n) (u : SetV n) (b : List (SetV n))
    (hm : Valid g m) (hc : Covers g u b) : m.card ≤ u.card + price b := by
  exact duality hm hc

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Matching

/-- A maximal matching and a vertex cover with simultaneous approximation guarantees. -/
theorem greedyPair {n : ℕ} (g : Graph n) :
    let m := (greedy g).1
    let u := (greedy g).2
    Valid g m ∧ u = endpoints m ∧ Cover g u ∧ u.card = 2 * m.card ∧
      (∀ r, Valid g r → r.card ≤ 2 * m.card) ∧
      (∀ s, Cover g s → u.card ≤ 2 * s.card) := by
  have h := greedy_spec g
  generalize greedy g = r at *
  cases r
  exact h

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis AlgorithmAnalysis.Measured

/-- A potential argument for a sequence of measured updates. -/
theorem amortized {u σ α : Type} (step : σ → α → Measured u σ) (next : σ → α → σ)
    (inv : σ → Prop) (potential : σ → Nat) (charge : α → Nat)
    (localStep : ∀ s a, inv s →
      (step s a).value = next s a ∧ inv (next s a) ∧
      (step s a).cost + potential (next s a) ≤ potential s + charge a)
    (s : σ) (hs : inv s) (l : List α) :
    (fold step s l).value = l.foldl next s ∧ inv (fold step s l).value ∧
    (fold step s l).cost + potential (fold step s l).value ≤
      potential s + (l.map charge).sum := by
  exact AlgorithmAnalysis.Measured.amortized step next inv potential charge localStep s hs l

end ApplicationChallenge
