module
public import AlgorithmAnalysis.Graphs.PriorityScan.Model

/-! Flat arc arrays and their adjacency lists under a map onto the current vertices. -/

@[expose] public section

namespace AlgorithmAnalysis.FlatArcs
open Engine Finset

abbrev Side := ℕ → Prop
structure Graph where
  n : ℕ
  m : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ
  wt : ℕ → ℝ
  valid : ∀ i < m, src i < n ∧ dst i < n
  pos : ∀ i < m, 0 ≤ wt i

namespace Graph
variable (G : Graph)

def adj (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if G.src i = x then i :: adj x i else adj x i

theorem mem_adj {x j i : ℕ} (h : i ∈ G.adj x j) : i < j ∧ G.src i = x := by
  induction j with
  | zero => simp [adj] at h
  | succ j ih =>
    rw [adj] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by omega,by assumption⟩
      · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

def net : Network where
  n := G.n
  adj x := G.adj x G.m
  dst := G.dst
  wt := G.wt
  seed _ := 0
  valid _ _ i h := (G.valid i (G.mem_adj h).1).2

theorem total (j : ℕ) (hj : j ≤ G.m) : (∑ x ∈ range G.n, (G.adj x j).length) = j := by
  induction j with
  | zero => simp [adj]
  | succ j ih =>
    have e (x) : (G.adj x (j+1)).length = (G.adj x j).length + if G.src j = x then 1 else 0 := by
      rw [adj]; split <;> simp
    simp_rw [e]
    rw [sum_add_distrib,ih (by omega),sum_ite_eq,ite_eq_left (mem_range.mpr (G.valid j hj).1)]

theorem count : G.net.m = G.m := G.total _ le_rfl

end Graph

structure Part (G : Graph) where
  k : ℕ
  f : ℕ → ℕ
  valid : ∀ i < G.n, f i < k
  onto : ∀ j < k, ∃ i < G.n, f i = j

namespace Part
variable {G : Graph} (P : Part G)
def init (G : Graph) : Part G := ⟨G.n,id,fun _ h => h,fun j h => ⟨j,h,rfl⟩⟩
def graph : Graph where
  n := P.k
  m := G.m
  src i := P.f (G.src i)
  dst i := P.f (G.dst i)
  wt := G.wt
  valid i h := ⟨P.valid _ (G.valid i h).1,P.valid _ (G.valid i h).2⟩
  pos := G.pos

end Part
end AlgorithmAnalysis.FlatArcs
