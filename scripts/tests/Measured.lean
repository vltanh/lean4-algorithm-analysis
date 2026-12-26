module
public import AlgorithmAnalysis.Graphs.Constraints.Coloring
public import AlgorithmAnalysis.Graphs.Forests.Kruskal
public import AlgorithmAnalysis.Graphs.Matching.Greedy
public import AlgorithmAnalysis.Graphs.Paths.Closure
public import AlgorithmAnalysis.Graphs.Traversal.Lowlink
public import AlgorithmAnalysis.Profile.Work
public meta import AlgorithmAnalysis.Graphs.Constraints.Coloring
public meta import AlgorithmAnalysis.Graphs.Forests.Kruskal
public meta import AlgorithmAnalysis.Graphs.Matching.Greedy
public meta import AlgorithmAnalysis.Graphs.Paths.Closure
public meta import AlgorithmAnalysis.Graphs.Traversal.Lowlink
public meta import AlgorithmAnalysis.Profile.Work

@[expose] public section
open AlgorithmAnalysis

def checkPairs (n mask : ℕ) : IO Unit := do
  let g : Matching.Graph n := fun x y => mask.testBit (x.val*n + y.val)
  let input : Closure.Input n := fun x y =>
    if g x y then some ((x.val : ℤ) - y.val - 1) else none
  let matrix := Closure.measuredFloyd input
  let expected := Closure.floyd input
  let colors := Coloring.measuredFirstFit g
  let packing := Matching.measuredGreedy g
  let ctx := s!"n={n}, mask={mask}"
  unless colors.cost == n^2 && packing.cost == n^2 && matrix.cost == n^3 do
    throw (IO.userError s!"Pair and pivot charges {ctx}")
  unless packing.value == Matching.greedy g &&
      packing.value.2 == Matching.endpoints packing.value.1 do
    throw (IO.userError s!"Matching and cover {ctx}")
  for i in List.finRange n do
    unless colors.value i == Coloring.firstFit g i &&
        (colors.value i == 0) == decide (i ∈ Coloring.independent g) do
      throw (IO.userError s!"Color at {i} in {ctx}")
    for j in List.finRange n do
      unless matrix.value i j == expected i j do
        throw (IO.userError s!"Signed closure at {i},{j} in {ctx}")

def checkEdges {n m : ℕ} (g : EdgeArray n m) : IO Unit := do
  let tree := Forest.measuredKruskal g
  let cut := Lowlink.byDeletion g
  unless tree.value == Forest.kruskal g && tree.cost == m + n * tree.value.length do
    throw (IO.userError s!"Kruskal scan on {n} vertices and {m} edges")
  unless cut.cost == m + n^2 + n^3 && decide (Lowlink.agree cut.value (Lowlink.reference g)) do
    throw (IO.userError s!"Deletion tables on {n} vertices and {m} edges")

def pair (x y : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then x else y

def checkProfile : IO Unit := do
  let empty := Profile.measuredPrune (∅ : Finset ℕ)
  unless empty.cost == 0 && empty.value == ∅ do
    throw (IO.userError "Empty frontier")
  let starts : Profile.Results (Fin 2) ℕ :=
    {⟨0,pair 1 1⟩, ⟨1,pair 2 0⟩, ⟨0,pair 0 1⟩}
  let next : ℕ → Profile.Results (Fin 2) ℕ :=
    fun v => {⟨0,if v = 0 then pair 1 0 else pair 0 1⟩}
  let first := Profile.measuredPrune starts
  unless first.value == Profile.prune starts && first.value.card == 2 && first.cost == 9 do
    throw (IO.userError "Dominance across outcomes")
  let full := Profile.measuredSequence starts next
  let expected : Profile.Results (Fin 2) ℕ := {⟨0,pair 2 1⟩}
  unless full.value == expected && full.cost == 4 do
    throw (IO.userError "Charge distinct compatible outcomes before pruning")
  let b := pair 2 3
  for x in [:3] do
    for y in [:4] do
      let t := pair x y
      for axes in [[], [0,1], [1,0], [0,1,0]] do
        let enc := Profile.measuredCode axes b t
        unless enc.cost == axes.length && enc.value == Profile.chainCode axes b t do
          throw (IO.userError s!"Rank at {(x,y)} with axes {axes}")
      for chain in [[], [t], [pair 0 0,t,b]] do
        let price := Profile.measuredRates b chain
        unless price.cost == chain.length do throw (IO.userError "Constraint updates")
        for i in List.finRange 2 do
          for r in [:5] do
            unless price.value i r == Profile.rates b chain i r do
              throw (IO.userError s!"Marginal at {(i,r)} for {(x,y)}")

def main : IO Unit := do
  for n in [:4] do
    for mask in [:2^(n*n)] do checkPairs n mask
  checkEdges (⟨id, id, fun _ => 0⟩ : EdgeArray 0 0)
  for m in [:4] do
    for seed in [:9^m] do
      let node := fun (k : ℕ) => Fin.ofNat 3 (seed / 3^k)
      checkEdges (⟨fun i => node (2*i.val), fun i => node (2*i.val+1),
        fun i => (i.val : ℤ) - 1⟩ : EdgeArray 3 m)
  checkProfile
  IO.println "Measured graph and profile results agree with their specifications"
