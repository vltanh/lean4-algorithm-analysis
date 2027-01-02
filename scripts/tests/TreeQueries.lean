module
public import AlgorithmAnalysis.Advanced.OfflineLCA
public import AlgorithmAnalysis.Advanced.TreeDifference
public import AlgorithmAnalysis.Advanced.TreeIsomorphism
public import AlgorithmAnalysis.Advanced.VirtualParents
public import AlgorithmAnalysis.DataStructures.MatchingEdges
public import AlgorithmAnalysis.DataStructures.RerootProduct
public import AlgorithmAnalysis.DataStructures.SmallToLarge
public import AlgorithmAnalysis.DataStructures.TreeSweep
public meta import AlgorithmAnalysis.Advanced.OfflineLCA
public meta import AlgorithmAnalysis.Advanced.TreeDifference
public meta import AlgorithmAnalysis.Advanced.TreeIsomorphism
public meta import AlgorithmAnalysis.Advanced.VirtualParents
public meta import AlgorithmAnalysis.DataStructures.MatchingEdges
public meta import AlgorithmAnalysis.DataStructures.RerootProduct
public meta import AlgorithmAnalysis.DataStructures.SmallToLarge
public meta import AlgorithmAnalysis.DataStructures.TreeSweep

@[expose] public section
open AlgorithmAnalysis Reroot

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ys := subsets xs; ys ++ ys.map (x::·)

def shapes : ℕ → List Forest
  | 0 => [.nil]
  | n+1 => let xs := shapes n; .nil :: xs.flatMap (fun l => xs.map (.cons l))

def checkShape (t : Forest) : IO Unit := do
  let es := TreeMatching.edges t 0 1
  let selected := (TreeMatching.reconstruct t).value
  let good := (subsets es).filter fun s => (TreeMatching.ends s).Nodup
  unless selected ∈ good && selected.length == (good.map List.length).max?.getD 0 do
    throw <| IO.userError s!"tree matching {es} {selected}"
  let ps := [] :: paths t
  let all := ps.flatMap fun x => ps.map (dist x)
  let z := Sweep.diameter t
  unless z.value.2.2 == all.max?.getD 0 && z.cost == 2*size t do
    throw <| IO.userError s!"diameter {es} {z.value}"
  let values := Reroot.Product.solve (fun i _ a => (i+2)*a) (fun i a => (i+2)*a) t
  let prod := ((List.range ps.length).map (·+2)).prod
  unless values.value == List.replicate ps.length prod && values.cost == 8*size t+1 do
    throw <| IO.userError s!"products {es}"
  for k in [1,2,3,5] do
    let colors := SmallToLarge.solve (fun i => i%k) t
    let expect := (intervals t).value.map fun (x,y) =>
      (((List.range' x.toNat (y-x).toNat).map (·%k)).eraseDups).length
    unless colors.value == expect && colors.cost ≤ size t * (Nat.log 2 (size t)+1) do
      throw <| IO.userError s!"small-to-large {es} {k}"
  let word := (TreeIsomorphism.code t).value
  unless word.length == size t do throw <| IO.userError s!"short code {es}"
  match t with
  | .cons x (.cons y r) =>
    unless (TreeIsomorphism.code (.cons y (.cons x r))).value == word do
      throw <| IO.userError s!"sibling swap {es}"
  | _ => pure ()

def chain {n : ℕ} (p : Lifting.Row n) : ℕ → Fin n → List (Fin n)
  | 0,x => [x]
  | k+1,x => if p x == x then [x] else x::chain p k (p x)

def checkRows (n : ℕ) (p : Lifting.Row (n+1)) : IO Unit := do
  let vs := List.finRange (n+1)
  let children := fun x => (vs.filter (fun y => y != 0 && p y == x)).reverse
  let seq := ((SubtreeIndex.traverse children (n+1) [0] 0).value.emit []).map SubtreeIndex.Entry.key
  let order := fun i : ℕ => seq[i]?.getD 0
  let a := (Lifting.preorder children 0).value
  let walk := chain p n
  let depth := fun x => (walk x).length-1
  let lca := fun x y => ((walk x).find? (fun z => z ∈ walk y)).getD 0
  let batch := fun x => vs.filter (fun y => a.enter x ≤ a.enter y)
  let z := OfflineLCA.solve p order batch
  unless z.value == seq.reverse.map (fun x => (x,(batch x).map (lca x))) do
    throw <| IO.userError s!"offline common ancestors {seq}"
  let table := (Lifting.build p (Nat.clog 2 (n+1))).value
  for marked in subsets vs do
    let keys := marked.flatMap fun x => marked.map (lca x)
    let expected := (seq.filter (· ∈ keys)).map fun x =>
      (x,(walk x).tail.find? (· ∈ keys))
    let q := VirtualTree.solve p depth table a order (marked ++ marked.reverse)
    unless q.value == expected do throw <| IO.userError s!"virtual tree {seq} {marked} {q.value}"
  let requests := vs.flatMap fun x => vs.map fun y => (x,y)
  let counts := TreeDifference.index p depth 0 a requests
  for v in vs do
    let direct := (requests.filter fun (x,y) =>
      (v ∈ walk x || v ∈ walk y) && lca x y ∈ walk v).length
    unless (TreeDifference.lookup a counts.value v).value == (direct : ℤ) do
      throw <| IO.userError s!"tree differences {seq} {v}"

def main : IO Unit := do
  for t in shapes 4 do checkShape t
  for n in [:8] do
    checkRows n (fun _ => 0)
    checkRows n (fun i => ⟨i.val/2,by omega⟩)
    checkRows n (fun i => ⟨i.val-1,by omega⟩)
