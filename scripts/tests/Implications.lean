module
public import AlgorithmAnalysis.Graphs.Applications.Implications
public meta import AlgorithmAnalysis.Graphs.Applications.Implications

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def referenceReach {n : Nat} (a : Bucket.Row n) (x : Fin n) (y : Fin n) : Bool :=
  let reached := (List.range n).foldl (fun vs _ =>
    (vs ++ vs.flatMap a).dedup) [x]
  reached.contains y

def implicationCost {n : Nat} (a : Bucket.Row n) :=
  4*n + ((List.finRange n).map fun i => (a i).length + (a i).dedup.length).sum

def testImplicationGraph {n : Nat} (a : Bucket.Row n) (ctx : String) : IO Unit := do
  let vs := List.finRange n
  let reach := cache (fun i => cache (fun j => referenceReach a i j))
  let order := Postorder.order a
  let z := Postorder.ranks a
  ensure (z.cost == implicationCost a && vs.all fun i =>
    z.value i < n && order[z.value i]? == order.find? (reach i) && vs.all fun j =>
      (!reach i j || decide (z.value i ≤ z.value j)) &&
      ((z.value i == z.value j) == (reach i j && reach j i))) s!"rank {ctx}"
  let symmetric := cache fun i => a i ++ vs.filter fun j => (a j).contains i
  let expected := 8*n + 2*(vs.map fun i => (symmetric i).length + (symmetric i).dedup.length).sum
  let c := Postorder.twoColor a
  let proper := fun p : Fin n → Bool => vs.all fun i => (a i).all fun j => p i != p j
  let possible := (List.range (2^n)).any fun mask => proper (fun i => mask.testBit i.val)
  ensure (c.cost == expected && c.value.isSome == possible &&
    c.value.all proper) s!"two color {ctx}"
  for t in [:2^n] do
    let roots := vs.filter (fun i => t.testBit i.val)
    let seen := fun i => roots.any fun x => reach x i
    let spent := 2*roots.length + ((vs.filter seen).map fun i => (a i).length).sum
    let f := Postorder.consequences a (roots ++ roots)
    ensure (f.cost == spent && vs.all fun i => f.value i == seen i) s!"propagation {ctx}"

def testImplicationFormula {n : Nat} (f : Search.Formula n) (ctx : String) : IO Unit := do
  let vs := List.finRange (n+n)
  let lit := fun (p : Fin n → Bool) (i : Fin (n+n)) =>
    if h : i.val < n then p ⟨i.val,h⟩ else !(p ⟨i.val-n,by omega⟩)
  let assignments := (List.range (2^n)).map fun m => lit (fun i => m.testBit i.val)
  let models := assignments.filter fun v => f.all fun (x,y) => v x || v y
  let neg := fun i : Fin (n+n) =>
    if i.val < n then i.val+n else i.val-n
  let a := cache fun i : Fin (n+n) => vs.filter fun j => f.any fun (x,y) =>
    (x.val == neg i && y == j) || (y.val == neg i && x == j)
  let z := Postorder.sat f
  let m := Postorder.model (Search.implication f) Search.opposite
  let matchModel := fun p => models.any fun v => vs.all fun i => v i == p i
  ensure (z.cost == implicationCost a && m.cost == z.cost &&
    z.value.isNone == models.isEmpty && m.value.isNone == models.isEmpty &&
    m.value.all matchModel && z.value.all (fun p => matchModel (lit p))) s!"sat {ctx}"
  if let some p := m.value then
    let reach := cache (fun i => cache (fun j => referenceReach a i j))
    ensure (vs.all fun x =>
      (models.all (fun q => !(q x))) == reach x (Search.opposite x) &&
      (models.all (fun q => q x)) == reach (Search.opposite x) x) s!"forced literals {ctx}"
    let distance := fun q => (vs.filter fun i => q i != p i).length
    for t in [:2^(n+n)] do
      let s := vs.filter fun x => t.testBit x.val
      let under := models.filter (fun q => s.all q)
      let seen := fun i => s.any fun x => reach x i
      let spent := s.length + ((vs.filter seen).map fun i => (a i).length).sum
      let ext := Postorder.extendModel a Search.opposite p s
      ensure (ext.cost == spent && ext.value.isNone == under.isEmpty &&
        ext.value.isNone == (s.any fun x => s.any fun y => reach x (Search.opposite y)) &&
        ext.value.all fun q =>
          (under.any fun r => vs.all fun i => q i == r i) &&
          (under.all fun r => (vs.all fun i => q i == r i) || distance q < distance r) &&
          vs.all fun i => q i == p i || under.all fun r => r i == q i) s!"assumptions {ctx} {t}"

def implicationsChecks : IO Unit := do
  let duplicated : Bucket.Row 2 := fun i => if i == 0 then [1,1] else []
  ensure ((Postorder.ranks duplicated).cost == 11) "duplicate arcs"
  let fixedPoint : Bucket.Row 1 := fun _ => []
  ensure ((Postorder.model fixedPoint id).value.isNone) "fixed complement"
  for n in [:4] do
    let vs := List.finRange n
    for mask in [:2^(n*n)] do
      for repeatEdges in [false, true] do
        let a : Bucket.Row n := fun i => vs.flatMap fun j =>
          if mask.testBit (n*i.val+j.val) then (if repeatEdges then [j,j] else [j]) else []
        testImplicationGraph a s!"graph {n} {mask} {repeatEdges}"
  for n in [:3] do
    let vs := List.finRange (n+n)
    let clauses := vs.flatMap (fun i => (vs.filter fun j => i ≤ j).map (i,·))
    for mask in [:2^clauses.length] do
      let f := clauses.zipIdx.filterMap (fun (c,t) => if mask.testBit t then some c else none)
      testImplicationFormula (n:=n) (f ++ f.reverse) s!"formula {n} {mask}"
  testImplicationFormula (n:=3) [(0,0), (3,1), (4,2)] "unit propagation"
  testImplicationFormula (n:=3) [(0,0), (3,1), (4,2), (5,5)] "forced conflict"

def main : IO Unit := implicationsChecks
