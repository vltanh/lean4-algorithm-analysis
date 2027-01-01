module
public import AlgorithmAnalysis.Sequences.Delimiters
public import AlgorithmAnalysis.Sequences.Postfix
public import AlgorithmAnalysis.DataStructures.Traversal
public meta import AlgorithmAnalysis.Sequences.Delimiters
public meta import AlgorithmAnalysis.Sequences.Postfix
public meta import AlgorithmAnalysis.DataStructures.Traversal

@[expose] public section
open AlgorithmAnalysis

abbrev Tree := SearchTree.Tree Nat

def forest : Nat → List Tree
  | 0 => [.empty]
  | k+1 => .empty :: (forest k).flatMap fun l =>
      (forest k).map fun r => .node l ((SearchTree.values l).length) r

def queue : Nat → List Tree → List Nat
  | 0, _ | _, [] => []
  | n+1,.empty :: xs => queue n xs
  | n+1,.node l x r :: xs => x :: queue n (xs ++ [l,r])

def orders : Tree → List Nat × List Nat
  | .empty => ([],[])
  | .node l x r =>
    let a := orders l
    let b := orders r
    (x :: a.1 ++ b.1, a.2 ++ b.2 ++ [x])

def checkTree (t : Tree) : IO Unit := do
  let xs := SearchTree.values t
  let n := xs.length
  let a := Traversal.preorder t
  let b := Traversal.inorder t
  let c := Traversal.postorder t
  let d := Traversal.levelOrder t
  unless a.value == (orders t).1 && b.value == xs && c.value == (orders t).2 &&
      d.value.flatten == queue (2*n+1) [t] && d.value.length == SearchTree.height t &&
      [a.cost,b.cost,c.cost,d.cost].all (· == n) do
    throw (IO.userError s!"tree {repr t}")

abbrev Bracket := Delimiters.Token Bool

def grammar : Nat → List Bracket → Bool
  | _, [] => true
  | 0, _ | _, .right _ :: _ => false
  | n+1, .left b :: xs =>
    (List.range xs.length).any fun i =>
      xs[i]? == some (.right b) && grammar n (xs.take i) && grammar n (xs.drop (i+1))

def operation (op : Bool) (x y : Int) := if op then x + y else x - y
abbrev Symbol := Postfix.Token Int Bool

def parse : Nat → List Symbol → Option (Int × List Symbol)
  | 0, _ | _, [] => none
  | _+1, .push x :: rest => some (x,rest)
  | n+1, .apply op :: rest => do
    let (y,a) ← parse n rest
    let (x,b) ← parse n a
    return (operation op x y,b)

def main : IO Unit := do
  for t in forest 4 do checkTree t
  let brackets : Array Bracket := #[.left false, .right false, .left true, .right true]
  let symbols : Array Symbol := #[.push 2, .push 3, .apply false, .apply true]
  for n in [:8] do
    for code in [:4^n] do
      let ids := (List.range n).map fun i => (code / 4^i) % 4
      let w := ids.map fun i => brackets[i]?.getD (.left false)
      let x := Delimiters.check w
      unless x.value == grammar n w && x.cost ≤ n && (!x.value || x.cost == n) do
        throw (IO.userError s!"delimiters {code} {n}")
      let program := ids.map fun i => symbols[i]?.getD (.push 0)
      let y := Postfix.eval operation program
      let ref := match parse n program.reverse with
        | some (v,[]) => some v
        | _ => none
      unless y.value == ref && y.cost ≤ n && (y.value.isNone || y.cost == n) do
        throw (IO.userError s!"postfix {code} {n}")
