module
public import AlgorithmAnalysis.Sequences.Pattern
public meta import AlgorithmAnalysis.Sequences.Pattern

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def binaryWords (maxLen : Nat) : List (List Bool) :=
  (List.range (maxLen+1)).flatMap fun n =>
    (List.range (2^n)).map fun x => (List.range n).map fun i => x.testBit i

def testPattern (p : List Bool) (texts : List (List Bool)) : IO Unit := do
  let z := Pattern.build p
  let m := p.length
  let border (i : Nat) := (List.range i).foldl (fun best k =>
    if p.take k == (p.drop (i-k)).take k then k else best) 0
  let tab := ((List.range m).map fun j => border (j+1)).toArray
  ensure (z.value == tab && z.cost ≤ 2*(m-1)-1) s!"failure table {p}"
  for t in texts do
    let n := t.length
    let naive := ((List.range (n+1)).filter fun i =>
      i + m ≤ n && (t.drop i).take m == p).map (· + m)
    let observed := Pattern.kmp p t
    let scan := Pattern.scan p z.value t 0 0 (if p.isEmpty then [0] else [])
    ensure (observed.value == naive && scan.value == naive && Pattern.endsOn p t == naive)
      s!"KMP occurrences pattern={p} text={t}"
    ensure (observed.cost == z.cost + scan.cost && scan.cost ≤ 2*n-1)
      s!"KMP comparison count pattern={p} text={t}"
    if n < 5 then
      let best (v : List Bool) := (List.range (m+1)).foldl (fun j i =>
        if i ≤ v.length && (p.take i == v.drop (v.length-i)) then i else j) 0
      let q := best t
      for c in [false,true] do
        let step := Pattern.advance p z.value c (q+1) q
        ensure (step.value == best (t ++ [c]) && step.cost + step.value ≤ q + 2)
          s!"advance pattern={p} text={t} next={c}"

def patternChecks : IO Unit := do
  let texts := binaryWords 7
  for p in binaryWords 5 do testPattern p texts
  for m in [:18] do
    for n in [:19] do
      let p := if m = 0 then [] else List.replicate (m-1) 0 ++ [1]
      let t := if n = 0 then [] else List.replicate (n-1) 0 ++ [2]
      ensure ((Pattern.kmp p t).cost == Pattern.worst m n) s!"fixed lengths m={m} n={n}"
  for n in [:31] do
    let p := List.replicate n true ++ [false]
    ensure ((Pattern.build p).cost == 2*n-1) s!"long fallback n={n}"
    let q := Pattern.build [true,false]
    let u := Pattern.scan [true,false] q.value (List.replicate n true) 0 0 []
    ensure (u.cost == 2*n-1 &&
      (Pattern.kmp [true,false] (List.replicate n true)).cost == 1 + (2*n-1)) s!"repeated fallback n={n}"

def main : IO Unit := patternChecks
