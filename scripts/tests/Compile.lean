module
public import AlgorithmAnalysis.Profile.Prices.Compile
public meta import AlgorithmAnalysis.Profile.Prices.Compile

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def compileVectors {n : ℕ} (b : Fin n → ℕ) : List (Fin n) → List (Fin n → ℕ)
  | [] => [fun _ => 0]
  | i::is => (compileVectors b is).flatMap fun x =>
      (List.range (b i + 1)).map fun v => Function.update x i v

open AlgorithmAnalysis.Profile in
def testCompile {n : ℕ} (b : Fin n → ℕ) (l : List (Fin n)) : IO Unit := do
  let vs := List.finRange n
  let u := compileVectors b vs
  let wide := compileVectors (fun i => b i + 1) vs
  let mid := u.filter fun x => (vs.map x).sum == (vs.map b).sum / 2
  let ctx := s!"box {vs.map b} order {l}"
  let le := fun (x y : Fin n → ℕ) => vs.all fun i => x i ≤ y i
  let same := fun (x y : Fin n → ℕ) => vs.all fun i => x i == y i
  ensure (u.length == (box b).card && mid.length == (middle b).card) s!"enumeration {ctx}"
  for x in u do
    let (key, low) := chainCode l b x
    let rank := (vs.map x).sum
    ensure (key.sum == low && low ≤ rank && rank + low ≤ total b &&
      same (chainPoint l b key rank) x) s!"chain code {ctx}"
    let reps := mid.filter fun y => (chainCode l b y).1 == key
    ensure (reps.length == 1 && mid.all fun y =>
      ((schedule b l y).any (same x)) == ((chainCode l b y).1 == key)) s!"partition {ctx}"
  for y in mid do
    let (key, low) := chainCode l b y
    let ts := schedule b l y
    let f := probe b l y
    ensure (ts.length + 2*low == total b + 1 && ts.zipIdx.all fun (t, j) =>
      le t b && (chainCode l b t).1 == key && total t == low+j &&
      same (chainPoint l b key (low+j)) t) s!"chain ranks {ctx}"
    ensure (ts.all fun t => ts.all fun v => total t > total v || le t v) s!"chain order {ctx}"
    for z in wide do
      let price := f z
      ensure (price == f (fun i => min (z i) (b i)) && ts.all fun x =>
        (decide (f x ≤ price) == le x z)) s!"price exposure {ctx}"
    for z in mid do
      let g := probe b l z
      ensure (decide (score g {y} ≤ score g ((middle b).erase y)) == !(same z y))
        s!"essential probe {ctx}"
  if u.length ≤ 4 && wide.length ≤ 9 then
    for a in u.sublists do
      for c in wide.sublists do
        let covered := a.all fun x => c.any (le x)
        ensure (test b l a.toFinset c.toFinset == covered) s!"probe comparison {ctx}"
  else
    for y in mid do
      let rivals := wide.filter fun x => !(le y x)
      ensure (!(test b l {y} rivals.toFinset) &&
        test b l {y} (insert y rivals.toFinset)) s!"outside rivals {ctx}"

def compileChecks : IO Unit := do
  for n in [:4] do
    let vs := List.finRange n
    for b in compileVectors (fun _ => if n == 3 then 1 else 2) vs do
      let active := vs.filter fun i => b i != 0
      testCompile b vs
      testCompile b (active.reverse ++ active.reverse)

def main : IO Unit := compileChecks
