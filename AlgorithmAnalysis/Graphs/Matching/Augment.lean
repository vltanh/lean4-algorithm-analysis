module
public import AlgorithmAnalysis.Graphs.Matching.Certificates

@[expose] public section
namespace AlgorithmAnalysis.Matching
open Finset Function
variable {n : ℕ}

/- Edmonds' alternating forest. base represents contracted vertices. The
predecessor rewrites during shrink are what allow augmentation to expand
a blossom without storing an explicit recursive graph. -/
def climb (m par : Mate n) (base : Fin n → Fin n) (x : Fin n) : List (Fin n) := Id.run do
  let mut v := x
  let mut a := []
  for _ in [:n] do
    v := base v
    a := v :: a
    let some w := m v | break
    let some u := par w | break
    v := u
  return a.reverse

def mark (m par : Mate n) (base : Fin n → Fin n) (lca x y : Fin n)
    (set : SetV n) : Mate n × SetV n := Id.run do
  let mut p := par
  let mut b := set
  let mut v := x
  let mut w := y
  for _ in [:n] do
    if base v = lca then break
    let some u := m v | break
    b := insert (base v) (insert (base u) b)
    p := update p v (some w)
    w := u
    let some j := p u | break
    v := j
  return (cache p,b)

def flipPath (m par : Mate n) (x : Fin n) : Mate n := Id.run do
  let mut a := m
  let mut v := x
  for _ in [:n] do
    let some y := par v | break
    let z := a y
    a := update (update a v (some y)) y (some v)
    let some w := z | break
    v := w
  return cache a

def tree (a : Bucket.Row n) (m : Mate n) (root : Fin n) :
    Mate n × SetV n := Id.run do
  let mut p : Mate n := fun _ => none
  let mut base : Fin n → Fin n := id
  let mut seen : SetV n := {root}
  let mut q := #[root]
  for i in [:n] do
    let some x := q[i]? | break
    for y in a x do
      if base x = base y || m x == some y then continue
      if y = root || ((m y).bind p).isSome then
        let chain := climb m p base x
        let b := ((climb m p base y).find? (· ∈ chain)).getD root
        let (p₁,s₁) := mark m p base b x y ∅
        let (p₂,s₂) := mark m p₁ base b y x s₁
        p := p₂
        for z in List.finRange n do
          if base z ∈ s₂ then
            base := update base z b
            if z ∉ seen then
              seen := insert z seen
              q := q.push z
        base := cache base
      else if (p y).isNone then
        p := update p y (some x)
        let some z := m y | return (flipPath m p y,seen)
        if z ∉ seen then
          seen := insert z seen
          q := q.push z
  return (m,seen)

/-- One final pass collects the even vertices of all alternating trees. -/
def blossom (g : Graph n) : Result n := Id.run do
  let a := adj g
  let mut m : Mate n := fun _ => none
  for x in List.finRange n do
    if (m x).isNone then m := (tree a m x).1
  let mut even : SetV n := ∅
  for x in List.finRange n do
    if (m x).isNone then even := even ∪ (tree a m x).2
  return barrier g m (fun x => x ∈ even)

def augment (a : Bucket.Row n) (d : Bucket.Labels n) (goal : ℕ) :
    ℕ → Fin n → Mate n → SetV n → Bool × Mate n × SetV n
  | 0, _, m, used => (false,m,used)
  | k+1, x, m, used => Id.run do
    let mut visited := insert x used
    for y in a x do
      if y ∈ visited || d[y] != d[x].map (· + 1) then continue
      if let some z := m y then
        if z ∈ visited || d[z] != d[y].map (· + 1) then continue
        let (ok,w,v) := augment a d goal k z m visited
        visited := v
        if ok then return (true,update (update w x (some y)) y (some x),insert y visited)
      else if d[y] == some goal then
        return (true,update (update m x (some y)) y (some x),insert y visited)
    return (false,m,visited)

/-- Bipartite inputs use a symmetric adjacency predicate and a left mask.
The final alternating BFS gives a minimum vertex cover. -/
def hopcroftKarp (g : Graph n) (left : Fin n → Bool) : Result n := Id.run do
  let vs := List.finRange n
  let a := adj g
  let mut m : Mate n := fun _ => none
  for _ in [:n+1] do
    let roots := vs.filter fun x => left x && (m x).isNone
    let b := cache fun x => if left x then (a x).filter (fun y => m x != some y)
                            else (m x).toList
    let d := (Bucket.bfs b roots).1
    let mut goal := n+1
    for y in vs do
      if !left y && (m y).isNone then goal := min goal (d[y].getD (n+1))
    if n < goal then return ⟨pairs m,univ.filter fun x => left x != d[x].isSome,[]⟩
    let mut used := ∅
    for x in roots do
      let (_,w,v) := augment a d goal n x m used
      m := w
      used := v
    m := cache m
  return ⟨pairs m,∅,[]⟩

end AlgorithmAnalysis.Matching
