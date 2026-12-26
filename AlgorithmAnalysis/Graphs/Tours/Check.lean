module
public import AlgorithmAnalysis.Graphs.EdgeArray

/-! Euler trail witnesses for graphs with identified edges. -/

@[expose] public section

namespace AlgorithmAnalysis.Search
variable {n m : ℕ}

/-- A trail uses input arc indices, so parallel copies must each occur once. -/
def chain (g : EdgeArray n m) : Fin n → List (Fin m) → Bool
  | _, [] => true
  | v, e::l => g.x e == v && chain g (g.y e) l
def Euler (g : EdgeArray n m) (s : Fin n) (l : List (Fin m)) :=
  l.Perm (List.finRange m) ∧ chain g s l = true
instance (g : EdgeArray n m) (s : Fin n) (l : List (Fin m)) :
    Decidable (Euler g s l) := by unfold Euler; infer_instance

def hierholzer (g : EdgeArray n m) (s : Fin n) : List (Fin m) := Id.run do
  let mut adj := Vector.replicate n ([] : List (Fin m))
  for i in List.finRange m do adj := adj.set (g.x i) (i::adj[g.x i])
  let mut stack := [((s,none) : Fin n × Option (Fin m))]
  let mut trail := []
  for _ in [:2*m+1] do
    let (x,k)::tail := stack | break
    match adj[x] with
    | [] =>
      stack := tail
      if let some i := k then trail := i::trail
    | e::rest =>
      adj := adj.set x rest
      stack := (g.y e,some e)::stack
  return trail

def trail (g : EdgeArray n m) (s : Fin n) : Option {l // Euler g s l} :=
  let l := hierholzer g s
  if h : Euler g s l then some ⟨l,h⟩ else none
end AlgorithmAnalysis.Search
