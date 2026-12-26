module
public import AlgorithmAnalysis.Graphs.Paths.Relaxation
public meta import AlgorithmAnalysis.Graphs.Paths.Relaxation
public import AlgorithmAnalysis.Graphs.Rules
public meta import AlgorithmAnalysis.Graphs.Rules

@[expose] public section

/-! A client batches reachability queries on an arbitrary indexed relation. -/
open AlgorithmAnalysis AlgorithmAnalysis.Bounds AlgorithmAnalysis.Bucket

namespace Example
variable {V : Type} {n : ℕ} {r : V → V → Prop} {e : V ≃ Fin n} {a : Row n}

def many (e : V ≃ Fin n) (a : Row n) (qs : List (V × V)) :=
  Measured.batch (fun p => query e a p.1 p.2) qs

theorem many_spec (h : Represents e a r) (qs : List (V × V)) :
    (many e a qs).Ensures (qs.length * (1 + arcs ⟨a, fun _ => []⟩))
      (List.Forall₂ (fun p yes => yes = true ↔ Relation.ReflTransGen r p.1 p.2) qs) := by
  let b := 1 + arcs ⟨a, fun _ => []⟩
  have cost : (qs.map (fun _ => b)).sum = qs.length * b := by
    simp
  rw [← cost]
  exact Measured.batch_spec _ qs _ _ fun p _ => h.query_spec p.1 p.2

def sample : Row 3 := fun v => if v = 0 then [1,1] else if v = 1 then [2] else []
def answers := many (Equiv.refl _) sample [(0,2),(2,0),(1,1)]

#guard answers.value == [true, false, true]
#guard answers.cost == 7

/-- Repeated requests for row zero leave row one available for another phase. -/
def phase := Expansion.run sample (fun s _ v => v :: s) {0,1,2} [] [0,0,2]
#guard phase.value == ({1}, [1,1])
#guard phase.cost == 5

/-- Vertex order s, a, b, t, f, u in the signed-path example. -/
def signedGraph : Closure.Input 6 := fun x y =>
  match x.val, y.val with
  | 0, 1 => some 2
  | 1, 2 => some (-3)
  | 2, 1 => some 1
  | 2, 3 => some 1
  | 0, 4 => some 4
  | _, _ => none

def signedAnswer := pricedSigned Unit 2 3 signedGraph 0

#guard (List.finRange 6).map signedAnswer.value ==
  [.val 0, .neg, .neg, .neg, .val 4, .inf]
#guard (signed signedGraph 0).cost == 30
#guard pops signedGraph 0 == 6
#guard signedAnswer.cost == 78

end Example
