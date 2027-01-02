module
public import AlgorithmAnalysis.Graphs.Constraints.Horn
public meta import AlgorithmAnalysis.Graphs.Constraints.Horn

/-! # Which tasks are enabled by the available inputs?

A rule fires when every input in its body is available. A cycle needs
a starting fact. A rule with no conclusion describes a conflict.
-/
@[expose] public section
namespace Prerequisites
open AlgorithmAnalysis.Horn

def rules : List (Clause String) :=
  [⟨[], some "data"⟩,
   ⟨["data"], some "chart"⟩,
   ⟨["chart", "review"], some "report"⟩,
   ⟨["draft"], some "review"⟩,
   ⟨["review"], some "draft"⟩]

def ready := (⟨[], some "draft"⟩ : Clause String) :: rules
def conflict := (⟨["report"], none⟩ : Clause String) :: ready

def enabled (cs : List (Clause String)) :=
  let tasks := cs.filterMap Clause.head
  (solve cs).map fun answer =>
    answer.map fun s => tasks.eraseDups.filter (fun x => x ∈ s)

#eval enabled rules
#eval enabled ready
#eval enabled conflict
#guard (solve rules).value == some ({"data", "chart"} : Finset String)
#guard (solve ready).value.any (fun s => decide ("report" ∈ s))
/- Propagating the absent conclusion marks the conflict. -/
#guard none ∈ (AlgorithmAnalysis.Forward.closure (program conflict)).value
#guard (solve conflict).value == none
#guard (solve ready).cost == 2 * size ready
#guard (solve rules).cost < 2 * size rules

/-- A repeated premise is indexed twice. One known fact satisfies both positions. -/
def repeated : List (Clause String) :=
  [⟨[], some "data"⟩, ⟨["data", "data"], some "chart"⟩]

#guard (solve repeated).value == some ({"data", "chart"} : Finset String)
#guard (solve repeated).cost == 8

/-- Once forced, a task belongs to every feasible plan. -/
theorem forced {cs : List (Clause String)} {s : Finset String} {x : String}
    (answer : (solve cs).value = some s) (active : x ∈ s)
    (plan : Set String) (valid : Holds cs plan) : x ∈ plan :=
  (least answer).2 plan valid active

end Prerequisites
