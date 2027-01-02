module
public import AlgorithmAnalysis.Advanced.GameOutcomes
public import AlgorithmAnalysis.Advanced.GameTable
public import AlgorithmAnalysis.DynamicProgramming.Grundy
public meta import AlgorithmAnalysis.Advanced.GameOutcomes
public meta import AlgorithmAnalysis.Advanced.GameTable
public meta import AlgorithmAnalysis.DynamicProgramming.Grundy

/-! # Winning moves, draws and Grundy labels -/
@[expose] public section
namespace Games
open AlgorithmAnalysis

/- A zero XOR leaves no winning move. -/
#guard (Grundy.nim [2,3,1]).value == 0
#guard (Grundy.nim [3,3,4]).value == 4
#guard (Grundy.mex [2,0,0,1]).value == 3
#guard (Grundy.mex [0,1,2]).cost == 4

#guard (Grundy.strategy [2,3,1]).value == none
#guard (Grundy.strategy [2,3,1]).cost == 6
#guard (Grundy.strategy [3,3,4]).value == some [3,3,0]
#guard (Grundy.strategy [3,1]).value == some [1,1]

/- In a descending game, each option already has a label when the
next row is filled. All smaller labels occur in the complete graph. -/
#guard (GameTable.table GameTable.full 5).value == #v[0,1,2,3,4]
#guard (GameTable.table GameTable.full 5).cost == 15
#guard (GameTable.table (fun _ => []) 5).cost == 5

example (n : ℕ) (x : Fin n) :
    (Retrograde.solve (Retrograde.edgesOf GameTable.full n)).value[x].outcome = .loss ↔
      (GameTable.table GameTable.full n).value[x] = 0 :=
  Retrograde.table_agrees GameTable.full x

/- Vertex 3 can keep playing by looping, or hand the opponent a win
at 1. Vertex 5 can choose between a draw at 4 and a win via 2. -/
def arena : Retrograde.Edges 6 := [(1,0),(1,0),(2,1),(3,3),(3,1),(4,3),(5,4),(5,2)]
def game := Retrograde.strategy arena

#guard (game.value.1.map Retrograde.Mark.outcome) == #v[.loss,.win,.loss,.draw,.draw,.win]
#guard game.value.2 2 == none
#guard game.value.2 3 == some 3
#guard game.value.2 4 == some 3
#guard game.value.2 5 == some 2
#guard game.cost == 6 + 4 * arena.length - 3

end Games
