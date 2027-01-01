module
public import AlgorithmAnalysis.Sequences.Majority
public meta import AlgorithmAnalysis.Sequences.Majority

/-! # Checking a candidate on the original ballots

Use `vote` to keep a candidate in a single pass. Use `solve` when there
might be no majority and the ballots can be read again.
-/
@[expose] public section
namespace Ballots
open AlgorithmAnalysis.Majority

def splitVote := ["red", "green", "blue"]
def clearVote := ["red", "blue", "blue"]

#eval vote splitVote
#eval solve splitVote
#eval solve clearVote
#guard (vote splitVote).value == (vote clearVote).value
#guard (solve splitVote).value == none
#guard (solve clearVote).value == some "blue"
#guard (solve ["red", "blue"]).cost == 1

theorem wins {xs : List String} {color : String}
    (h : xs.length < 2 * xs.count color) : (solve xs).value = some color :=
  (solve_iff xs color).mpr h

end Ballots
