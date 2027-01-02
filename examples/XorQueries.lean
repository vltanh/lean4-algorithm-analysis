module
public import AlgorithmAnalysis.Arithmetic.XorBasis
public import AlgorithmAnalysis.Advanced.XorSubarray
public meta import AlgorithmAnalysis.Arithmetic.XorBasis
public meta import AlgorithmAnalysis.Advanced.XorSubarray

/-! # Subsets, individual words and intervals under XOR -/
@[expose] public section
namespace XorQueries
open AlgorithmAnalysis

def words := [7,13,10,3]
def basis := XorBasis.build 4 words

/- Since 7 XOR 13 is 10, the first three words are dependent. -/
#guard XorBasis.pivots basis.value == [10,7,3]
#guard XorBasis.rank basis.value == 3
#guard (XorBasis.distinct 4 words).value == 8
#guard (XorBasis.contains basis.value 13).value
#guard !(XorBasis.contains basis.value 15).value

/- The subset consisting of 13 and 3 attains 14. The largest
contiguous XOR is attained by the singleton interval containing 13. -/
#guard (XorBasis.maximum 4 words).value == 14
#guard (XorSubarray.maximum 4 words).value == 13
#guard (XorSubarray.maximum 4 words).cost == 40

/- The trie matches 5 to 10, giving 15. The same choice works when
the query has an extra high bit. -/
def trie := XorTrie.build 4 7 [13,10,3]
#guard trie.cost == 16
#guard (XorTrie.query trie.value 5).value == 15
#guard (XorTrie.query trie.value 21).value == 31

example (x : ℕ) :
    ∃ y ∈ words, (XorTrie.query trie.value x).value = x ^^^ y :=
  (XorTrie.answers (w := 4) (x := 7) (xs := [13,10,3]) (by simp) x).witness

end XorQueries
