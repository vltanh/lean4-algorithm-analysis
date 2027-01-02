module
public import AlgorithmAnalysis.Advanced.NumberTransform
public import Mathlib.Algebra.Field.ZMod
public meta import AlgorithmAnalysis.Advanced.NumberTransform
public meta import Mathlib.Algebra.Field.ZMod

/-! # Polynomial multiplication modulo a prime -/
@[expose] public section
namespace ResidueTransform
open AlgorithmAnalysis.NumberTransform
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem root : IsPrimitiveRoot (3 : ZMod 17) (2^4) := primitive (by decide) (by decide)

/- The coefficients of (1 + 2x + 3x²)(2 + 3x) fit in a transform of
length four. Squaring 3 twice gives a primitive fourth root. -/
def left : Fin 3 → ZMod 17 := fun i => i.val+1
def right : Fin 2 → ZMod 17 := fun i => i.val+2
#guard (descend (3 : ZMod 17) 2).value == 13
#guard List.ofFn (polynomial 4 3 left right).value == [2,7,12,9]
#guard (polynomial 4 3 left right).cost == 28

example (i : Fin 4) :
    (polynomial 4 3 left right).value i =
      ∑ j ∈ Finset.range (i.val+1), pad left j * pad right (i.val-j) :=
  polynomial_spec root (by decide) left right i

/- Modulo x² − 1, the coefficients at degrees two and three wrap around. -/
def folded := convolve 1 (-1 : ZMod 17) (fun i => if i = 0 then 4 else 2) (pad right)
#guard List.ofFn folded.value == [14,16]

example (x : ℕ → ZMod 17) (i : Fin 16) :
    (inverse 4 3 (ntt 4 3 x).value).value i = x i := roundtrip root x i

end ResidueTransform
