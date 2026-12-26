module
public import Mathlib.Data.Int.Basic

/-!
# Edges with identities

An edge `e` of `EdgeArray n m` has endpoints `x e` and `y e` and signed
weight `w e`. Directed algorithms take `x` as the tail. Undirected
algorithms can use either orientation. Equal endpoints and weights
still allow different edge identities.
-/

@[expose] public section
namespace AlgorithmAnalysis

structure EdgeArray (n m : ℕ) where
  x : Fin m → Fin n
  y : Fin m → Fin n
  w : Fin m → ℤ

end AlgorithmAnalysis
