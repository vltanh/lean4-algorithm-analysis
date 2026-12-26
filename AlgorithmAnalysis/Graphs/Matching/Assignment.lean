module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! Minimum cost perfect assignment with signed integer costs.
Potentials certify the answer against all permutations. -/
namespace AlgorithmAnalysis.Assignment
open Finset
variable {n : ℕ}
abbrev Cost (n : ℕ) := Fin n → Fin n → ℤ
structure Answer (n : ℕ) where
  row : Fin n → Fin n
  u : Fin n → ℤ
  v : Fin n → ℤ

def total (c : Cost n) (p : Fin n → Fin n) := ∑ i, c i (p i)
def Perm (p : Fin n → Fin n) := ∀ i j, p i = p j → i = j
def Tight (c : Cost n) (a : Answer n) :=
  Perm a.row ∧ (∀ i j, a.u i + a.v j ≤ c i j) ∧
  (∀ i, a.u i + a.v (a.row i) = c i (a.row i))
instance (c : Cost n) (a : Answer n) : Decidable (Tight c a) := by
  unfold Tight Perm; infer_instance

theorem price (a : Answer n) {p : Fin n → Fin n} (h : Perm p) :
    ∑ i, (a.u i + a.v (p i)) = ∑ i, a.u i + ∑ j, a.v j := by
  rw [sum_add_distrib]
  congr 1
  exact sum_bijective p (Finite.injective_iff_bijective.mp
    (fun _ _ e => h _ _ e)) (by simp) (by simp)

def Optimal (c : Cost n) (a : Answer n) :=
  Perm a.row ∧ ∀ p, Perm p → total c a.row ≤ total c p
theorem verified {c : Cost n} {a : Answer n} (h : Tight c a) : Optimal c a := by
  refine ⟨h.1,fun p e => ?_⟩
  unfold total
  simp_rw [← h.2.2]
  rw [price a h.1,← price a e]
  exact sum_le_sum fun i _ => h.2.1 i (p i)

/-- Column 0 is the alternating-tree root. All other indices are one-based.
There is no infinity sentinel in the cost domain. -/
def hungarian (c : Cost n) : Answer n := Id.run do
  let zero := Array.replicate (n+1) (0 : ℤ)
  let mut u := zero
  let mut v := zero
  let mut p := Array.replicate (n+1) 0
  let mut prev := p
  for i in [1:n+1] do
    p := p.set! 0 i
    let mut j := 0
    let mut used := Array.replicate (n+1) false
    let mut slack := zero
    for _ in [:n] do
      used := used.set! j true
      let x := p[j]!
      let mut next := 0
      for y in List.finRange n do
        let k := y.val + 1
        if !used[k]! then
          let w := (if h : x-1 < n then c ⟨x-1,h⟩ y else 0) - u[x]! - v[k]!
          if j = 0 || w < slack[k]! then
            slack := slack.set! k w
            prev := prev.set! k j
          if next = 0 || slack[k]! < slack[next]! then next := k
      let delta := slack[next]!
      for k in [:n+1] do
        if used[k]! then
          u := u.set! p[k]! (u[p[k]!]! + delta)
          v := v.set! k (v[k]! - delta)
        else slack := slack.set! k (slack[k]! - delta)
      j := next
      if p[j]! = 0 then break
    for _ in [:n] do
      if j = 0 then break
      let b := prev[j]!
      p := p.set! j p[b]!
      j := b
  let mut row := Array.replicate (n+1) 0
  for j in [1:n+1] do row := row.set! p[j]! (j-1)
  return ⟨cache (fun i => if h : row[i.val+1]! < n then ⟨_,h⟩ else i),
    fun i => u[i.val+1]!,fun i => v[i.val+1]!⟩

def solve (c : Cost n) : Option {a : Answer n // Optimal c a} :=
  let r := hungarian c
  if h : Tight c r then some ⟨r,verified h⟩ else none
end AlgorithmAnalysis.Assignment
