module
public import AlgorithmAnalysis.Graphs.Constraints.Models

@[expose] public section

/-! Raw binary clauses. Variables occupy the first half of the vertices,
their negations the second. Repeated literals implement unit clauses. -/
namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ}

abbrev Formula (n : ℕ) := List (Fin (n+n) × Fin (n+n))
def opposite (i : Fin (n+n)) : Fin (n+n) :=
  if h : i.val < n then hi ⟨_,h⟩ else lo ⟨i.val-n,by omega⟩

theorem halves (i : Fin (n+n)) : ∃ x : Fin n, i = lo x ∨ i = hi x := by
  by_cases h : i.val < n
  · exact ⟨⟨_,h⟩,.inl rfl⟩
  · exact ⟨⟨i.val-n,by omega⟩,.inr (Fin.ext (by simp [hi]; omega))⟩

@[simp] theorem opposite_lo (x : Fin n) : opposite (lo x) = hi x := by
  simp [opposite,lo]
@[simp] theorem opposite_hi (x : Fin n) : opposite (hi x) = lo x := by
  simp [opposite,hi]
@[simp] theorem opposite_twice (x : Fin (n+n)) : opposite (opposite x) = x := by
  obtain ⟨i,rfl|rfl⟩ := halves x <;> simp

@[simp] theorem bit_lo (p : Fin n → Bool) (x : Fin n) : bit p (lo x) = p x := by
  simp [bit,lo]
@[simp] theorem bit_hi (p : Fin n → Bool) (x : Fin n) : bit p (hi x) = !(p x) := by
  simp [bit,hi]
@[simp] theorem bit_opp (p : Fin n → Bool) (i : Fin (n+n)) :
    bit p (opposite i) = !(bit p i) := by
  obtain ⟨x,rfl|rfl⟩ := halves i <;> simp

def Holds (f : Formula n) (p : Fin n → Bool) :=
  ∀ i j, (i,j) ∈ f → bit p i = true ∨ bit p j = true

def implication (f : Formula n) : Row (n+n) :=
  cache fun i => (List.finRange (n+n)).filter fun j =>
    (opposite i,j) ∈ f ∨ (j,opposite i) ∈ f

theorem edge_iff (f : Formula n) (i j : Fin (n+n)) :
    j ∈ implication f i ↔ (opposite i,j) ∈ f ∨ (j,opposite i) ∈ f := by
  simp [implication,cache_at]
theorem dual_edges (f : Formula n) : paired (implication f) opposite := by
  refine ⟨opposite_twice,fun i j h => ?_⟩
  simpa only [edge_iff,opposite_twice,or_comm] using h

theorem holds_iff (f : Formula n) (p : Fin n → Bool) :
    Holds f p ↔ Model (implication f) opposite (bit p) := by
  constructor
  · intro ok
    refine ⟨bit_opp p,fun i j e t => ?_⟩
    rcases (edge_iff f i j).mp e with h|h
    · simpa [t] using ok _ _ h
    · simpa [t] using ok _ _ h
  · intro m i j e
    by_cases h : bit p i = true
    · exact .inl h
    exact .inr (m.2 (opposite i) j ((edge_iff f _ _).mpr (.inl (by simpa using e)))
      (by simp [h]))

theorem restrict_model {f : Formula n} {q : Fin (n+n) → Bool}
    (h : Model (implication f) opposite q) : Holds f (fun x => q (lo x)) := by
  have k : bit (fun x => q (lo x)) = q := by
    funext i
    obtain ⟨x,rfl|rfl⟩ := halves i
    · simp
    · simpa using (h.1 (lo x)).symm
  rw [holds_iff,k]
  exact h

theorem satisfiable_iff (f : Formula n) :
    (∃ p, Holds f p) ↔ ∀ i, ¬ strong (implication f) i (opposite i) :=
  ⟨fun ⟨p,h⟩ => (model_iff (dual_edges f)).mp ⟨_,(holds_iff f p).mp h⟩,
    fun ok => ⟨_,restrict_model (valuation_model (dual_edges f) ok)⟩⟩

/-- Arbitrary implication and complement data also reduce to binary
clauses, even when the supplied complement map is not involutive. -/
def encode (a : Row n) (inv : Fin n → Fin n) : Formula n :=
  (List.finRange n).flatMap fun i =>
    (lo i,lo (inv i)) :: (hi i,hi (inv i)) :: (a i).map fun j => (hi i,lo j)

theorem encode_iff (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) :
    Holds (encode a inv) p ↔ Model a inv p := by
  constructor
  · intro h
    constructor
    · intro i
      have u := h (lo i) (lo (inv i)) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩)
      have v := h (hi i) (hi (inv i)) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩)
      cases h1 : p i <;> cases h2 : p (inv i) <;> simp_all
    · intro i j e t
      have u := h (hi i) (lo j) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,e,rfl⟩))⟩)
      simpa [t] using u
  · intro h i j e
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp e
    simp only [List.mem_cons,List.mem_map,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨y,z,rfl,rfl⟩
    · simp [h.1]
    · simp [h.1]
    · cases t : p x with
      | false => simp [t]
      | true => simp [h.2 x y z t]
end AlgorithmAnalysis.Search
