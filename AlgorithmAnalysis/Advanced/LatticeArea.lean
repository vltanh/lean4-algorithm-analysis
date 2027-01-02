module
public import AlgorithmAnalysis.Advanced.LatticePolygon
public import AlgorithmAnalysis.Arithmetic.Euclid

/-!
# Counting interior and boundary lattice points

Read the vertices in cyclic order. The closing edge contributes both its
determinant and its gcd. The triangulation occurs only in the proof.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lattice
open Taxicab Measured
variable {ps : List Point} {P : Set Point} {H : ℕ}

def trace (first : Point) : Point → List Point → List Edge
  | a, [] => [(a,first)]
  | a, b::bs => (a,b)::trace first b bs

def outline : List Point → List Edge
  | [] => []
  | p::ps => trace p p ps

theorem trace_spec (a b : Point) (ps : List Point) :
    signed (trace a b ps) = (edges a b ps).value ∧
    (trace a b ps).length = ps.length+1 := by
  induction ps generalizing b with
  | nil => simp [signed,trace,edges]
  | cons p ps ih =>
    obtain ⟨v,c⟩ := ih p
    simp only [trace, edges, Measured.bind, Measured.map, tick_value, List.length_cons, c]
    simp [signed] at v ⊢
    exact v

theorem outline_spec (ps : List Point) :
    (shoelace ps).value = signed (outline ps) ∧
    (shoelace ps).cost = ps.length ∧ (outline ps).length = ps.length := by
  cases ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps =>
    obtain ⟨v,c⟩ := trace_spec p p ps
    exact ⟨v.symm, (shoelace_spec p p ps).2, c⟩

def rise (e : Edge) := (e.2.2-e.1.2).natAbs

def measure (e : Edge) := Euclid.compute (e.2.1-e.1.1).natAbs (rise e)

def boundarySize (es : List Edge) := (batch measure es).map List.sum

theorem boundary_value (es : List Edge) : (boundarySize es).value = perimeter es := by
  simp [boundarySize, Measured.map, (batch_exact _ _).1, measure, Euclid.value, steps,
    Int.gcd_def, perimeter, rise]

theorem boundary_cost (es : List Edge) :
    (boundarySize es).cost = (es.map fun e => (measure e).cost).sum :=
  (batch_exact _ _).2

theorem boundary_bound {es : List Edge} (bound : ∀ e ∈ es, rise e ≤ H) :
    (boundarySize es).cost ≤ es.length * (2*Nat.log 2 H+1) := by
  rw [boundary_cost]
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp bound
    have step : (measure e).cost ≤ 2*Nat.log 2 (rise e)+1 := (Euclid.compute_spec _ _).1
    have le := Nat.log_mono_right (b := 2) a
    have := ih b
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

inductive Operation | determinant | remainder

def latticePoints (ps : List Point) :=
  ((shoelace ps).reprice Operation 1).bind fun area =>
    ((boundarySize (outline ps)).reprice Operation 1).map fun b =>
      ((area.natAbs+2-b)/2,b)

theorem latticePoints_spec (t : Polygon (outline ps) P) :
    (latticePoints ps).value = ((interior (outline ps) P).ncard, (boundary (outline ps)).ncard) := by
  obtain ⟨pick,b⟩ := pick_abs t
  rw [← Int.natCast_natAbs] at pick
  simp only [latticePoints, Measured.bind, Measured.map, reprice, (outline_spec ps).1,
    boundary_value, b, Prod.mk.injEq, and_true]
  omega

theorem latticePoints_cost (ps : List Point) :
    (latticePoints ps).cost = ps.length + ((outline ps).map fun e => (measure e).cost).sum := by
  simp only [latticePoints, Measured.bind, Measured.map, reprice, one_mul,
    (outline_spec ps).2.1, boundary_cost]

theorem latticePoints_bound (bound : ∀ e ∈ outline ps, rise e ≤ H) :
    (latticePoints ps).cost ≤ ps.length*(2*Nat.log 2 H+2) := by
  have h := boundary_bound bound
  rw [(outline_spec ps).2.2] at h
  rw [latticePoints_cost, ← boundary_cost, Nat.mul_succ]
  omega

/-- A diagonal with positively oriented triangles on opposite sides
certifies a quadrilateral, including one with a reflex vertex. -/
theorem quadrilateral {a b c d : Point} (left : 0 < triangle c a b) (right : 0 < triangle a c d) :
    Triangulates (outline [a,b,c,d]) (closed c a b ∪ closed a c d) := by
  refine Triangulates.glue (.base left) (.base right) ?_
  rintro p ⟨u,v⟩
  have le := v.1
  rw [turn] at le
  exact (edge left).mp ⟨u,le_antisymm (by omega) u.1⟩

end AlgorithmAnalysis.Lattice
