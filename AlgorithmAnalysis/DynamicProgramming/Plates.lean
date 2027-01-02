module
public import AlgorithmAnalysis.Core.History
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Completion time for uniformly chosen plates

A state records plates holding one, two and three pieces. A draw
from an empty plate leaves the state unchanged. Eliminating this
self-transition gives an exact rational recursion on remaining
pieces. The table fills feasible triples in lexicographic order of
the counts of triples, pairs and singletons.
-/

@[expose] public section
namespace AlgorithmAnalysis.Plates
open Measured Finset

structure State where
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq, Repr

def empty : State := ⟨0,0,0⟩
def State.live (s : State) := s.one+s.two+s.three
def State.pieces (s : State) := s.one+2*s.two+3*s.three

def State.eatOne (s : State) :=
  if s.one = 0 then empty else ⟨s.one-1,s.two,s.three⟩

def State.eatTwo (s : State) :=
  if s.two = 0 then empty else ⟨s.one+1,s.two-1,s.three⟩

def State.eatThree (s : State) :=
  if s.three = 0 then empty else ⟨s.one,s.two+1,s.three-1⟩

theorem live_next (s : State) :
    s.eatOne.live ≤ s.live ∧ s.eatTwo.live ≤ s.live ∧ s.eatThree.live ≤ s.live := by
  simp only [State.eatOne,State.eatTwo,State.eatThree,State.live,empty]
  split_ifs <;> simp only <;> omega

theorem pieces_next {s : State} (h : s.live ≠ 0) :
    s.eatOne.pieces < s.pieces ∧ s.eatTwo.pieces < s.pieces ∧ s.eatThree.pieces < s.pieces := by
  unfold State.live at h
  simp only [State.eatOne,State.eatTwo,State.eatThree,State.pieces,empty]
  split_ifs <;> simp only <;> omega

def update (n : ℕ) (s : State) (a b c : ℚ) :=
  if s.live = 0 then 0 else (n+s.one*a+s.two*b+s.three*c)/s.live

def time (n : ℕ) (s : State) : ℚ :=
  if _h : s.live = 0 then 0 else
    update n s (time n s.eatOne) (time n s.eatTwo) (time n s.eatThree)
termination_by s.pieces
decreasing_by
  · exact (pieces_next _h).1
  · exact (pieces_next _h).2.1
  · exact (pieces_next _h).2.2

theorem time_eq (n : ℕ) (s : State) :
    time n s = update n s (time n s.eatOne) (time n s.eatTwo) (time n s.eatThree) := by
  rw [time]
  split
  · simp [update, *]
  · rfl

theorem nonneg (n : ℕ) (s : State) : 0 ≤ time n s := by
  rw [time]
  split
  · exact le_rfl
  next ne =>
    have a := nonneg n s.eatOne
    have b := nonneg n s.eatTwo
    have c := nonneg n s.eatThree
    rw [update,ite_eq_right ne]
    positivity
termination_by s.pieces
decreasing_by
  · exact (pieces_next (s := s) (by assumption)).1
  · exact (pieces_next (s := s) (by assumption)).2.1
  · exact (pieces_next (s := s) (by assumption)).2.2

inductive Work where | state
abbrev Row := ℕ → ℚ
abbrev Plane := ℕ → Row

def access {α : Type} [Inhabited α] {k : ℕ} (v : Vector α k) (i : ℕ) :=
  v[i]?.getD default

theorem get {α : Type} [Inhabited α] {k i : ℕ} (v : Vector α k) (lt : i < k) :
    access v i = v[i] := by rw [access,Vector.getElem?_eq_getElem lt,Option.getD_some]

def cell (n c b : ℕ) (plane : Plane) (row : Row) (a : ℕ) (v : Vector ℚ a) :=
  tick Work (update n ⟨a,b,c⟩ (access v (a-1)) (row (a+1)) (plane (b+1) a))

def line (n c : ℕ) (plane : Plane) (b : ℕ) (v : Vector Row b) :=
  (fill (cell n c b plane (access v (b-1))) (n-c-b+1)).map access

def layer (n c : ℕ) (v : Vector Plane c) :=
  (fill (line n c (access v (c-1))) (n-c+1)).map access

def table (n : ℕ) := (fill (layer n) (n+1)).map access

def solve (n : ℕ) (s : State) := (table n).map (fun v => v s.three s.two s.one)

def Cell (n c b a : ℕ) (v : ℚ) := a+b+c ≤ n → v = time n ⟨a,b,c⟩
def Line (n c b : ℕ) (r : Row) := ∀ a, Cell n c b a (r a)
def Layer (n c : ℕ) (p : Plane) := ∀ b, Line n c b (p b)

theorem cell_spec (n c : ℕ) (v : Vector Plane c) (earlier : Entries (Layer n) v)
    (b : ℕ) (u : Vector Row b) (rows : Entries (Line n c) u)
    (a : ℕ) (t : Vector ℚ a) (prior : Entries (Cell n c b) t) :
    Cell n c b a (cell n c b (access v (c-1)) (access u (b-1)) a t).value := by
  intro legal
  let s : State := ⟨a,b,c⟩
  have one : (a : ℚ)*access t (a-1) = a*time n s.eatOne := by
    by_cases zero : a = 0
    · simp [zero]
    · have lt : a-1 < a := by omega
      rw [get _ lt,prior _ lt (by omega)]
      simp [s,State.eatOne,zero]
  have two : (b : ℚ)*access u (b-1) (a+1) = b*time n s.eatTwo := by
    by_cases zero : b = 0
    · simp [zero]
    · have lt : b-1 < b := by omega
      rw [get _ lt,rows _ lt (a+1) (by omega)]
      simp [s,State.eatTwo,zero]
  have three : (c : ℚ)*access v (c-1) (b+1) a = c*time n s.eatThree := by
    by_cases zero : c = 0
    · simp [zero]
    · have lt : c-1 < c := by omega
      rw [get _ lt,earlier _ lt (b+1) a (by omega)]
      simp [s,State.eatThree,zero]
  rw [time_eq]
  simp only [cell,tick,update,one,two,three]
  rfl

theorem line_spec (n c : ℕ) (v : Vector Plane c) (earlier : Entries (Layer n) v)
    (b : ℕ) (u : Vector Row b) (rows : Entries (Line n c) u) :
    let z := line n c (access v (c-1)) b u
    z.cost = n-c-b+1 ∧ Line n c b z.value := by
  obtain ⟨price,valid⟩ := fill_exact (cell n c b (access v (c-1)) (access u (b-1)))
    (Cell n c b) (fun _ => 1)
    (fun i t ok => ⟨rfl,cell_spec n c v earlier b u rows i t ok⟩) (n-c-b+1)
  refine ⟨by simpa [line,Measured.map] using price,?_⟩
  intro a legal
  have lt : a < n-c-b+1 := by omega
  dsimp only [line,Measured.map]
  rw [get _ lt]
  exact valid a lt legal

theorem triangle (m : ℕ) :
    (∑ b ∈ range (m+1), (m-b+1)) = (m+2).choose 2 := by
  have e := sum_range_reflect (fun i => i+1) (m+1)
  rw [Nat.add_sub_cancel] at e
  rw [e]
  simpa using Nat.sum_range_add_choose m 1

theorem tetrahedron (n : ℕ) :
    (∑ c ∈ range (n+1), (n-c+2).choose 2) = (n+3).choose 3 := by
  have e := sum_range_reflect (fun i => (i+2).choose 2) (n+1)
  rw [Nat.add_sub_cancel] at e
  rw [e]
  simpa using Nat.sum_range_add_choose n 2

theorem layer_spec (n c : ℕ) (v : Vector Plane c) (earlier : Entries (Layer n) v) :
    let z := layer n c v
    z.cost = (n-c+2).choose 2 ∧ Layer n c z.value := by
  obtain ⟨price,valid⟩ := fill_exact (line n c (access v (c-1)))
    (Line n c) (fun b => n-c-b+1) (line_spec n c v earlier) (n-c+1)
  rw [triangle] at price
  refine ⟨price,?_⟩
  intro b a legal
  have lt : b < n-c+1 := by omega
  dsimp only [layer,Measured.map]
  rw [get _ lt]
  exact valid b lt a legal

theorem table_spec (n : ℕ) :
    let z := table n
    z.cost = (n+3).choose 3 ∧ ∀ c, Layer n c (z.value c) := by
  obtain ⟨price,valid⟩ := fill_exact (layer n) (Layer n)
    (fun c => (n-c+2).choose 2) (layer_spec n) (n+1)
  rw [tetrahedron] at price
  refine ⟨price,?_⟩
  intro c b a legal
  have lt : c < n+1 := by omega
  dsimp only [table,Measured.map]
  rw [get _ lt]
  exact valid c lt b a legal

theorem solve_spec (n : ℕ) (s : State) (legal : s.live ≤ n) :
    (solve n s).value = time n s ∧ (solve n s).cost = (n+3).choose 3 :=
  ⟨(table_spec n).2 s.three s.two s.one legal,(table_spec n).1⟩

/-- Single portions give the waiting time for collecting distinct labels. -/
theorem singles (n a : ℕ) :
    time n ⟨a,0,0⟩ = n * ∑ i ∈ range a, (1 : ℚ)/((i : ℚ)+1) := by
  induction a with
  | zero => simp [time_eq n ⟨0,0,0⟩,update,State.live]
  | succ a ih =>
    rw [time_eq,update]
    simp only [State.live,Nat.succ_ne_zero,ite_false,Nat.cast_zero,zero_mul,
      add_zero,State.eatOne,Nat.add_sub_cancel,ih,sum_range_succ,Nat.cast_succ]
    have pos : (a : ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

end AlgorithmAnalysis.Plates
