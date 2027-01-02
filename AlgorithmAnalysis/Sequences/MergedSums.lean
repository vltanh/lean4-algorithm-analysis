module
public import AlgorithmAnalysis.Sequences.CountJoin

/-!
# Meet in the middle with ordered generation

Each extension merges the current list with a translated copy. Rows with
equal keys combine their positional multiplicities. Using negative shifts
on the left generates the complements in increasing order, ready for a
linear join against the right half.
-/

@[expose] public section
namespace AlgorithmAnalysis.MergedSums
open Measured CountJoin SubsetSum

def shift (d : ℤ) (xs : List Row) : List Row := xs.map fun p => (d+p.1,p.2)

theorem ordered_shift {xs : List Row} (o : Ordered xs) (d : ℤ) :
    Ordered (shift d xs) :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h => Int.add_lt_add_left h d) o)

theorem eval_shift (f : ℤ → ℕ) (d : ℤ) (xs : List Row) :
    eval f (shift d xs) = eval (fun k => f (d+k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change eval f ((d+p.1,p.2) :: shift d xs) = _
    rw [eval,ih]
    rfl

def grow (step : ℤ → ℤ) (s : ℤ) : List ℤ → Measured Probe (List Row)
  | [] => .pure [(s,1)]
  | x::xs => (grow step s xs).bind fun a => merge a (shift (step x) a)

def budget (n : ℕ) := 2 * 2^n - (n+2)

theorem budget_eq (n : ℕ) : budget n + (n+2) = 2 * 2^n := by
  have b : n+1 ≤ 2^n := Nat.lt_two_pow_self
  unfold budget
  omega

theorem budget_succ (n : ℕ) : budget (n+1) = budget n + (2^(n+1)-1) := by
  have := budget_eq n
  have eq := budget_eq (n+1)
  rw [Nat.pow_succ] at eq ⊢
  omega

theorem grow_spec (step : ℤ → ℤ) (s : ℤ) (xs : List ℤ) :
    let z := grow step s xs
    Ordered z.value ∧ z.value.length ≤ 2^xs.length ∧ z.cost ≤ budget xs.length := by
  induction xs with
  | nil => exact ⟨List.pairwise_singleton _ _,le_rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨o,l,c⟩ := ih
    obtain ⟨ok,n,k,_⟩ := merge_spec o (ordered_shift o (step x))
    simp only [shift,List.length_map] at n k
    simp only [grow,Measured.bind,List.length_cons,budget_succ,Nat.pow_succ]
    exact ⟨ok,by unfold shift; omega,by unfold shift; omega⟩

theorem eval_cons (step : ℤ → ℤ) (s : ℤ) (x : ℤ) (xs : List ℤ) (f : ℤ → ℕ) :
    eval f (grow step s (x::xs)).value = eval f (grow step s xs).value +
      eval (fun k => f (step x + k)) (grow step s xs).value := by
  have o := (grow_spec step s xs).1
  simp only [grow, Measured.bind]
  rw [(merge_spec o (ordered_shift o _)).weights, eval_shift]

theorem translated (step : ℤ → ℤ) (s d : ℤ) (xs : List ℤ) (f : ℤ → ℕ) :
    eval (fun k => f (d+k)) (grow step s xs).value = eval f (grow step (d+s) xs).value := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [eval_cons, eval_cons step (d+s), ih f, ← ih (fun k => f (step x + k))]
    simp only [Int.add_left_comm d (step x)]

theorem grow_mass (g : ℤ) (xs : List ℤ) :
    mass g (grow id 0 xs).value = ways xs g := by
  induction xs generalizing g with
  | nil => simp [mass,grow,eval,Measured.pure,ways,eq_comm]
  | cons x xs ih =>
    unfold mass
    rw [eval_cons,ways, ← ih g, ← ih (g-x)]
    simp [mass,show ∀ a : ℤ, x+a=g ↔ a=g-x by intro; omega]

theorem complements (xs ys : List ℤ) (g : ℤ) :
    overlap (grow Neg.neg g xs).value (grow id 0 ys).value = ways (xs ++ ys) g := by
  induction xs generalizing g with
  | nil => simp [overlap,eval,grow,Measured.pure,grow_mass]
  | cons x xs ih =>
    rw [List.cons_append,ways,← ih,← ih]
    unfold overlap
    rw [eval_cons,translated Neg.neg g (-x) xs (fun k => mass k (grow id 0 ys).value)]
    rw [show -x+g = g-x by omega]

def meet (xs ys : List ℤ) (g : ℤ) : Measured Probe ℕ :=
  (grow Neg.neg g xs).bind fun left =>
  (grow id 0 ys).bind fun right =>
  join left right

theorem meet_spec (xs ys : List ℤ) (g : ℤ) :
    (meet xs ys g).Ensures
      (budget xs.length + budget ys.length + (2^xs.length + 2^ys.length - 1))
      (· = ways (xs ++ ys) g) := by
  obtain ⟨a,la,ca⟩ := grow_spec Neg.neg g xs
  obtain ⟨b,lb,cb⟩ := grow_spec id 0 ys
  obtain ⟨c,v⟩ := join_spec a b
  simp only [meet,Measured.Ensures,Measured.bind]
  exact ⟨by omega,v.trans (complements xs ys g)⟩


theorem shift_grid (t s d : ℤ) (n : ℕ) :
    shift t (grid s d n) = grid (s+t) d n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [grid,grid]
    change (t+s,1)::shift t _ = _
    rw [ih,show s+d+t=s+t+d by omega,Int.add_comm t s]

def powers (f : ℤ → ℤ) (d : ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => f d :: powers f (d+d) n

theorem powers_length (f : ℤ → ℤ) (d : ℤ) (n : ℕ) :
    (powers f d n).length = n := by
  induction n generalizing d <;> simp_all [powers]

/-- With a doubling sequence the two shifted grids interleave at every stage. -/
theorem grow_sharp (step f : ℤ → ℤ) (inv : ∀ k, step (f k) = k)
    (s d : ℤ) (pos : 0 < d) (n : ℕ) :
    grow step s (powers f d n) = ⟨grid s d (2^n),budget n⟩ := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [powers,grow,ih (d+d) (by omega)]
    simp only [Measured.bind,inv,shift_grid,merge_interleaved s d pos]
    rw [budget_succ,Nat.pow_succ,Nat.mul_comm (2^n)]

/-- Equal halves can attain all the comparison bounds simultaneously. -/
theorem meet_sharp (n : ℕ) :
    meet (powers Neg.neg 2 n) (powers id 2 n) (-1) =
      ⟨0,budget n + budget n + (2^n + 2^n - 1)⟩ := by
  have l := grow_sharp Neg.neg Neg.neg (by intro k; simp) (-1) 2 (by decide) n
  have r := grow_sharp id id (fun _ => rfl) 0 2 (by decide) n
  have hit : join (grid (-1) 2 (2^n)) (grid 0 2 (2^n)) = ⟨0,2 * 2^n - 1⟩ :=
    join_interleaved (-1) 1 (by decide) (2^n)
  simp only [meet,Measured.bind,l,r,hit,Nat.two_mul,Nat.add_assoc]

end AlgorithmAnalysis.MergedSums
