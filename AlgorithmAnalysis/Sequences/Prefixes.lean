module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Defs

/-! Prefix differences by multiplicity and by XOR cancellation. -/
@[expose] public section
namespace AlgorithmAnalysis.Prefixes
open Measured

inductive Dictionary | lookup | increment
abbrev Counts := ℤ → ℕ
def add (m : Counts) (x : ℤ) (y : ℤ) := m y + if x = y then 1 else 0

/-- Walk the prefixes from right to left. The query precedes the insertion,
so a zero target never counts an empty interval. The event model counts
dictionary operations, treating increment as a single operation. -/
def sweep (goal : ℤ) (s : ℤ) : List ℤ → Measured Dictionary (Counts × ℕ)
  | [] => tick Dictionary (add (fun _ => 0) s,0)
  | x::xs =>
    (sweep goal (s+x) xs).bind fun z =>
      (tick Dictionary (z.1 (s+goal))).bind fun count =>
        tick Dictionary (add z.1 s,z.2+count)

def starts (s : ℤ) : List ℤ → List ℤ
  | [] => [s]
  | x::xs => s :: starts (s+x) xs

/-- Count the nonempty initial segments with the requested sum. -/
def initial (goal : ℤ) : List ℤ → ℕ
  | [] => 0
  | x::xs => initial (goal-x) xs + if x = goal then 1 else 0

def all (goal : ℤ) : List ℤ → ℕ
  | [] => 0
  | x::xs => all goal xs + initial goal (x::xs)

theorem shifted (s x g : ℤ) (xs : List ℤ) :
    (starts (s+x) xs).count (s+g) = initial g (x::xs) := by
  induction xs generalizing s x g with
  | nil => simp [starts,initial,List.count_cons]
  | cons y ys ih =>
    rw [starts,List.count_cons,initial]
    have h := ih (s+x) y (g-x)
    rw [show s+x+(g-x)=s+g by omega] at h
    simp [h]

theorem sweep_spec (goal s : ℤ) (xs : List ℤ) :
    let r := sweep goal s xs
    (∀ y, r.value.1 y = (starts s xs).count y) ∧
    r.value.2 = all goal xs ∧ r.cost = 2*xs.length+1 := by
  induction xs generalizing s with
  | nil => simp [sweep,tick,starts,add,all,List.count_cons]
  | cons x xs ih =>
    obtain ⟨d,v,c⟩ := ih (s+x)
    simp only [sweep,Measured.bind,tick,add,d,v,c,List.length_cons,all,shifted]
    refine ⟨fun y => ?_,trivial,by omega⟩
    simp [starts,List.count_cons]

def countSum (goal : ℤ) (xs : List ℤ) := (sweep goal 0 xs).map Prod.snd

theorem countSum_spec (goal : ℤ) (xs : List ℤ) :
    (countSum goal xs).value = all goal xs ∧ (countSum goal xs).cost = 2*xs.length+1 :=
  (sweep_spec goal 0 xs).2

inductive XOR | combine
def bits (xs : List ℕ) := xs.foldl (· ^^^ ·) 0

theorem fold_xor (a : ℕ) (xs : List ℕ) :
    xs.foldl (· ^^^ ·) a = a ^^^ bits xs := by
  induction xs generalizing a with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    conv => rhs; unfold bits; rw [List.foldl_cons,Nat.zero_xor,ih]
    rw [Nat.xor_assoc]

def extend (a : Array ℕ) (s : ℕ) : List ℕ → Measured XOR (Array ℕ)
  | [] => .pure a
  | x::xs =>
    (tick XOR (s ^^^ x)).bind fun y => extend (a.push y) y xs

def build (xs : List ℕ) := extend #[0] 0 xs

theorem extend_spec (a : Array ℕ) (s : ℕ) (xs : List ℕ) :
    let z := extend a s xs
    z.cost = xs.length ∧ z.value.size = a.size+xs.length ∧
    (∀ i < a.size, z.value[i]? = a[i]?) ∧
    ∀ j, 0 < j → j ≤ xs.length → z.value[a.size+j-1]? = some (s ^^^ bits (xs.take j)) := by
  induction xs generalizing a s with
  | nil => simp [extend,Measured.pure]
  | cons x xs ih =>
    obtain ⟨c,sz,old,new⟩ := ih (a.push (s ^^^ x)) (s ^^^ x)
    simp only [extend,Measured.bind,tick,List.length_cons,c,sz,Array.size_push]
    refine ⟨by omega,by omega,fun i hi => ?_,fun j hj jl => ?_⟩
    · rw [old i (by simp; omega),Array.getElem?_push,ite_eq_right (by omega)]
    · cases j with
      | zero => omega
      | succ j =>
        rw [List.take_succ_cons,← fold_xor,List.foldl_cons,fold_xor]
        by_cases z : j = 0
        · subst j
          simp only [Nat.add_sub_cancel,List.take_zero]
          rw [old _ (by simp)]
          simp [bits]
        · have e := new j (by omega) (by omega)
          rw [Array.size_push,show a.size + 1 + j = a.size + (j+1) by omega] at e
          exact e

theorem build_spec (xs : List ℕ) :
    (build xs).cost = xs.length ∧ ∀ j ≤ xs.length,
      (build xs).value[j]? = some (bits (xs.take j)) := by
  obtain ⟨c,_,old,new⟩ := extend_spec #[0] 0 xs
  refine ⟨c,fun j h => ?_⟩
  cases j with
  | zero => exact old 0 (by decide)
  | succ k => simpa [build,Nat.add_comm] using new (k+1) (by omega) h

def xorRange (a : Array ℕ) (l r : ℕ) : Measured XOR ℕ :=
  tick XOR (a[l]?.getD 0 ^^^ a[r]?.getD 0)

theorem query_spec (xs : List ℕ) {l r : ℕ} (lr : l ≤ r) (hr : r ≤ xs.length) :
    (xorRange (build xs).value l r).value = bits ((xs.take r).drop l) ∧
    (xorRange (build xs).value l r).cost = 1 := by
  have h := congrArg bits (List.take_append_drop l (xs.take r))
  rw [List.take_take,Nat.min_eq_left lr] at h
  have app (a b : List ℕ) : bits (a++b) = bits a ^^^ bits b := by
    unfold bits
    rw [List.foldl_append,fold_xor]
    rfl
  rw [app] at h
  simp only [xorRange,tick,(build_spec xs).2 l (lr.trans hr),(build_spec xs).2 r hr,
      Option.getD_some,← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact ⟨trivial,trivial⟩

end AlgorithmAnalysis.Prefixes
