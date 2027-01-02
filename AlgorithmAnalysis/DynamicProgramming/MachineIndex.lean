module
public import AlgorithmAnalysis.DynamicProgramming.MachineGreedy
public import AlgorithmAnalysis.DataStructures.LiveRanks
public import AlgorithmAnalysis.Sequences.Frequency
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Indexing machine release times

Sort by finish and original position. Key zero denotes an unused machine.
Key `i+1` denotes the machine whose latest assignment was the job at sorted
position `i`. Positive keys never repeat, even when jobs share a finish.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines
open Fenwick LiveRanks
variable {α : Type} {n : ℕ}

def stamp (finish : α → ℕ) (v : Vector α n) (i : Fin n) : ℕ ×ₗ Fin n :=
  toLex (finish (v.get i),i)

def ordered (finish : α → ℕ) (xs : List α) :=
  let v := Frequency.vector xs
  (Ordering.mergeSort (List.ofFn (stamp finish v))).map fun sorted =>
    sorted.map fun tag => v.get (ofLex tag).2

theorem ordered_spec (finish : α → ℕ) (xs : List α) :
    let z := ordered finish xs
    z.value.Perm xs ∧ z.value.Pairwise (fun x y => finish x ≤ finish y) ∧
    z.cost ≤ Frequency.sortBudget xs.length := by
  let v := Frequency.vector xs
  let tags := List.ofFn (stamp finish v)
  obtain ⟨perm,sort⟩ := (Ordering.mergeSort_spec tags).2
  simp only [ordered,Measured.map]
  constructor
  · have h := perm.map (fun tag => v.get (ofLex tag).2)
    have eq : tags.map (fun tag => v.get (ofLex tag).2) = xs := by
      rw [List.map_ofFn]
      change (List.ofFn fun i : Fin xs.length => v.get i) = xs
      have get : ∀ i, v.get i = xs.get i := by
        intro i
        change v[i.val] = xs[i.val]
        simp [v,Frequency.vector]
      simp only [get,List.ofFn_get]
    rw [eq] at h
    exact h
  constructor
  · rw [List.pairwise_map]
    refine sort.imp_of_mem (fun a b le => ?_)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (perm.subset a)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (perm.subset b)
    exact Prod.Lex.monotone_fst _ _ le
  · have h := Ordering.mergeSort_comparisons tags
    simp only [tags,List.length_ofFn] at h
    unfold v at h
    unfold Frequency.sortBudget
    omega

def release (v : Vector ℕ n) : ℕ → ℕ
  | 0 => 0
  | i+1 => v[i]?.getD 0

variable {v : Vector ℕ n} {a : List ℕ} {i p q : ℕ}

theorem release_mono (mono : Monotone v.get) (le : p ≤ q) (hq : q ≤ n) :
    release v p ≤ release v q := by
  cases p with
  | zero => exact Nat.zero_le _
  | succ p =>
    cases q with
    | zero => omega
    | succ q =>
      rw [release,release,Vector.getElem?_eq_getElem (by omega),
        Vector.getElem?_eq_getElem (by omega)]
      exact mono (show (⟨p,by omega⟩ : Fin n) ≤ ⟨q,by omega⟩ from Nat.le_of_succ_le_succ le)

theorem cutoff (mono : Monotone v.get) (t : ℕ) (le : p ≤ n) :
    p ≤ (Boundary.upper v t).value ↔ release v p ≤ t := by
  cases p with
  | zero => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
  | succ p =>
    rw [release,Vector.getElem?_eq_getElem (by omega)]
    exact (Boundary.upper_spec v mono t).2.2 ⟨p,by omega⟩

def Aligned (finish : α → ℕ) (v : Vector ℕ n) (i : ℕ) (xs : List α) :=
  i+xs.length = n ∧ v.toList.drop i = xs.map finish

theorem Aligned.step {finish : α → ℕ} {x : α} {xs : List α}
    (ok : Aligned finish v i (x::xs)) :
    i < n ∧ release v (i+1) = finish x ∧ Aligned finish v (i+1) xs := by
  obtain ⟨len,rest⟩ := ok
  rw [List.length_cons] at len
  rw [List.drop_eq_getElem_cons (by rw [Vector.length_toList]; omega),
    List.map_cons,Vector.getElem_toList,List.cons.injEq] at rest
  rw [release,Vector.getElem?_eq_getElem (by omega)]
  exact ⟨by omega,rest.1,by omega,rest.2⟩

def Slots (i : ℕ) (a : List ℕ) :=
  ∀ p ∈ a, p ≤ i ∧ (p ≠ 0 → a.count p = 1)

theorem Slots.pass (h : Slots i a) : Slots (i+1) a :=
  fun p m => ⟨(h p m).1.trans (Nat.le_succ _),(h p m).2⟩

theorem Slots.unique (h : Slots i a) (m : p ∈ a) (nonzero : p ≠ 0) :
    p ∉ a.erase p := by
  rw [← List.count_eq_zero,List.count_erase_self,(h p m).2 nonzero]

theorem Slots.advance (h : Slots i a) (m : p ∈ a) :
    Slots (i+1) ((i+1)::a.erase p) := by
  have small : ∀ r ∈ a.erase p, r ≤ i :=
    fun r hr => (h r (List.erase_sublist.subset hr)).1
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · have miss : i+1 ∉ a.erase p := fun y => (Nat.not_succ_le_self i) (small _ y)
    exact ⟨le_rfl,fun _ => by simp [List.count_eq_zero_of_not_mem miss]⟩
  · have b := small r hr
    refine ⟨by omega,fun pos => ?_⟩
    have diff : p ≠ r := by
      rintro rfl
      exact h.unique m pos hr
    have one := (h _ (List.erase_sublist.subset hr)).2 pos
    simp [List.count_erase,one,diff,show i+1 ≠ r by omega]

def initialTree (n k : ℕ) :=
  buildFrom (n+1) fun j => if j=0 then (k : ℤ) else 0

theorem initialTree_spec (n k : ℕ) :
    Holds (initialTree n k).value (n+1) (List.replicate k 0) ∧
    (initialTree n k).cost + RankCarry.pop (n+1) = n+1 ∧
    Slots 0 (List.replicate k 0) := by
  obtain ⟨ok,c⟩ := buildFrom_spec (n+1) (fun j => if j=0 then (k : ℤ) else 0)
  refine ⟨⟨ok.congr ?_,?_⟩,c,?_⟩
  · intro j _
    rw [List.count_replicate]
    by_cases z : j=0
    · simp [z]
    · simp [z,Ne.symm z]
  · intro j m
    rw [(List.mem_replicate.mp m).2]
    exact Nat.zero_lt_succ _
  · intro j m
    rw [(List.mem_replicate.mp m).2]
    exact ⟨le_rfl,fun ne => (ne rfl).elim⟩

theorem pop_le_bits {t n : ℕ} (le : t ≤ n) : RankCarry.pop t ≤ bits n := by
  by_cases z : t = 0
  · rw [z,RankCarry.pop_zero]
    exact Nat.zero_le _
  rw [RankCarry.pop_step z,bits_step (by omega : 0 < n)]
  have := pop_le_bits (show t/2 ≤ n/2 by omega)
  omega
termination_by t
decreasing_by omega

end AlgorithmAnalysis.Machines
