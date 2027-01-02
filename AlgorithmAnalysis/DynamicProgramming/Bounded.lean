module
public import AlgorithmAnalysis.DynamicProgramming.Packing
public import AlgorithmAnalysis.DataStructures.Fenwick
public import Mathlib.Data.List.Sublists

/-! Bounded knapsack by a minimum number of independent binary bundles.
The lower bound concerns encodings which represent every multiplicity. -/
@[expose] public section
namespace AlgorithmAnalysis.Bounded
open Packing Fenwick

def chunks (n : ℕ) : List ℕ :=
  if n=0 then [] else (n-n/2)::chunks (n/2)
termination_by n
decreasing_by omega

def Complete (n : ℕ) (l : List ℕ) := ∀ j ≤ n, ∃ r : List ℕ, r.Sublist l ∧ r.sum=j

theorem chunks_spec (n : ℕ) :
    (chunks n).sum = n ∧ (chunks n).length = bits n ∧ Complete n (chunks n) := by
  rw [chunks]
  split
  next h =>
    subst n
    refine ⟨rfl,rfl,?_⟩
    intro j hj
    exact ⟨[],List.Sublist.refl _,by simp; omega⟩
  next h =>
    obtain ⟨s,b,c⟩ := chunks_spec (n/2)
    rw [List.sum_cons,s,List.length_cons,b,bits_step (show 0<n by omega)]
    refine ⟨by omega,rfl,?_⟩
    intro j hj
    by_cases le : j ≤ n/2
    · obtain ⟨r,u,v⟩ := c _ le
      exact ⟨r,.cons _ u,v⟩
    · obtain ⟨r,u,v⟩ := c (j-(n-n/2)) (by omega)
      exact ⟨_,.cons_cons _ u,by rw [List.sum_cons,v]; omega⟩
termination_by n
decreasing_by omega

theorem minimal {n : ℕ} {l : List ℕ} (c : Complete n l) : (chunks n).length ≤ l.length := by
  have cover : Finset.range (n+1) ⊆ (l.sublists.map List.sum).toFinset := by
    intro i hi
    obtain ⟨r,s,e⟩ := c i (by simp at hi; omega)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_sublists.mpr s,e⟩)
  have h := (Finset.card_le_card cover).trans (List.toFinset_card_le _)
  rw [Finset.card_range,List.length_map,List.length_sublists] at h
  rw [(chunks_spec n).2.1,bits]
  split
  · omega
  · exact Nat.log_lt_of_lt_pow (by omega) (show n < 2^l.length by omega)

structure Item where
  weight : ℕ
  profit : ℕ
  limit : ℕ

abbrev Bundle := ℕ × ℕ
def scale (a : Item) (j : ℕ) : Bundle := (j*a.weight,j*a.profit)
def expand : List Item → List Bundle
  | [] => []
  | a::xs => (chunks a.limit).map (scale a) ++ expand xs

inductive Feasible : List Item → ℕ → ℕ → Prop
  | none : Feasible [] 0 0
  | add {a : Item} {xs i w p} : i ≤ a.limit → Feasible xs w p →
      Feasible (a::xs) (i*a.weight+w) (i*a.profit+p)

theorem sums (a : Item) (r : List ℕ) (ys : List Bundle) :
    total Prod.fst (r.map (scale a) ++ ys) = r.sum*a.weight+total Prod.fst ys ∧
    total Prod.snd (r.map (scale a) ++ ys) = r.sum*a.profit+total Prod.snd ys := by
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons,List.cons_append,total_cons,ih.1,ih.2,scale,List.sum_cons,
      Nat.add_mul,Nat.add_assoc]
    exact ⟨trivial,trivial⟩

theorem realize {xs : List Item} {w p : ℕ} (h : Feasible xs w p) :
    ∃ ys, ys.Sublist (expand xs) ∧ total Prod.fst ys=w ∧ total Prod.snd ys=p := by
  induction h with
  | none => exact ⟨[],List.Sublist.refl _,rfl,rfl⟩
  | @add a xs i w p hi _ ih =>
    obtain ⟨r,s,e⟩ := (chunks_spec a.limit).2.2 i hi
    obtain ⟨ys,u,h,g⟩ := ih
    refine ⟨_,(s.map (scale a)).append u,?_⟩
    rw [(sums a r ys).1,(sums a r ys).2,e,h,g]
    exact ⟨rfl,rfl⟩

theorem decode (xs : List Item) {ys : List Bundle} (h : ys.Sublist (expand xs)) :
    Feasible xs (total Prod.fst ys) (total Prod.snd ys) := by
  induction xs generalizing ys with
  | nil =>
    have : ys=[] := by simpa [expand] using h
    subst ys; exact .none
  | cons a xs ih =>
    rw [expand,List.sublist_append_iff] at h
    obtain ⟨ts,us,rfl,s,t⟩ := h
    obtain ⟨r,rs,rfl⟩ := List.sublist_map_iff.mp s
    have b := rs.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [(chunks_spec _).1] at b
    rw [(sums _ _ _).1,(sums _ _ _).2]
    exact .add b (ih t)

def solve (xs : List Item) (c : ℕ) := (pack Prod.fst Prod.snd c (expand xs)).map Pick.gain

theorem solve_spec (xs : List Item) (c : ℕ) :
    let z := solve xs c
    z.cost = (xs.map (fun a => bits a.limit)).sum * (c+1) ∧
    (∃ w ≤ c, Feasible xs w z.value) ∧
      ∀ w p, Feasible xs w p → w ≤ c → p ≤ z.value := by
  have size : (expand xs).length = (xs.map (fun a => bits a.limit)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [expand,ih,(chunks_spec _).2.1]
  obtain ⟨b,s,h,g,optimal⟩ := pack_spec Prod.fst Prod.snd c (expand xs)
  rw [size] at b
  refine ⟨b,⟨_,h,by have u := decode xs s; rw [g] at u; exact u⟩,?_⟩
  intro w p f cap
  obtain ⟨l,u,rfl,rfl⟩ := realize f
  exact optimal l u cap

end AlgorithmAnalysis.Bounded
