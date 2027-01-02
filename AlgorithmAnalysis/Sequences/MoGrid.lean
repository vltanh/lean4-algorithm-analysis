module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Range
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

/-! An exact worst-case family for the single-window movement model of Mo's
algorithm. The schedules are lists of grid indices. No sorting charge. -/
@[expose] public section
namespace AlgorithmAnalysis.MoGrid
abbrev Point := ℕ × ℕ
def dist (p q : Point) := p.1-q.1 + (q.1-p.1) + (p.2-q.2) + (q.2-p.2)
def window (k : ℕ) (p : Point) : Point := (k*p.1,k*k+k*p.2)

theorem valid {k : ℕ} {p : Point} (a : p.1 < k) (b : p.2 < k) :
    (window k p).1 < (window k p).2 ∧ (window k p).2 ≤ 2*(k*k) := by
  have := Nat.mul_lt_mul_of_pos_left a (show 0<k by omega)
  have := Nat.mul_lt_mul_of_pos_left b (show 0<k by omega)
  unfold window
  dsimp
  omega

theorem scaling (k : ℕ) (p q : Point) :
    dist (window k p) (window k q) = k * dist p q := by
  simp only [dist,window,Nat.mul_add,Nat.mul_sub]
  omega

def walk (p : Point) : List Point → ℕ
  | [] => 0
  | q::qs => dist p q + walk q qs

def moves (k : ℕ) (ps : List Point) := walk (0,0) (ps.map (window k))

theorem step_cost (k : ℕ) (p : Point) (ps : List Point) :
    walk (window k p) (ps.map (window k)) = k * walk p ps := by
  induction ps generalizing p with
  | nil => simp [walk]
  | cons q qs ih => rw [List.map_cons,walk,scaling,ih,walk,Nat.mul_add]

theorem starts (k : ℕ) (p : Point) (ps : List Point) :
    moves k (p::ps) = k*k + k*(p.1+p.2+walk p ps) := by
  rw [moves,List.map_cons,walk,step_cost]
  simp only [dist,window,Nat.zero_sub,Nat.add_zero,Nat.zero_add,Nat.sub_zero]
  ring

theorem changes (p : Point) (ps : List Point) :
    (p::ps).toFinset.card ≤ walk p ps + 1 := by
  induction ps generalizing p with
  | nil => simp [walk]
  | cons q qs ih =>
    have c := ih q
    rw [walk]
    by_cases h : p=q
    · subst p
      simpa [dist] using c
    · have d : 0 < dist p q := by
        simp only [dist]
        by_contra! e
        exact h (Prod.ext (by omega) (by omega))
      have b := Finset.card_insert_le p (q::qs).toFinset
      rw [List.toFinset_cons]
      omega

open Finset in
def Covers (k : ℕ) (ps : List Point) :=
  (range k ×ˢ range k) ⊆ ps.toFinset

def optimum (k : ℕ) := k*k + k*(k*k-1)

/-- Repeated visits and arbitrary reordering are permitted. -/
theorem lower (k : ℕ) (ps : List Point) (cover : Covers k ps) :
    optimum k ≤ moves k ps := by
  have card := Finset.card_le_card cover
  rw [Finset.card_product,Finset.card_range] at card
  cases ps with
  | nil =>
    simp only [List.toFinset_nil,Finset.card_empty] at card
    simp [optimum,Nat.eq_zero_of_le_zero card]
  | cons p ps =>
    rw [optimum,starts]
    have := changes p ps
    exact Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _

def flip (k : ℕ) (p : Point) : Point := (p.1+1,k-1-p.2)

def rows (k : ℕ) : ℕ → List Point
  | 0 => []
  | r+1 => (List.range k).map (fun j => (0,j)) ++ (rows k r).map (flip k)

theorem size (k r : ℕ) : (rows k r).length = r*k := by
  induction r with
  | zero => simp [rows]
  | succ r ih => simp [rows,ih,Nat.succ_mul,Nat.add_comm]

theorem visit (k r : ℕ) (p : Point) : p ∈ rows k r ↔ p.1 < r ∧ p.2 < k := by
  induction r generalizing p with
  | zero => simp [rows]
  | succ r ih =>
    rw [rows,List.mem_append,List.mem_map,List.mem_map]
    rcases p with ⟨i,j⟩
    constructor
    · rintro (⟨u,m,e⟩|⟨⟨a,b⟩,m,e⟩)
      · simp only [List.mem_range,Prod.mk.injEq] at m e
        dsimp; omega
      · rw [ih] at m
        simp only [flip,Prod.mk.injEq] at e
        dsimp only at m ⊢
        omega
    · intro h
      dsimp only at h
      by_cases z : i=0
      · exact .inl ⟨j,List.mem_range.mpr h.2,by rw [z]⟩
      · right
        refine ⟨(i-1,k-1-j),(ih _).mpr ?_,?_⟩
        · dsimp; omega
        · simp only [flip,Prod.mk.injEq]; omega

theorem head {k : ℕ} (pos : 0 < k) (r : ℕ) :
    (rows k (r+1)).head? = some (0,0) := by
  simp [rows,List.head?_append,List.head?_range,Nat.ne_of_gt pos]

theorem adjacent {k : ℕ} (pos : 0 < k) (r : ℕ) :
    (rows k r).IsChain (fun p q => dist p q ≤ 1) := by
  induction r with
  | zero => simp [rows]
  | succ r ih =>
    rw [rows,List.isChain_append,List.isChain_map,List.isChain_range,List.isChain_map]
    refine ⟨fun i _ => by simp [dist],?_,?_⟩
    · apply ih.imp
      intro p q h
      simp only [flip,dist] at *
      omega
    · cases r with
      | zero => simp [rows]
      | succ r =>
        simp [List.getLast?_map,List.getLast?_range,Nat.ne_of_gt pos,
          List.head?_map,head pos,flip,dist]

theorem chain_bound (p : Point) (ps : List Point)
    (h : (p::ps).IsChain (fun x y => dist x y ≤ 1)) : walk p ps ≤ ps.length := by
  induction ps generalizing p with
  | nil => exact le_rfl
  | cons q qs ih =>
    obtain ⟨b,c⟩ := List.isChain_cons_cons.mp h
    have := ih q c
    rw [walk,List.length_cons]
    omega

inductive Move | endpoint
def snake (k : ℕ) : Measured Move (List Point) :=
  let ps := rows k k
  ⟨ps,moves k ps⟩

theorem snake_spec (k : ℕ) :
    let z := snake k
    Covers k z.value ∧ z.value.length = k*k ∧ z.cost = optimum k := by
  have cv : Covers k (rows k k) := by
    intro p hp
    simpa [visit] using hp
  refine ⟨cv,size k k,Nat.le_antisymm ?_ (lower k _ cv)⟩
  change moves k (rows k k) ≤ optimum k
  cases k with
  | zero => exact le_rfl
  | succ k =>
    have c := adjacent (Nat.succ_pos k) (k+1)
    have a := head (Nat.succ_pos k) k
    have b := size (k+1) (k+1)
    generalize rows (k+1) (k+1) = ps at *
    cases ps with
    | nil => contradiction
    | cons p ps =>
      have e : p = (0,0) := Option.some.inj a
      subst p
      have := chain_bound _ ps c
      rw [starts,optimum]
      simp only [List.length_cons] at b
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      dsimp; omega

end AlgorithmAnalysis.MoGrid
