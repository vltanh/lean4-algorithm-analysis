module
public import AlgorithmAnalysis.Core.History
public import AlgorithmAnalysis.Core.Minimize

/-!
# Exact decompositions using reusable pieces

A piece has a natural width and a signed price. Each occurrence may
be chosen any number of times. Only positive widths participate.
The algorithm charges a trial for every listed piece at each positive
target, including pieces that do not fit or have an infeasible remainder.
-/

@[expose] public section
namespace AlgorithmAnalysis.Cutting
open Measured Minimize
variable {α : Type}

structure Plan (α : Type) where
  pieces : List α
  price : ℤ
  deriving Repr

def Fits (w : α → ℕ) (stock : List α) (n : ℕ) (xs : List α) :=
  (∀ x ∈ xs, x ∈ stock ∧ 0 < w x) ∧ (xs.map w).sum = n

def total (p : α → ℤ) (xs : List α) := (xs.map p).sum

variable (w : α → ℕ) (p : α → ℤ) (stock : List α)

def Sound (n : ℕ) (a : Plan α) :=
  Fits w stock n a.pieces ∧ a.price = total p a.pieces

def prepend (x : α) (a : Plan α) : Plan α := ⟨x::a.pieces,p x + a.price⟩

def tryPiece {n : ℕ} (prior : Vector (Option (Plan α)) n) (x : α) :=
  if h : 0 < w x ∧ w x ≤ n then
    (prior[n - w x]'(by omega)).map (prepend p x)
  else none

def cell (n : ℕ) (prior : Vector (Option (Plan α)) n) :
    Measured Trial (Option (Plan α)) :=
  if n = 0 then Pure.pure (some ⟨[],0⟩)
  else run Plan.price (tryPiece w p prior) stock

def Correct (n : ℕ) := Optimal Plan.price (Sound w p stock n)

private theorem empty : Correct w p stock 0 (some ⟨[],0⟩) := by
  constructor
  · intro y h
    cases h
    simp [Sound,Fits,total]
  · rintro ⟨xs,cost⟩ ⟨⟨valid,eq⟩,price⟩
    cases xs with
    | nil => exact ⟨_,rfl,by simpa [total] using price.symm.le⟩
    | cons x xs =>
      have pos := (valid x List.mem_cons_self).2
      change ((x::xs).map w).sum = 0 at eq
      simp only [List.map_cons,List.sum_cons] at eq
      omega

private theorem feasible {n : ℕ} (v : Vector (Option (Plan α)) n)
    (ok : Entries (Correct w p stock) v)
    (z : Plan α) (found : ∃ x ∈ stock, tryPiece w p v x = some z) :
    Sound w p stock n z := by
  obtain ⟨x,hx,someZ⟩ := found
  unfold tryPiece at someZ
  split at someZ
  · next h =>
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp someZ
    obtain ⟨⟨allowed,eq⟩,price⟩ := (ok _ _).sound y hy
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|tail
      · exact ⟨hx,h.1⟩
      · exact allowed _ tail
    · simp [prepend,eq,Nat.add_sub_of_le h.2]
    · simp [prepend,price,total]
  · contradiction

private theorem dominates {n : ℕ} (v : Vector (Option (Plan α)) n)
    (ok : Entries (Correct w p stock) v) (pos : 0 < n)
    (z : Plan α) (hz : Sound w p stock n z) :
    ∃ a, (∃ x ∈ stock, tryPiece w p v x = some a) ∧ a.price ≤ z.price := by
  obtain ⟨⟨allowed,eq⟩,price⟩ := hz
  cases e : z.pieces with
  | nil => simp [e] at eq; omega
  | cons x xs =>
    rw [e] at allowed eq price
    obtain ⟨mem,good⟩ := allowed _ List.mem_cons_self
    simp only [List.map_cons,List.sum_cons] at eq
    have smaller : n - w x < n := by omega
    have tail : Sound w p stock (n - w x) ⟨xs,total p xs⟩ :=
      ⟨⟨fun y hy => allowed y (List.mem_cons_of_mem x hy), by dsimp; omega⟩,rfl⟩
    obtain ⟨y,hy,le⟩ := (ok _ smaller).least _ tail
    refine ⟨prepend p x y,⟨x,mem,?_⟩,?_⟩
    · have test : 0 < w x ∧ w x ≤ n := by omega
      simp [tryPiece,test,hy]
    · change y.price ≤ total p xs at le
      rw [price]
      simp only [prepend,total,List.map_cons,List.sum_cons]
      exact Int.add_le_add_left le _

theorem cell_spec (n : ℕ) (v : Vector (Option (Plan α)) n)
    (ok : Entries (Correct w p stock) v) :
    (cell w p stock n v).cost = (if n = 0 then 0 else stock.length) ∧
    Correct w p stock n (cell w p stock n v).value := by
  unfold cell
  split
  · next h => subst n; exact ⟨rfl,empty _ _ _⟩
  · next h =>
    obtain ⟨cost,answer⟩ := run_spec Plan.price (tryPiece w p v) stock
    exact ⟨cost,answer.transfer (feasible _ _ _ _ ok) (dominates _ _ _ _ ok (by omega))⟩

def solve (n : ℕ) :=
  (fun a => (a[n]'(by omega)).map Plan.pieces) <$> fill (cell w p stock) (n+1)

theorem solve_spec (n : ℕ) :
    (solve w p stock n).cost = n * stock.length ∧
    Optimal (total p) (Fits w stock n) (solve w p stock n).value := by
  obtain ⟨cost,entries⟩ := fill_exact _ _ _ (cell_spec w p stock) (n+1)
  have last := entries n (by omega)
  simp only [solve,Measured.fmap_cost,Measured.fmap_value]
  refine ⟨?_,?_,?_⟩
  · rw [cost, Finset.sum_range_succ']
    simp
  · intro ys eq
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact (last.sound _ hz).1
  · intro ys ok
    obtain ⟨z,hz,le⟩ := last.least ⟨ys,total p ys⟩ ⟨ok,rfl⟩
    exact ⟨z.pieces,by rw [hz]; rfl,(last.sound _ hz).2.symm.le.trans le⟩

theorem no_fill_iff (n : ℕ) :
    (solve w p stock n).value = none ↔ ¬ ∃ xs, Fits w stock n xs :=
  (solve_spec w p stock n).2.none_iff

/-- Make exact change with the fewest coins. Zero denominations cannot be used. -/
def change (coins : List ℕ) := solve id (fun _ => 1) coins

private theorem unit_total (xs : List ℕ) :
    total (fun _ => 1) xs = (xs.length : ℤ) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem change_spec (coins : List ℕ) (n : ℕ) :
    (change coins n).cost = n * coins.length ∧
    Optimal List.length (Fits id coins n) (change coins n).value := by
  obtain ⟨cost,ok⟩ := solve_spec id (fun _ => 1) coins n
  refine ⟨cost,ok.sound,?_⟩
  intro ys hy
  obtain ⟨xs,hx,le⟩ := ok.least _ hy
  rw [unit_total,unit_total] at le
  exact ⟨xs,hx,by omega⟩

/-- Each entry gives a length and its selling price. No waste is allowed. -/
def rod (offers : List (ℕ × ℤ)) := solve Prod.fst (fun x => -x.2) offers

def revenue (xs : List (ℕ × ℤ)) := (xs.map Prod.snd).sum

private theorem neg_total (xs : List (ℕ × ℤ)) :
    total (fun x => -x.2) xs = -revenue xs := by
  induction xs with
  | nil => simp [total,revenue]
  | cons x xs ih =>
    simp only [total,revenue,List.map_cons,List.sum_cons] at *
    omega

theorem rod_spec (offers : List (ℕ × ℤ)) (n : ℕ) :
    (rod offers n).cost = n * offers.length ∧
    (∀ ys, (rod offers n).value = some ys → Fits Prod.fst offers n ys) ∧
    (∀ xs, Fits Prod.fst offers n xs →
       ∃ ys, (rod offers n).value = some ys ∧ revenue xs ≤ revenue ys) := by
  obtain ⟨cost,ok⟩ := solve_spec Prod.fst (fun x => -x.2) offers n
  refine ⟨cost,ok.sound,?_⟩
  intro xs hx
  obtain ⟨ys,hy,le⟩ := ok.least _ hx
  rw [neg_total,neg_total] at le
  exact ⟨ys,hy,by omega⟩

theorem rod_none (offers : List (ℕ × ℤ)) (n : ℕ) :
    (rod offers n).value = none ↔ ¬ ∃ xs, Fits Prod.fst offers n xs :=
  no_fill_iff _ _ _ _

end AlgorithmAnalysis.Cutting
