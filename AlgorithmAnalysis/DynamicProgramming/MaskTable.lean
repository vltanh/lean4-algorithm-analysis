module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Core.Minimize
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Permutation

/-!
# Subset tables in numeric order

Bit x of row i indicates membership of x. Removing a member clears
its bit, so every predecessor read addresses an earlier array cell.
The charge counts candidate transitions in the row rule. Mask decoding
and address arithmetic are separate.
-/
@[expose] public section
namespace AlgorithmAnalysis.MaskTable
open Finset

abbrev Mask (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {α : Type} {u : Type}

def mask (n i : ℕ) : Mask n := univ.filter (fun x => i.testBit x.val)
def clear (i : ℕ) (x : Fin n) := i ^^^ (2 ^ x.val)

@[simp] theorem mem_mask {x : Fin n} {i : ℕ} :
    x ∈ mask n i ↔ i.testBit x.val = true := by simp [mask]

theorem clear_spec {i : ℕ} {x : Fin n} (h : x ∈ mask n i) :
    clear i x < i ∧ mask n (clear i x) = (mask n i).erase x := by
  have set := mem_mask.mp h
  have sub : i &&& clear i x = clear i x := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases eq : x.val = j
    · subst j; simp [clear,Nat.testBit_and,Nat.testBit_xor,set]
    · simp [clear,Nat.testBit_and,Nat.testBit_xor,eq]
  constructor
  · refine lt_of_le_of_ne (sub ▸ Nat.and_le_left (n:=i) (m:=clear i x)) ?_
    intro eq
    have e := congrArg (fun k : ℕ => k.testBit x.val) eq
    simp [clear,Nat.testBit_xor,set] at e
  · ext y
    by_cases eq : y = x
    · subst y; simp [clear,Nat.testBit_xor,set]
    · have neq : x.val ≠ y.val := fun e => eq (Fin.ext e.symm)
      simp [clear,eq,Nat.testBit_xor,neq]

theorem full (n : ℕ) : mask n (2^n-1) = univ := by
  ext i
  simp [Nat.testBit_two_pow_sub_one,i.isLt]

theorem total (n : ℕ) :
    ∑ i ∈ range (2^n), (mask n i).card = n * 2^(n-1) := by
  let f := fun i => (mask n i).card
  have pair (i : ℕ) (hi : i < 2^n) : f i + f (2^n-1-i) = n := by
    have flip : mask n (2^n-1-i) = (mask n i)ᶜ := by
      ext x
      rw [show 2^n-1-i = 2^n-(i+1) by omega]
      simp [Nat.testBit_two_pow_sub_succ hi,x.isLt]
    simp only [f,flip,card_add_card_compl,Fintype.card_fin]
  have eq : (∑ i ∈ range (2^n), f i) + ∑ i ∈ range (2^n), f i = (2^n)*n := by
    conv_lhs => rhs; rw [← sum_range_reflect f]
    rw [← sum_add_distrib, sum_congr rfl (show ∀ i ∈ range (2^n), f i + f (2^n-1-i) = n
      from fun i m => pair i (mem_range.mp m))]
    simp
  change ∑ i ∈ range (2^n), f i = _
  have twice : 2^n*n = n*2^(n-1) + n*2^(n-1) := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel,pow_succ,Nat.mul_comm _ (k+1),← Nat.mul_assoc,
        Nat.mul_two]
  omega

def elems (s : Mask n) := (List.finRange n).filter (· ∈ s)
@[simp] theorem mem_elems {s : Mask n} {x : Fin n} : x ∈ elems s ↔ x ∈ s := by
  simp [elems,List.mem_finRange]

theorem distinct (s : Mask n) : (elems s).Nodup := (List.nodup_finRange n).filter _

@[simp] theorem set_elems (s : Mask n) : (elems s).toFinset = s := by ext; simp
@[simp] theorem length_elems (s : Mask n) : (elems s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (distinct s),set_elems]

abbrev Rule (u : Type) (n : ℕ) (α : Type) := Mask n → (Fin n → α) → Measured u α

def get (d : α) (t : Array α) (i : ℕ) := t[i]?.getD d

def fill (d : α) (f : Rule u n α) : ℕ → Measured u (Array α)
  | 0 => .pure #[]
  | i+1 => (fill d f i).bind fun t =>
    (f (mask n i) (fun x => get d t (clear i x))).map t.push

def solve (d : α) (f : Rule u n α) :=
  (fill d f (2^n)).map (fun t => get d t (2^n-1))

theorem fill_spec (d : α) (f : Rule u n α) (r : ℕ) (P : Mask n → α → Prop)
    (row : ∀ s prev, (∀ x ∈ s, P (s.erase x) (prev x)) →
      P s (f s prev).value ∧ (f s prev).cost = r*s.card) (k : ℕ) :
    let z := fill d f k
    z.value.size = k ∧ (∀ i < k, P (mask n i) (get d z.value i)) ∧
    z.cost = r * ∑ i ∈ range k, (mask n i).card := by
  induction k with
  | zero => simp [fill,Measured.pure]
  | succ k ih =>
    obtain ⟨len,ok,cost⟩ := ih
    obtain ⟨res,price⟩ := row (mask n k) (fun x => get d (fill d f k).value (clear k x))
      (by intro x h; obtain ⟨lt,eq⟩ := clear_spec h; rw [← eq]; exact ok _ lt)
    simp only [fill,Measured.bind,Measured.map,Array.size_push,len,cost,price,sum_range_succ,
      Nat.mul_add,true_and,and_true]
    intro i hi
    rw [get,Array.getElem?_push,len]
    by_cases e : i = k
    · subst i; rw [ite_eq_left rfl]; exact res
    · rw [ite_eq_right e]; exact ok _ (by omega)

theorem solve_spec (d : α) (f : Rule u n α) (r : ℕ) (P : Mask n → α → Prop)
    (row : ∀ s prev, (∀ x ∈ s, P (s.erase x) (prev x)) →
      P s (f s prev).value ∧ (f s prev).cost = r*s.card) :
    let z := solve d f
    P univ z.value ∧ z.cost = r*(n*2^(n-1)) := by
  obtain ⟨_,ok,cost⟩ := fill_spec d f r P row (2^n)
  have last := ok (2^n-1) (by have := Nat.two_pow_pos n; omega)
  rw [full] at last
  rw [total] at cost
  exact ⟨last,cost⟩


/-- An independent specification by orders of the labelled elements. -/
def orders (s : Mask n) := (elems s).permutations.toFinset

theorem mem_orders {xs : List (Fin n)} {s : Mask n} :
    xs ∈ orders s ↔ xs.Nodup ∧ xs.toFinset = s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro perm
    exact ⟨perm.nodup_iff.mpr (distinct s),Finset.ext fun x => by simp [perm.mem_iff]⟩
  · rintro ⟨d,rfl⟩
    exact (List.perm_ext_iff_of_nodup d (distinct _)).mpr fun x => by simp

theorem cons_order {x : Fin n} {xs : List (Fin n)} {s : Mask n} :
    x::xs ∈ orders s ↔ x ∈ s ∧ xs ∈ orders (s.erase x) := by
  simp only [mem_orders,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨fresh,d⟩,rfl⟩
    exact ⟨mem_insert_self _ _,d,(erase_insert (by simpa using fresh)).symm⟩
  · rintro ⟨h,d,eq⟩
    have fresh : x ∉ xs := by intro m; exact notMem_erase x s (eq ▸ List.mem_toFinset.mpr m)
    exact ⟨⟨fresh,d⟩,eq.symm ▸ insert_erase h⟩

theorem order_length {xs : List (Fin n)} {s : Mask n} (h : xs ∈ orders s) :
    xs.length = s.card := by
  obtain ⟨d,rfl⟩ := mem_orders.mp h
  exact (List.toFinset_card_of_nodup d).symm

@[simp] theorem orders_empty : orders (∅ : Mask n) = {[]} := by
  ext xs
  rw [mem_orders]
  simp
  rintro rfl; exact .nil

theorem all_orders {xs : List (Fin n)} : xs ∈ orders univ ↔ xs.Perm (List.finRange n) := by
  simp [orders,elems,List.mem_permutations]

theorem split_orders (s : Mask n) (live : s ≠ ∅) (f : List (Fin n) → ℕ) :
    (∑ xs ∈ orders s, f xs) = ∑ x ∈ s, ∑ ys ∈ orders (s.erase x), f (x :: ys) := by
  let parts (x : Fin n) := (orders (s.erase x)).image (x::·)
  have eq : orders s = s.biUnion parts := by
    ext l
    cases l with
    | nil => simp [parts,mem_orders,Ne.symm live]
    | cons x xs => simp [parts,cons_order]
  have dis : (↑s : Set (Fin n)).PairwiseDisjoint parts := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro xs a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,eq⟩ := mem_image.mp b
    exact ne (List.cons.inj eq).1.symm
  rw [eq,sum_biUnion dis]
  exact sum_congr rfl fun _ _ => sum_image fun _ _ _ _ e => (List.cons.inj e).2

def collect (s : Mask n) (f : Fin n → ℕ) :=
  (Measured.batch (fun i => Measured.tick Minimize.Trial (f i)) (elems s)).map List.sum

theorem collect_spec (s : Mask n) (f : Fin n → ℕ) :
    (collect s f).value = ∑ x ∈ s, f x ∧ (collect s f).cost = s.card := by
  obtain ⟨v,c⟩ := Measured.batch_exact (fun i => Measured.tick Minimize.Trial (f i)) (elems s)
  have total := List.sum_toFinset f (distinct s)
  rw [set_elems] at total
  simp [collect,Measured.map,v,c,← total]

end AlgorithmAnalysis.MaskTable
