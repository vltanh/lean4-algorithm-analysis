module
public import AlgorithmAnalysis.Sequences.Radix
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Lex

/-!
# Most significant digit sorting of variable-length keys

Bucket zero contains completed keys. The other buckets start with a
common symbol, so they are sorted by the remaining suffix. A singleton
needs no more inspections. The charge is one digit read per record
distributed, including a read of the end marker. The initial length
bound, bucket management and copying are separate.
-/

@[expose] public section
namespace AlgorithmAnalysis.StringSort
open Measured
variable {r : ℕ} {α : Type}

abbrev Word (r : ℕ) := List (Fin r)
inductive Read where | digit

def digit : Word r → Fin (r+1)
  | [] => 0
  | a :: _ => a.succ

def symbols (key : α → Word r) (xs : List α) :=
  (xs.map fun x => (key x).length).sum

open Radix (Stable)

def gather (f : Fin (r+1) → Measured Read (List α)) :
    List (Fin (r+1)) → Measured Read (List α)
  | [] => Measured.pure []
  | i :: is => (f i).bind fun ys => (gather f is).map (ys ++ ·)

def visit (rec : List α → Measured Read (List α)) (b : Fin (r+1) → List α)
    (i : Fin (r+1)) : Measured Read (List α) :=
  if i = 0 then Measured.pure (b i) else rec (b i)

def pass : ℕ → (α → Word r) → List α → Measured Read (List α)
  | 0, _, xs => Measured.pure xs
  | _+1, _, [] => Measured.pure []
  | _+1, _, [x] => Measured.pure [x]
  | d+1, key, x :: y :: xs =>
    ((Radix.scatter (digit ∘ key) (x :: y :: xs)).reprice Read 1).bind fun b =>
      gather (visit (pass d (List.tail ∘ key)) b) (List.finRange (r+1))

def depth (key : α → Word r) (xs : List α) :=
  xs.foldr (fun x h => max (key x).length h) 0

def msd (key : α → Word r) (xs : List α) :=
  pass (depth key xs + 1) key xs

theorem depth_bound (key : α → Word r) {x : α} {xs : List α} (hx : x ∈ xs) :
    (key x).length ≤ depth key xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change _ ≤ max (key y).length (depth key ys)
    rcases List.mem_cons.mp hx with e | h
    · exact e ▸ le_max_left _ _
    exact le_trans (ih h) (le_max_right _ _)

theorem ordered_digits {u v : Word r} (h : digit u < digit v) : u ≤ v := by
  cases u with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt (List.Lex.nil)
  | cons a u =>
    cases v with
    | nil => simp [digit] at h
    | cons b v =>
      exact le_of_lt (show a :: u < b :: v from
        List.Lex.rel (Fin.succ_lt_succ_iff.mp h))

theorem same_digit {u v : Word r} (e : digit u = digit v)
    (h : u.tail ≤ v.tail) : u ≤ v := by
  cases u with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt (List.Lex.nil)
  | cons a u =>
    cases v with
    | nil => simp [digit] at e
    | cons b v =>
      have : a = b := Fin.succ_inj.mp e
      subst b
      exact List.cons_le_cons a h

theorem gather_spec (key : α → Word r) (b : Fin (r+1) → List α)
    (f : Fin (r+1) → Measured Read (List α))
    (ok : ∀ i, ∀ x ∈ b i, digit (key x) = i)
    (one : ∀ i, (f i).Ensures (symbols key (b i)) (Stable key (b i)))
    {ids : List (Fin (r+1))} (inc : ids.Pairwise (· < ·)) :
    let xs := (ids.map b).flatten
    (gather f ids).Ensures (symbols key xs) (Stable key xs) := by
  induction ids with
  | nil => exact ⟨le_rfl, .refl _, .nil, fun _ => rfl⟩
  | cons i ids ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨c,p,s,t⟩ := ih rest
    obtain ⟨ci,pi,si,ti⟩ := one i
    simp only [gather, Measured.bind, Measured.map, List.map_cons, List.flatten_cons]
    refine ⟨?_,pi.append p,List.pairwise_append.mpr ⟨si,s,?_⟩,?_⟩
    · simpa [symbols,List.sum_append] using Nat.add_le_add ci c
    · intro x hx y hy
      obtain ⟨ys,mem,elem⟩ := List.mem_flatten.mp (p.subset hy)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      apply ordered_digits
      rw [ok i x (pi.subset hx),ok j y elem]
      exact first j hj
    · intro w
      rw [List.filter_append, List.filter_append, ti, t]

theorem pass_filter (key : α → Word r) (xs : List α) (w : Word r) :
    xs.filter (fun x => key x == w) =
      (xs.filter (fun x => (digit (key x)).val == (digit w).val)).filter
        (fun x => key x == w) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : key x = w <;> simp [h]

private theorem compare_tails (key : α → Word r) {i : Fin (r+1)} {xs : List α}
    (ok : ∀ x ∈ xs, digit (key x) = i) (w : Word r) (e : digit w = i) :
    xs.filter (fun x => key x == w) =
      xs.filter (fun x => (key x).tail == w.tail) := by
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · exact congrArg List.tail
  · intro h
    have d := (ok x hx).trans e.symm
    exact le_antisymm (same_digit d h.le) (same_digit d.symm h.ge)

theorem tails_cost (key : α → Word r) (xs : List α)
    (h : ∀ x ∈ xs, digit (key x) ≠ 0) :
    xs.length + symbols (List.tail ∘ key) xs = symbols key xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p := h x List.mem_cons_self
    have b : (key x).length ≠ 0 := by
      cases e : key x <;> simp [e,digit] at p ⊢
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [symbols, List.length_cons, List.map_cons, List.sum_cons,
      Function.comp_apply, List.length_tail] at ih ⊢
    omega

theorem visit_spec (key : α → Word r) (rec : List α → Measured Read (List α))
    (b : Fin (r+1) → List α) (i : Fin (r+1))
    (ok : ∀ x ∈ b i, digit (key x) = i)
    (sub : (rec (b i)).Ensures
      ((b i).length + symbols (List.tail ∘ key) (b i)) (Stable (List.tail ∘ key) (b i))) :
    (visit rec b i).Ensures (symbols key (b i)) (Stable key (b i)) := by
  by_cases e : i = 0
  · rw [visit, ite_eq_left e]
    refine ⟨Nat.zero_le _,.refl _,?_,fun _ => rfl⟩
    have nil (x) (hx : x ∈ b i) : key x = [] := by
      have h := (ok x hx).trans e
      cases hx : key x <;> simp [hx,digit] at h ⊢
    apply List.pairwise_of_forall_sublist
    intro x y xy
    rw [nil x (xy.subset List.mem_cons_self),nil y (xy.subset (by simp : y ∈ [x,y]))]
  rw [visit, ite_eq_right e]
  obtain ⟨c,p,s,t⟩ := sub
  rw [tails_cost key _ (fun x hx => (ok x hx).symm ▸ e)] at c
  have out (x) (hx : x ∈ (rec (b i)).value) := ok x (p.subset hx)
  refine ⟨c,p,s.imp_of_mem ?_,?_⟩
  · intro x y hx hy h
    exact same_digit ((out _ hx).trans (out _ hy).symm) h
  intro w
  by_cases d : digit w = i
  · rw [compare_tails key out w d, compare_tails key ok w d]
    exact t w.tail
  have empty {ys : List α} (allKeys : ∀ x ∈ ys, digit (key x) = i) :
      ys.filter (fun x => key x == w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx eq
    exact d ((congrArg digit (beq_iff_eq.mp eq)).symm.trans (allKeys _ hx))
  rw [empty out, empty ok]

theorem pass_spec (d : ℕ) (key : α → Word r) (xs : List α)
    (limit : ∀ x ∈ xs, (key x).length ≤ d) :
    (pass d key xs).Ensures (xs.length + symbols key xs) (Stable key xs) := by
  induction d generalizing key xs with
  | zero =>
    rw [pass]
    refine ⟨Nat.zero_le _,.refl _,?_,fun _ => rfl⟩
    have nil (x) (hx : x ∈ xs) := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (limit x hx))
    apply List.pairwise_of_forall_sublist
    intro x y xy
    rw [nil x (xy.subset List.mem_cons_self),nil y (xy.subset (by simp : y ∈ [x,y]))]
  | succ d ih =>
    match xs with
    | [] => exact ⟨Nat.zero_le _,.refl _,.nil,fun _ => rfl⟩
    | [x] => exact ⟨Nat.zero_le _,.refl _,List.pairwise_singleton _ _,fun _ => rfl⟩
    | x :: y :: ys =>
      let z := x :: y :: ys
      let b := (Radix.scatter (digit ∘ key) z).value
      obtain ⟨c,eq⟩ := Radix.scatter_spec (digit ∘ key) z
      have mem (i) (a) (ha : a ∈ b i) : a ∈ z ∧ digit (key a) = i := by
        change a ∈ (Radix.scatter (digit ∘ key) z).value i at ha
        rw [eq] at ha
        exact ⟨(List.mem_filter.mp ha).1,beq_iff_eq.mp (List.mem_filter.mp ha).2⟩
      have ok := fun i a ha => (mem i a ha).2
      have sub (i) := ih (List.tail ∘ key) (b i) (by
        intro a ha
        have bound := limit a (mem _ _ ha).1
        rw [Function.comp_apply, List.length_tail]
        omega)
      have g := gather_spec key b _ ok (fun i => visit_spec key _ b i (ok i) (sub i))
        (List.pairwise_lt_finRange _)
      have out : (List.finRange _).map b = List.ofFn b := by
        rw [List.finRange, List.map_ofFn]
        rfl
      obtain ⟨cost,perm,order,stable⟩ := g
      rw [out] at cost perm stable
      obtain ⟨p,_,t⟩ := (Radix.distribute_spec (digit ∘ key) z).2
      change (List.ofFn b).flatten.Perm z at p
      have h : symbols key (List.ofFn b).flatten = symbols key z :=
        (p.map (fun a => (key a).length)).sum_eq
      rw [h] at cost
      simp only [pass, Measured.bind, Measured.reprice, Nat.one_mul]
      refine ⟨?_,perm.trans p,order,?_⟩
      · exact Nat.add_le_add c.le cost
      intro w
      rw [stable, pass_filter key _ w, pass_filter key z w]
      have h := t (digit w).val
      exact congrArg (List.filter fun a => key a == w) h

theorem msd_spec (key : α → Word r) (xs : List α) :
    (msd key xs).Ensures (xs.length + symbols key xs) (Stable key xs) :=
  pass_spec _ _ _ (fun _ hx => Nat.le_succ_of_le (depth_bound key hx))

theorem eq_mergeSort (key : α → Word r) (xs : List α) :
    (msd key xs).value = xs.mergeSort (fun x y => decide (key x ≤ key y)) :=
  (msd_spec key xs).2.eq_mergeSort

private theorem only_bucket (f : Fin (r+1) → Measured Read (List α))
    (k : Fin (r+1)) (empty : ∀ i, i ≠ k → (f i).cost = 0)
    (ids : List (Fin (r+1))) (h : ids.Nodup) :
    (gather f ids).cost = if k ∈ ids then (f k).cost else 0 := by
  induction ids with
  | nil => simp [gather, Measured.pure]
  | cons i ids ih =>
    obtain ⟨e,r⟩ := List.nodup_cons.mp h
    by_cases hi : i = k
    · subst i
      simp [gather, Measured.bind, Measured.map, ih r, e]
    simp [gather, Measured.bind, Measured.map, empty i hi, ih r, Ne.symm hi]

private theorem uniform (d n : ℕ) (a : α) (key : α → Word r)
    (h : (key a).length < d) :
    (pass d key (List.replicate (n+2) a)).cost = (n+2) * ((key a).length + 1) := by
  induction d generalizing key with
  | zero => omega
  | succ d ih =>
    let xs := List.replicate (n+2) a
    let k := digit (key a)
    let b := (Radix.scatter (digit ∘ key) xs).value
    let f := visit (pass d (List.tail ∘ key)) b
    obtain ⟨c,eq⟩ := Radix.scatter_spec (digit ∘ key) xs
    have alone : b k = xs := by
      unfold b
      rw [eq]
      simp [xs,k]
    have empty (i) (hi : i ≠ k) : (f i).cost = 0 := by
      have bi : b i = [] := by
        unfold b
        rw [eq]
        simp [xs,show digit (key a) ≠ i from Ne.symm hi]
      have nil : (pass d (List.tail ∘ key) []).cost = 0 := by cases d <;> rfl
      unfold f visit
      rw [bi]
      split
      · rfl
      exact nil
    have result : (pass (d+1) key xs).cost = n+2 + (f k).cost := by
      have g := only_bucket f k empty _ (List.nodup_finRange _)
      rw [ite_eq_left (List.mem_finRange k)] at g
      have e : (pass (d+1) key xs).cost = (Radix.scatter (digit ∘ key) xs).cost +
          (gather f (List.finRange _)).cost := by
        unfold f b xs
        rw [List.replicate_succ, List.replicate_succ, pass]
        simp only [Measured.bind, reprice, Nat.one_mul]
      rw [e,c,g,List.length_replicate]
    rw [result]
    unfold f visit
    rw [alone]
    cases e : key a with
    | nil =>
      have z : k = 0 := by simp [k,digit,e]
      simp [z,Measured.pure]
    | cons i w =>
      have p : k ≠ 0 := by simp [k,digit,e]
      rw [ite_eq_right p, ih]
      · simp [e, Nat.mul_succ]
        omega
      · simp [e] at h ⊢
        omega

/-- Repeated copies of a key keep each bucket live through the final end marker. -/
theorem sharp (key : α → Word r) (a : α) (n : ℕ) :
    (msd key (List.replicate (n+2) a)).cost = (n+2) * ((key a).length + 1) :=
  uniform _ _ _ _ (Nat.lt_succ_of_le (depth_bound key (by simp)))

end AlgorithmAnalysis.StringSort
