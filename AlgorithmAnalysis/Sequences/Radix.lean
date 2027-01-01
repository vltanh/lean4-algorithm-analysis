module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Stable distribution and least significant digit sorting

A scatter costs one insertion per record. A gather costs one inspection
per bucket. The model does not price arithmetic, indexing or concatenation.
-/

@[expose] public section
namespace AlgorithmAnalysis.Radix
variable {α : Type} {r : ℕ}

inductive Visit | scatter | gather

def scatter (key : α → Fin r) : List α → Measured Visit (Fin r → List α)
  | [] => .pure (fun _ => [])
  | x::xs => (scatter key xs).bind fun b =>
      let k := key x
      ⟨Function.update b k (x::b k),1⟩

def distribute (key : α → Fin r) (xs : List α) :=
  (scatter key xs).bind fun b => (Measured.mk (List.ofFn b).flatten r)

/-- Stability preserves the entire input subsequence for each key, including payloads. -/
def Stable {β : Type} [LinearOrder β] [BEq β] (key : α → β) (xs ys : List α) :=
  ys.Perm xs ∧ ys.Pairwise (fun x y => key x ≤ key y) ∧
    ∀ k, ys.filter (fun x => key x == k) = xs.filter (fun x => key x == k)

theorem scatter_spec (key : α → Fin r) (xs : List α) :
    (scatter key xs).cost = xs.length ∧ ∀ k, (scatter key xs).value k =
      xs.filter (fun x => key x == k) := by
  induction xs with
  | nil => simp [scatter, Measured.pure]
  | cons x xs ih =>
    obtain ⟨cost,eq⟩ := ih
    simp only [scatter, Measured.bind, List.length_cons, cost, eq]
    refine ⟨trivial,?_⟩
    intro k
    by_cases same : key x = k
    · simp [same]
    · simp [Function.update_of_ne (Ne.symm same), same, eq]

private def bucket (key : α → Fin r) (xs : List α) (k : Fin r) :=
  xs.filter (fun x => key x == k)

private theorem gather_filter (key : α → Fin r) (xs : List α) (k : Fin r)
    (ids : List (Fin r)) (unique : ids.Nodup) :
    ((ids.map (bucket key xs)).flatten).filter (fun x => key x == k) =
      if k ∈ ids then bucket key xs k else [] := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp unique
    rw [List.map_cons, List.flatten_cons, List.filter_append, ih rest]
    by_cases same : i = k
    · subst i
      simp [ne,bucket,List.filter_filter]
    have empty : (bucket key xs i).filter (fun x => key x == k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have eq := beq_iff_eq.mp (List.mem_filter.mp hx).2
      simp [eq,same]
    simp [empty,Ne.symm same]

private theorem gather_stable (key : α → Fin r) (xs : List α) :
    Stable (fun x => (key x).val) xs ((List.finRange r).map (bucket key xs)).flatten := by
  have buckets (k : Fin r) :
      (((List.finRange r).map (bucket key xs)).flatten).filter (fun x => key x == k) =
        xs.filter (fun x => key x == k) := by
    simpa [bucket] using gather_filter key xs k _ (List.nodup_finRange r)
  have member {i : Fin r} {x : α} (hx : x ∈ bucket key xs i) : key x = i :=
    beq_iff_eq.mp (List.mem_filter.mp hx).2
  refine ⟨?_,List.pairwise_flatten.mpr ⟨?_,?_⟩,?_⟩
  · classical
    apply List.perm_iff_count.mpr
    intro x
    have keep : (key x == key x) = true := by simp
    have eq := congrArg (List.count x) (buckets (key x))
    simpa only [List.count_filter (p := fun y => key y == key x) keep] using eq
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    apply List.pairwise_of_forall_sublist
    intro x y sub
    have both := sub.subset
    change (key x).val ≤ (key y).val
    rw [member (both List.mem_cons_self), member (both (by simp : y ∈ [x,y]))]
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.pairwise_le_finRange r)
    intro i j le x hx y hy
    change (key x).val ≤ (key y).val
    rw [member hx, member hy]
    exact le
  · intro k
    by_cases lt : k < r
    · have eq : (fun x => (key x).val == k) = (fun x => key x == (⟨k,lt⟩ : Fin r)) := by
        funext x
        exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
      rw [eq,buckets]
    · have nil (l : List α) : l.filter (fun x => (key x).val == k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _ eq
        have := beq_iff_eq.mp eq
        omega
      rw [nil,nil]

theorem distribute_spec (key : α → Fin r) (xs : List α) :
    let y := distribute key xs
    y.cost = xs.length+r ∧ Stable (fun x => (key x).val) xs y.value := by
  obtain ⟨cost,seq⟩ := scatter_spec key xs
  have eq : List.ofFn (scatter key xs).value = (List.finRange r).map (bucket key xs) := by
    rw [List.finRange,List.map_ofFn]
    exact congrArg List.ofFn (funext seq)
  simp only [distribute,Measured.bind,cost,eq]
  exact ⟨trivial,gather_stable key xs⟩

/-- Equal-key subsequences determine a unique sorted permutation, even for tagged records. -/
theorem Stable.unique {β : Type} [LinearOrder β] [BEq β] [LawfulBEq β] {key : α → β} {xs ys zs : List α}
    (left : Stable key xs ys) (right : Stable key xs zs) : ys = zs := by
  have p := left.1.trans right.1.symm
  have l := left.2.1
  have r := right.2.1
  have f (k : β) : ys.filter (fun x => key x == k) = zs.filter (fun x => key x == k) :=
    (left.2.2 k).trans (right.2.2 k).symm
  clear left right
  induction ys generalizing zs with
  | nil => exact p.nil_eq
  | cons y ys ih =>
    cases zs with
    | nil => exact p.eq_nil
    | cons z zs =>
      obtain ⟨yl,lys⟩ := List.pairwise_cons.mp l
      obtain ⟨zr,rzs⟩ := List.pairwise_cons.mp r
      have ky : key y ≤ key z := by
        rcases List.mem_cons.mp (p.symm.subset List.mem_cons_self) with eq|hz
        · exact (congrArg key eq.symm).le
        · exact yl z hz
      have kz : key z ≤ key y := by
        rcases List.mem_cons.mp (p.subset List.mem_cons_self) with eq|hy
        · exact (congrArg key eq.symm).le
        · exact zr y hy
      have same := le_antisymm ky kz
      have first := f (key z)
      simp only [List.filter_cons,same,beq_self_eq_true,ite_true,List.cons.injEq] at first
      obtain ⟨rfl,_⟩ := first
      refine congrArg (List.cons y) (ih p.cons_inv lys rzs ?_)
      intro k
      by_cases h : key y = k <;> simpa [h] using f k

/-- Equality with stable merge sort compares whole records, including payloads. -/
theorem Stable.eq_mergeSort {β : Type} [LinearOrder β] [BEq β] [LawfulBEq β] {key : α → β} {xs ys : List α} (sorted : Stable key xs ys) :
    ys = xs.mergeSort (fun x y => decide (key x ≤ key y)) := by
  let cmp (x y : α) := decide (key x ≤ key y)
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have p := List.mergeSort_perm xs cmp
  apply sorted.unique
  refine ⟨p,?_,?_⟩
  · simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort trans total xs
  · intro k
    let keep (x : α) := key x == k
    have mono : (xs.filter keep).Pairwise (fun x y => cmp x y = true) := by
      apply List.pairwise_of_forall_sublist
      intro x y sub
      have hx := (List.mem_filter.mp (sub.subset List.mem_cons_self)).2
      have hy := (List.mem_filter.mp (sub.subset (by simp : y ∈ [x,y]))).2
      simp only [keep,beq_iff_eq] at hx hy
      simp [cmp,hx,hy]
    have sub := (List.sublist_mergeSort trans total mono List.filter_sublist).filter keep
    rw [List.filter_filter] at sub
    simp only [Bool.and_self] at sub
    exact (sub.eq_of_length (p.symm.filter keep).length_eq).symm

theorem Stable.congr {xs ys : List α} {low key : α → ℕ}
    (sorted : Stable low xs ys) (agree : ∀ x ∈ xs, low x = key x) : Stable key xs ys := by
  obtain ⟨p,s,f⟩ := sorted
  refine ⟨p,s.imp_of_mem ?_,?_⟩
  · intro x y hx hy le
    rw [← agree x (p.subset hx), ← agree y (p.subset hy)]
    exact le
  · intro k
    have filt (l : List α) (sub : l ⊆ xs) :
        l.filter (fun x => key x == k) = l.filter (fun x => low x == k) := by
      apply List.filter_congr
      intro x hx
      rw [agree x (sub hx)]
    rw [filt ys p.subset, filt xs (fun _ h => h), f]

/-- A stable pass on the high digits preserves the order by low digits within every tie. -/
theorem Stable.combine {xs ys zs : List α} {low high : α → ℕ} {m : ℕ}
    (lo : Stable low xs ys) (hi : Stable high ys zs) (pos : 0 < m)
    (small : ∀ x, low x < m) : Stable (fun x => low x + m * high x) xs zs := by
  obtain ⟨pl,sl,fl⟩ := lo
  obtain ⟨ph,sh,fh⟩ := hi
  refine ⟨ph.trans pl,?_,?_⟩
  · apply List.pairwise_of_forall_sublist
    intro x y sub
    change low x + m * high x ≤ low y + m * high y
    have he := sh.forall_sublist sub
    by_cases eq : high x = high y
    · have both := sub.filter (fun z => high z == high y)
      rw [fh] at both
      simp only [List.filter_cons,eq,beq_self_eq_true,ite_true,List.filter_nil] at both
      have le := (sl.filter _).forall_sublist both
      rw [eq]
      omega
    · have le := Nat.mul_le_mul_left m (show high x + 1 ≤ high y by omega)
      rw [Nat.mul_succ] at le
      have := small x
      omega
  · intro k
    have split (l : List α) : l.filter (fun x => low x + m * high x == k) =
        (l.filter (fun x => high x == k/m)).filter (fun x => low x == k%m) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Bool.and_eq_true]
      constructor
      · intro hk
        rw [←hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small x), Nat.add_mul_div_left _ _ pos,
          Nat.div_eq_of_lt (small x), Nat.zero_add]
        exact ⟨rfl,rfl⟩
      · rintro ⟨l,h⟩
        rw [l,h,Nat.add_comm,Nat.div_add_mod]
    have swap (l : List α) : (l.filter (fun x => high x == k/m)).filter (fun x => low x == k%m) =
        (l.filter (fun x => low x == k%m)).filter (fun x => high x == k/m) := by
      rw [List.filter_filter,List.filter_filter]
      exact List.filter_congr (fun _ _ => Bool.and_comm _ _)
    rw [split,split,fh,swap,swap,fl]

def digit (base : ℕ) (h : 0 < base) (key : α → ℕ) (i : ℕ) (x : α) : Fin base :=
  ⟨(key x / base^i) % base,Nat.mod_lt _ h⟩

def sort (base : ℕ) (h : 0 < base) (key : α → ℕ) (xs : List α) :
    ℕ → Measured Visit (List α)
  | 0 => .pure xs
  | i+1 => (sort base h key xs i).bind (distribute (digit base h key i))

theorem pass_spec (base : ℕ) (h : 0 < base) (key : α → ℕ) (xs : List α) (i : ℕ) :
    let y := sort base h key xs i
    y.cost = i * (xs.length + base) ∧ Stable (fun x => key x % base^i) xs y.value := by
  induction i with
  | zero =>
    refine ⟨by simp [sort,Measured.pure],List.Perm.refl _,?_,fun _ => rfl⟩
    apply List.pairwise_of_forall_sublist
    simp [Nat.mod_one]
  | succ i ih =>
    obtain ⟨cost,low⟩ := ih
    obtain ⟨more,high⟩ := distribute_spec (digit base h key i) (sort base h key xs i).value
    rw [low.1.length_eq] at more
    rw [sort]
    refine ⟨by simp only [Measured.bind,cost,more,Nat.succ_mul],?_⟩
    exact (low.combine high (Nat.pow_pos h) (fun x => Nat.mod_lt _ (Nat.pow_pos h))).congr
       (fun x _ => by simp only [Nat.pow_succ, Nat.mod_mul, digit])

theorem sort_spec (base : ℕ) (h : 0 < base) (key : α → ℕ) (xs : List α) (i : ℕ)
    (small : ∀ x ∈ xs, key x < base^i) :
    let y := sort base h key xs i
    y.cost = i * (xs.length + base) ∧ Stable key xs y.value := by
  obtain ⟨cost,low⟩ := pass_spec base h key xs i
  exact ⟨cost, low.congr (fun x hx => Nat.mod_eq_of_lt (small x hx))⟩

end AlgorithmAnalysis.Radix
