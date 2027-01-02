module
public import AlgorithmAnalysis.Arithmetic.XorWords
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Binary linear bases

Place one pivot at each occupied bit position. Insertion clears that bit
before descending. Distinct sublists of the pivots have distinct XORs,
and reduction preserves all attainable subset XORs.
-/

@[expose] public section
namespace AlgorithmAnalysis.XorBasis
open XorWords Measured
variable {w x y p : ℕ} {xs ys zs : List ℕ}

def total (xs : List ℕ) := xs.foldr (· ^^^ ·) 0

def Span (xs : List ℕ) (x : ℕ) : Prop := ∃ ys, ys.Sublist xs ∧ total ys = x

@[simp] theorem total_cons (x : ℕ) (xs : List ℕ) : total (x::xs) = x ^^^ total xs := rfl

@[simp] theorem span_nil : Span [] x ↔ x = 0 := by simp [Span, total, eq_comm]

theorem span_cons : Span (x::xs) y ↔ Span xs y ∨ Span xs (x ^^^ y) := by
  constructor
  · rintro ⟨zs,sub,rfl⟩
    rcases List.sublist_cons_iff.mp sub with h | ⟨t,rfl,h⟩
    · exact Or.inl ⟨_,h,rfl⟩
    · exact Or.inr ⟨_,h,(cancel _ _).symm⟩
  · rintro (⟨zs,h,rfl⟩ | ⟨zs,h,eq⟩)
    · exact ⟨_, h.cons x, rfl⟩
    · exact ⟨_, h.cons_cons x, by rw [total_cons,eq,cancel]⟩

inductive Basis : ℕ → Type
  | nil : Basis 0
  | skip {w : ℕ} (tail : Basis w) : Basis (w+1)
  | keep {w : ℕ} (p : ℕ) (hp : Pivot w p) (tail : Basis w) : Basis (w+1)

def pivots : {w : ℕ} → Basis w → List ℕ
  | 0, .nil => []
  | _+1, .skip b => pivots b
  | _+1, .keep p _ b => p :: pivots b

def rank (b : Basis w) := (pivots b).length

theorem rank_le (b : Basis w) : rank b ≤ w := by
  unfold rank
  induction b <;> simp only [pivots, List.length_cons, List.length_nil] <;> omega

theorem small (b : Basis w) (h : Span (pivots b) x) : x < 2^w := by
  induction b generalizing x with
  | nil => simp [pivots] at h; simp [h]
  | @skip w b ih => exact Nat.lt_trans (ih h) (up _)
  | @keep w p hp b ih =>
    rw [pivots, span_cons] at h
    rcases h with left | right
    · exact Nat.lt_trans (ih left) (up _)
    · have t := Nat.xor_lt_two_pow hp.2 (Nat.lt_trans (ih right) (up _))
      rwa [cancel] at t

theorem high (hp : Pivot w p) (b : Basis w) (h : ys.Sublist (pivots b)) :
    2^w ≤ total (p::ys) := by
  apply Nat.ge_two_pow_of_testBit
  rw [total_cons, Nat.testBit_xor, hp.bit, Nat.testBit_lt_two_pow (small b ⟨_,h,rfl⟩)]
  rfl

/-- Each represented word has a unique sublist of pivot vectors. -/
theorem unique (b : Basis w) (u : ys.Sublist (pivots b)) (v : zs.Sublist (pivots b))
    (eq : total ys = total zs) : ys = zs := by
  induction b generalizing ys zs with
  | nil => simp [pivots] at u v; rw [u,v]
  | skip _ ih => exact ih u v eq
  | keep p hp b ih =>
    rcases List.sublist_cons_iff.mp u with a | ⟨a,rfl,ha⟩ <;>
      rcases List.sublist_cons_iff.mp v with c | ⟨c,rfl,hc⟩
    · exact ih a c eq
    · have := high hp b hc
      have := small b ⟨_,a,rfl⟩
      omega
    · have := high hp b ha
      have := small b ⟨_,c,rfl⟩
      omega
    · have ht := congrArg (p ^^^ ·) eq
      simp only [total_cons,cancel] at ht
      rw [ih ha hc ht]

inductive Level | visit

def empty : (w : ℕ) → Basis w
  | 0 => .nil
  | w+1 => .skip (empty w)

@[simp] theorem empty_pivots (w : ℕ) : pivots (empty w) = [] := by
  induction w <;> simp_all [empty, pivots]

/-- A free pivot position ends the search as soon as it is used. -/
def insert : {w : ℕ} → Basis w → ℕ → Measured Level (Basis w)
  | 0, .nil, _ => .pure .nil
  | w+1, .skip b, x =>
    (tick Level ()).bind fun _ =>
      if h : Pivot w x then .pure (.keep x h b)
      else (insert b x).map Basis.skip
  | w+1, .keep p hp b, x =>
    (tick Level ()).bind fun _ =>
      (insert b (if x.testBit w then p ^^^ x else x)).map (Basis.keep p hp)

theorem insert_cost (b : Basis w) (x : ℕ) : (insert b x).cost ≤ w := by
  induction b generalizing x with
  | nil => exact Nat.le_refl _
  | skip b ih =>
    simp only [insert, Measured.bind, tick_cost]
    split
    · simp [Measured.pure]
    · rw [Nat.add_comm 1]; exact Nat.add_le_add_right (ih _) _
  | keep p hp b ih =>
    simp only [insert, Measured.bind, Measured.map, tick_cost]
    rw [Nat.add_comm 1]; exact Nat.add_le_add_right (ih _) _

theorem insert_span (b : Basis w) (hx : x < 2^w) (y : ℕ) :
    Span (pivots (insert b x).value) y ↔ Span (x :: pivots b) y := by
  induction b generalizing x y with
  | nil =>
    have e : x = 0 := by simpa using hx
    simp [insert, Measured.pure, pivots, span_cons, e]
  | @skip w b ih =>
    simp only [insert, Measured.bind, pivots]
    split
    · rfl
    next no => exact ih (show x < 2^w from Nat.lt_of_not_ge (fun h => no ⟨h,hx⟩)) y
  | @keep w p hp b ih =>
    simp only [insert, Measured.bind, Measured.map, pivots]
    split
    next bit =>
      have lt := clear hp ⟨Nat.ge_two_pow_of_testBit bit,hx⟩
      simp only [span_cons, ih lt, Nat.xor_assoc, swap x p, cancel]
      tauto
    next bit =>
      have lt := below hx (by simpa using bit)
      simp only [span_cons, ih lt, swap x p]
      tauto

def build (w : ℕ) : List ℕ → Measured Level (Basis w)
  | [] => .pure (empty w)
  | x::xs => (build w xs).bind fun b => insert b x

theorem build_cost (w : ℕ) (xs : List ℕ) : (build w xs).cost ≤ xs.length * w := by
  induction xs with
  | nil => simp [build, Measured.pure]
  | cons x xs ih =>
    rw [build,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (insert_cost _ _)

theorem build_spec (bound : ∀ x ∈ xs, x < 2^w) (y : ℕ) :
    Span (pivots (build w xs).value) y ↔ Span xs y := by
  induction xs generalizing y with
  | nil => simp [build, Measured.pure]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at bound
    rw [build, Measured.bind]
    exact (insert_span _ bound.1 y).trans (by simp only [span_cons, ih bound.2])

theorem reduce (b : Basis w) (hp : Pivot w p) (x : ℕ) :
    Span (p :: pivots b) x ↔ Span (pivots b) (if x.testBit w then p ^^^ x else x) := by
  rw [span_cons]
  split
  next bit =>
    exact or_iff_right_of_imp (fun h => absurd (small b h) (Nat.not_lt_of_ge
      (Nat.ge_two_pow_of_testBit bit)))
  next bit =>
    apply or_iff_left_of_imp
    intro h
    have low := Nat.testBit_lt_two_pow (small b h)
    simp [Nat.testBit_xor, hp.bit, bit] at low

open scoped Classical in
theorem insert_rank (b : Basis w) (hx : x < 2^w) :
    rank (insert b x).value = rank b + if Span (pivots b) x then 0 else 1 := by
  induction b generalizing x with
  | nil =>
    have z : x = 0 := by simpa using hx
    simp [insert, Measured.pure, pivots, z]
  | @skip w b ih =>
    simp only [insert, Measured.bind, pivots]
    split
    next hp =>
      have no : ¬Span (pivots b) x := fun h => Nat.not_lt_of_ge hp.1 (small b h)
      rw [ite_eq_right no]
      rfl
    next no => exact ih (Nat.lt_of_not_ge (fun h => no ⟨h,hx⟩))
  | @keep w p hp b ih =>
    let t := if x.testBit w then p ^^^ x else x
    have ht : t < 2^w := by
      unfold t
      split
      next h => exact clear hp ⟨Nat.ge_two_pow_of_testBit h,hx⟩
      next h => exact below hx (by simpa using h)
    rw [insert, Measured.bind, Measured.map, pivots, reduce _ hp]
    change rank (insert b t).value + 1 = rank b + 1 + _
    rw [ih ht, Nat.add_right_comm]

theorem insert_zero (b : Basis w) : (insert b 0).cost = w := by
  induction b with
  | nil => rfl
  | @skip w b ih =>
    have no : ¬Pivot w 0 := fun h => Nat.not_le_of_gt (Nat.two_pow_pos _) h.1
    simp [insert, Measured.bind, Measured.map, no, ih, Nat.add_comm]
  | keep p hp b ih => simp [insert, Measured.bind, Measured.map, ih, Nat.add_comm]

theorem sharp (w n : ℕ) : (build w (List.replicate n 0)).cost = n*w := by
  induction n with
  | zero => simp [build, Measured.pure]
  | succ n ih =>
    simp only [List.replicate_succ, build, Measured.bind, ih, insert_zero, Nat.succ_mul]

def contains : {w : ℕ} → Basis w → ℕ → Measured Level Bool
  | 0, .nil, x => .pure (x == 0)
  | _+1, .skip b, x => (tick Level ()).bind fun _ => contains b x
  | w+1, .keep p _ b, x =>
    (tick Level ()).bind fun _ => contains b (if x.testBit w then p ^^^ x else x)

theorem contains_spec (b : Basis w) (x : ℕ) :
    ((contains b x).value = true ↔ Span (pivots b) x) ∧ (contains b x).cost = w := by
  induction b generalizing x with
  | nil => simp [contains, Measured.pure, pivots]
  | skip b ih =>
    simp only [contains, Measured.bind, tick_cost, pivots, (ih x).1, (ih x).2,
      Nat.add_comm 1, iff_self, and_self]
  | keep p hp b ih =>
    simp only [contains, Measured.bind, tick_cost, pivots, reduce _ hp, (ih _).1, (ih _).2,
      Nat.add_comm 1, iff_self, and_self]

def maximize : {w : ℕ} → Basis w → ℕ → Measured Level ℕ
  | 0, .nil, x => .pure x
  | _+1, .skip b, x => (tick Level ()).bind fun _ => maximize b x
  | w+1, .keep p _ b, x =>
    (tick Level ()).bind fun _ => maximize b (if x.testBit w then x else x ^^^ p)

structure Best (xs : List ℕ) (x result : ℕ) : Prop where
  witness : ∃ y, Span xs y ∧ result = x ^^^ y
  bound : ∀ y, Span xs y → x ^^^ y ≤ result

theorem maximize_spec (b : Basis w) (x : ℕ) : Best (pivots b) x (maximize b x).value := by
  induction b generalizing x with
  | nil => constructor <;> simp [maximize, Measured.pure, pivots]
  | skip _ ih => exact ih x
  | @keep w p hp b ih =>
    simp only [maximize, Measured.bind, pivots]
    split
    next bit =>
      obtain ⟨u,hu,eq⟩ := (ih x).witness
      refine ⟨⟨u,span_cons.mpr (.inl hu),eq⟩,fun y hy => ?_⟩
      rcases span_cons.mp hy with g | g
      · exact (ih x).bound _ g
      rw [eq]
      apply Nat.le_of_lt
      apply dominates (w := w) (Nat.lt_trans (small b hu) (up _))
        (small (.keep p hp b) hy)
      · simp [Nat.testBit_xor, bit, Nat.testBit_lt_two_pow (small b hu)]
      · have low := Nat.testBit_lt_two_pow (small b g)
        simpa [Nat.testBit_xor, bit, hp.bit] using low
    next bit =>
      obtain ⟨u,hu,eq⟩ := (ih (x ^^^ p)).witness
      rw [Nat.xor_assoc] at eq
      have good : Span (p::pivots b) (p ^^^ u) := span_cons.mpr
        (.inr (by rwa [cancel]))
      refine ⟨⟨_,good,eq⟩,fun y hy => ?_⟩
      rcases span_cons.mp hy with g | g
      · rw [eq]
        apply Nat.le_of_lt
        apply dominates (w := w) (small (.keep p hp b) good)
          (Nat.lt_trans (small b g) (up _))
        · simp [Nat.testBit_xor, bit, hp.bit, Nat.testBit_lt_two_pow (small b hu)]
        · simp [Nat.testBit_xor, bit, Nat.testBit_lt_two_pow (small b g)]
      · simpa only [Nat.xor_assoc,cancel] using (ih (x ^^^ p)).bound _ g

theorem maximize_cost (b : Basis w) (x : ℕ) : (maximize b x).cost = w := by
  induction b generalizing x <;> simp_all [maximize, Measured.bind, Measured.pure, Nat.add_comm]

def maximum (w : ℕ) (xs : List ℕ) := (build w xs).bind fun b => maximize b 0

theorem maximum_spec (bound : ∀ x ∈ xs, x < 2^w) :
    let z := maximum w xs
    Span xs z.value ∧ (∀ y, Span xs y → y ≤ z.value) ∧ z.cost ≤ (xs.length+1)*w := by
  have best := maximize_spec (build w xs).value 0
  obtain ⟨u,hu,eq⟩ := best.witness
  rw [Nat.zero_xor] at eq
  simp only [maximum, Measured.bind, maximize_cost, Nat.succ_mul]
  refine ⟨eq.symm ▸ (build_spec bound u).mp hu, fun y hy => ?_, Nat.add_le_add_right (build_cost _ _) _⟩
  simpa only [Nat.zero_xor] using best.bound _ ((build_spec bound y).mpr hy)

theorem nodup (b : Basis w) : (pivots b).Nodup := by
  induction b with
  | nil => simp [pivots]
  | skip b ih => exact ih
  | keep p hp b ih =>
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih⟩
    have lt := small b ⟨_,List.singleton_sublist.mpr h,rfl⟩
    exact Nat.not_lt_of_ge hp.1 (by simpa [total] using lt)

def distinct (w : ℕ) (xs : List ℕ) := (build w xs).map fun b => 2 ^ rank b

theorem distinct_spec (bound : ∀ x ∈ xs, x < 2^w) :
    (distinct w xs).value = (xs.sublists.map total).toFinset.card ∧
    (distinct w xs).cost ≤ xs.length * w := by
  let b := (build w xs).value
  have eq : (xs.sublists.map total).toFinset =
      ((pivots b).sublists.map total).toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_map, List.mem_sublists]
    exact (build_spec bound y).symm
  have uniqueWords : ((pivots b).sublists.map total).Nodup :=
    (List.nodup_sublists.mpr (nodup b)).map_on fun _ hx _ hy =>
      unique b (List.mem_sublists.mp hx) (List.mem_sublists.mp hy)
  rw [eq, List.toFinset_card_of_nodup uniqueWords, List.length_map, List.length_sublists]
  exact ⟨rfl,build_cost _ _⟩

end AlgorithmAnalysis.XorBasis
