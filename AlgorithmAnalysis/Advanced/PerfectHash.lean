module
public import AlgorithmAnalysis.Advanced.Hashing
public import AlgorithmAnalysis.Advanced.QuickMean

/-! Static perfect hashing. First reject partitions with more than 2n
ordered colliding pairs. For a bucket of size k, reserve 2k² slots and
retry its seed until distinct. A trial initializes its slots and inserts
its keys. The construction model charges one unit per slot and insertion.
Random seeds are uniform and independent, hash evaluation has unit cost. -/

@[expose] public section
namespace AlgorithmAnalysis.PerfectHash
open Finset
variable {K H B J : Type} [DecidableEq K] [DecidableEq B]
  [Fintype H] [Fintype B] [Fintype J]

def bucket (s : Finset K) (f : K → B) (b : B) := s.filter fun x => f x = b
def pairs (s : Finset K) (f : K → B) :=
  ∑ x ∈ s, ∑ y ∈ s.erase x, if f x = f y then 1 else (0:ℕ)

def universal (f : H → K → B) (w : ℕ) := ∀ x y, x ≠ y →
    w * (∑ h, if f h x = f h y then 1 else (0:ℕ)) ≤ Fintype.card H

omit [Fintype B] in
theorem collisions (s : Finset K) (f : H → K → B) (w : ℕ) (u : universal f w) :
    w * (∑ h, pairs s (f h)) ≤ s.card^2 * Fintype.card H := by
  unfold pairs
  rw [sum_comm,mul_sum,pow_two,mul_assoc,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm,mul_sum]
  have e := sum_le_sum (s := s.erase x) (f := fun y =>
      w * ∑ h, if f h x = f h y then 1 else (0:ℕ)) (g := fun _ => Fintype.card H)
    (fun y hy => u x y (Ne.symm (mem_erase.mp hy).1))
  rw [sum_const,smul_eq_mul] at e
  exact e.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))

omit [Fintype B] in
theorem perfect (s : Finset K) (f : K → B) : pairs s f = 0 ↔ Set.InjOn f ↑s := by
  simp only [pairs,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_erase]
  constructor
  · intro h x hx y hy eq
    by_contra n
    have z := h x hx y ⟨Ne.symm n,hy⟩
    simp [eq] at z
  · intro h x hx y hy
    exact ite_eq_right (fun e => hy.1 (h hx hy.2 e).symm)

theorem energy (s : Finset K) (f : K → B) :
    ∑ b, (bucket s f b).card^2 = s.card + pairs s f := by
  have row (x : K) (hx : x ∈ s) : (bucket s f (f x)).card =
      1 + ∑ y ∈ s.erase x, if f x = f y then 1 else (0:ℕ) := by
    have e := sum_erase_add s (fun y => if f x = f y then 1 else (0:ℕ)) hx
    simp only [ite_true] at e
    rw [add_comm, e, sum_boole,Nat.cast_id]
    congr 1
    ext; simp [bucket,eq_comm]
  have eq := sum_fiberwise_of_maps_to (s := s) (t := univ) (g := f)
    (fun _ _ => mem_univ _) (fun x => (bucket s f (f x)).card)
  calc
    _ = ∑ x ∈ s, (bucket s f (f x)).card := by
      rw [← eq]
      refine sum_congr rfl fun b _ => ?_
      trans ∑ _x ∈ bucket s f b, (bucket s f b).card
      · simp [pow_two]
      · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_congr rfl row,sum_add_distrib]; simp [pairs]

omit [DecidableEq K] [DecidableEq B] in
theorem threshold (f : H → ℕ) (a : ℕ) :
    (a+1)*Trials.count (fun h => a < f h) ≤ ∑ h, f h := by
  classical
  unfold Trials.count
  rw [Fintype.card_subtype,mul_comm,← smul_eq_mul,← sum_const,sum_filter]
  exact sum_le_sum fun h _ => by split <;> omega

omit [Fintype B] in
theorem first (s : Finset K) (f : H → K → B) (u : universal f s.card) :
    2*Trials.count (fun h => 2*s.card < pairs s (f h)) ≤ Fintype.card H := by
  have b := threshold (fun h => pairs s (f h)) (2*s.card)
  by_cases ne : s.card = 0
  · rw [card_eq_zero.mp ne] at b ⊢
    simp [pairs] at b ⊢
    unfold Trials.count
    simp
  have c := collisions s f _ u
  have d : ∑ h, pairs s (f h) ≤ s.card * Fintype.card H := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ne)
    simpa [pow_two,mul_assoc] using c
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ne)
  nlinarith

omit [Fintype B] in
theorem second (s : Finset K) (f : J → K → B) (u : universal f (2*s.card^2)) :
    2*Trials.count (fun h => 0 < pairs s (f h)) ≤ Fintype.card J := by
  have b := threshold (fun h => pairs s (f h)) 0
  by_cases ne : s.card = 0
  · rw [card_eq_zero.mp ne] at b ⊢
    simp [pairs] at b ⊢
    unfold Trials.count
    simp
  have c := collisions s f _ u
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero ne) 2)
  rw [mul_left_comm,← mul_assoc]
  simp only [zero_add,one_mul] at b
  exact (Nat.mul_le_mul_left _ b).trans c


section Retry
variable [Nonempty H]
/-- A trial of cost c with b bad seeds out of m. The expectation
satisfies (m-b)E = mc. The finite identity below also computes all
truncations and identifies their residual exactly. -/
def price (m b c : ℕ) : ℚ := (m:ℚ)*c / (m-b:ℚ)

def capped (m b c : ℕ) : ℕ → ℚ
  | 0 => 0
  | r+1 => c + (b:ℚ)/m * capped m b c r

theorem retry {m b : ℕ} (pos : 0 < m) (ok : 2*b ≤ m) (c : ℕ) :
    price m b c ≤ 2*c ∧ ∀ r, capped m b c r + ((b:ℚ)/m)^r * price m b c = price m b c := by
  have mp : (0:ℚ) < m := by exact_mod_cast pos
  have bp : (0:ℚ) < (m:ℚ)-b := sub_pos.mpr (by exact_mod_cast (show b < m by omega))
  have le : 2*(b:ℚ) ≤ m := by exact_mod_cast ok
  constructor
  · unfold price
    rw [div_le_iff₀ bp]
    nlinarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℚ) c)]
  · intro r
    induction r with
    | zero => simp [capped]
    | succ r ih =>
      rw [capped,pow_succ',mul_assoc,add_assoc,← mul_add,ih]
      unfold price
      field_simp
      ring

theorem accept (bad : H → Prop) (h : 2*Trials.count bad ≤ Fintype.card H) :
    (∃ x, ¬bad x) ∧ ∀ r, 2^r * Trials.count (fun t : Fin r → H =>
      ∀ i, bad (t i)) ≤ Fintype.card (Fin r → H) := by
  classical
  refine ⟨?_,fun r => Trials.amplify bad _ _ h⟩
  by_contra! all
  have e : Trials.count bad = Fintype.card H := by
    unfold Trials.count
    rw [Fintype.card_subtype,filter_true_of_mem (by exact fun i _ => all i),card_univ]
  have := Fintype.card_pos (α := H)
  omega
end Retry

def cells (s : Finset K) (f : K → B) := ∑ b, 2*(bucket s f b).card^2

theorem linear_space (s : Finset K) (f : K → B) (ok : pairs s f ≤ 2*s.card) :
    cells s f ≤ 6*s.card ∧ (∑ b, (bucket s f b).card) = s.card := by
  constructor
  · rw [cells,← mul_sum,energy]; omega
  · simpa [bucket] using sum_card_fiberwise_eq_card_filter s univ f

variable (s : Finset K) (f : H → K → B) (g : ℕ → J → K → ℕ)
def off (h : H) (seed : B → J) (x : K) :=
  g (bucket s (f h) (f h x)).card (seed (f h x)) x

def Good (h : H) (seed : B → J) :=
  pairs s (f h) ≤ 2*s.card ∧ ∀ b,
    let a := bucket s (f h) b
    pairs a (g a.card (seed b)) = 0

/-- Only positive-size buckets require a range guarantee.
Empty buckets are rejected before a secondary hash evaluation. -/
def Sized := ∀ k, 0 < k → ∀ j x, g k j x < 2*k^2

omit [Fintype H] [Fintype B] [Fintype J] in
theorem address (h : H) (seed : B → J) (ok : Good s f g h seed) (sz : Sized g) :
    Set.InjOn (fun x => (f h x,off s f g h seed x)) ↑s ∧
    ∀ x ∈ s, off s f g h seed x < 2*(bucket s (f h) (f h x)).card^2 := by
  constructor
  · intro x hx y hy eq
    obtain ⟨e,m⟩ := Prod.mk.inj eq
    unfold off at m
    rw [e] at m
    refine (perfect _ _).mp (ok.2 (f h y)) ?_ ?_ m
    · exact mem_filter.mpr ⟨hx,e⟩
    · exact mem_filter.mpr ⟨hy,rfl⟩
  · intro x hx
    exact sz (bucket s (f h) (f h x)).card (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) _ _

variable [Nonempty H] [Nonempty J]
omit [Fintype B] in
theorem construct (u : universal f s.card)
    (v : ∀ k, universal (g k) (2*k^2)) :
    ∃ h seed, Good s f g h seed := by
  obtain ⟨h,he⟩ := (accept _ (first s f u)).1
  have a (b : B) : ∃ j, pairs (bucket s (f h) b) (g (bucket s (f h) b).card j) = 0 := by
    obtain ⟨j,ok⟩ := (accept _ (second (bucket s (f h) b) _ (v _))).1
    exact ⟨j,Nat.eq_zero_of_not_pos ok⟩
  choose seed hs using a
  exact ⟨h,seed,le_of_not_gt he,hs⟩

noncomputable def construction (h : H) : ℚ :=
  price (Fintype.card H) (Trials.count (fun i => 2*s.card < pairs s (f i))) (2*s.card) +
  ∑ b, let a := bucket s (f h) b
       price (Fintype.card J) (Trials.count (fun j => 0 < pairs a (g a.card j)))
         (2*a.card^2 + a.card)

theorem expected (u : universal f s.card) (v : ∀ k, universal (g k) (2*k^2))
    (h : H) (ok : pairs s (f h) ≤ 2*s.card) : construction s f g h ≤ 18*s.card := by
  have p := (retry Fintype.card_pos (first s f u) (2*s.card)).1
  have a := sum_le_sum (s := univ) (fun b _ =>
    (retry Fintype.card_pos (second (bucket s (f h) b) _ (v _))
      (2*(bucket s (f h) b).card^2 + (bucket s (f h) b).card)).1)
  refine (add_le_add p a).trans ?_
  obtain ⟨lim,e⟩ := linear_space s (f h) ok
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib,e]
  change _ + 2*(((cells s (f h)+s.card:ℕ):ℚ)) ≤ _
  exact_mod_cast (show 2*(2*s.card)+2*(cells s (f h)+s.card) ≤ 18*s.card by omega)


end AlgorithmAnalysis.PerfectHash

namespace AlgorithmAnalysis.PerfectHash
open Finset
variable {K H B J : Type} [DecidableEq K] [DecidableEq B]

structure Table (B J K : Type) where
  header : B → ℕ × J
  cell : B → ℕ → Option K

inductive Reads

def lookup (f : K → B) (g : ℕ → J → K → ℕ) (t : Table B J K) (x : K) :
    Measured Reads Bool :=
  let b := f x
  let u := t.header b
  if u.1 = 0 then ⟨false,1⟩ else
    ⟨decide (t.cell b (g u.1 u.2 x) = some x),2⟩

theorem realize (s : Finset K) (f : H → K → B) (g : ℕ → J → K → ℕ)
    (h : H) (seed : B → J) (ok : Good s f g h seed) (sz : Sized g) :
    ∃ t : Table B J K,
      (∀ b, t.header b = ((bucket s (f h) b).card,seed b)) ∧
      (∀ b i, 2*(bucket s (f h) b).card^2 ≤ i → t.cell b i = none) ∧
      ∀ x, (lookup (f h) g t x).value = decide (x ∈ s) ∧
        (lookup (f h) g t x).cost ≤ 2 := by
  classical
  let atCell := fun b i x => x ∈ s ∧ f h x = b ∧ off s f g h seed x = i
  let cell := fun b i => if e : ∃ x, atCell b i x then some e.choose else none
  let t : Table B J K := ⟨fun b => ((bucket s (f h) b).card,seed b),cell⟩
  obtain ⟨inj,inside⟩ := address s f g h seed ok sz
  have result (x : K) : cell (f h x) (off s f g h seed x) = some x ↔ x ∈ s := by
    unfold cell
    split
    · rename_i e
      obtain ⟨m,b,i⟩ := e.choose_spec
      rw [Option.some.injEq]
      exact ⟨fun a => a ▸ m,fun hx => inj m hx (Prod.ext b i)⟩
    · rename_i e
      exact ⟨by simp, fun hx => (e ⟨x,hx,rfl,rfl⟩).elim⟩
  refine ⟨t,fun _ => rfl,?_,?_⟩
  · intro b i lim
    change cell b i = none
    unfold cell
    split
    · rename_i e
      obtain ⟨x,hx,rfl,rfl⟩ := e
      exact (Nat.not_le.mpr (inside x hx) lim).elim
    · rfl
  · intro x
    simp only [lookup,t]
    split
    · rename_i empty
      have no : x ∉ s := fun hx => by
        have p := inside x hx
        rw [empty] at p
        omega
      simp [no]
    · change decide (cell (f h x) (off s f g h seed x) = some x) = decide (x ∈ s) ∧ 2 ≤ 2
      simp [result]

theorem space [Fintype B] (s : Finset K) (f : K → B)
    (n : Fintype.card B = s.card) (ok : pairs s f ≤ 2*s.card) :
    Fintype.card B + cells s f ≤ 7*s.card := by
  have := (linear_space s f ok).1
  omega

end AlgorithmAnalysis.PerfectHash
