module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Log

/-!
# Binary lifting for successor maps and lowest common ancestors

Table construction counts cached entries. Queries count bit tests,
level comparisons and the final parent step when required.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lifting

abbrev Row (n : ℕ) := Fin n → Fin n
inductive Cell | write
inductive Test | bit | level | final

variable {n : ℕ}

def build (f : Row n) : ℕ → Measured Cell (List (Row n))
  | 0 => .pure []
  | k+1 => (Measured.tabulate (fun x => (⟨f x,1⟩ : Measured Cell (Fin n)))).bind fun g =>
      (build (g ∘ g) k).map (g :: ·)

def jump : List (Row n) → ℕ → Fin n → Measured Test (Fin n)
  | [], _, x => .pure x
  | f::l, d, x => (Measured.mk (decide (d % 2 = 1)) 1).bind fun yes =>
      jump l (d/2) (if yes then f x else x)

def together : List (Row n) → Fin n → Fin n → Measured Test (Fin n × Fin n)
  | [], x, y => .pure (x,y)
  | g::l, x, y =>
    (together l x y).bind fun (a,b) =>
      (Measured.mk (g a,g b) 1).map fun (u,v) => if u = v then (a,b) else (u,v)

structure Rooted (p : Row n) (d : Fin n → ℕ) (r : Fin n) : Prop where
  zero : ∀ x, d x = 0 ↔ x = r
  root : p r = r
  step : ∀ x, d (p x) = d x - 1

def ancestor (p : Row n) (x z : Fin n) := ∃ j, p^[j] x = z

def Lowest (p : Row n) (x y z : Fin n) :=
  ancestor p x z ∧ ancestor p y z ∧ ∀ w, ancestor p x w → ancestor p y w → ancestor p z w

def lca (p : Row n) (d : Fin n → ℕ) (rows : List (Row n)) (x y : Fin n) :=
  let h := min (d x) (d y)
  (jump rows (d x - h) x).bind fun a =>
    (jump rows (d y - h) y).bind fun b =>
      if a = b then .pure a
      else (together rows a b).bind fun q => ⟨p q.1,1⟩

open Function

theorem build_succ (p : Row n) (k : ℕ) :
    build p (k + 1) = ⟨p :: (build (p ∘ p) k).value, n + (build (p ∘ p) k).cost⟩ := by
  simp [build, Measured.bind, Measured.map]

theorem square (p : Row n) (j : ℕ) : (p ∘ p)^[j] = p^[2*j] :=
  (iterate_mul p 2 j).symm

/-- At row index `j` the cached cell at `x` is the result of applying
the successor function to `x` exactly `2^j` times. -/
theorem build_spec (p : Row n) (k : ℕ) :
    let q := build p k
    q.cost = k * n ∧ q.value.length = k ∧
      ∀ j, j < k → q.value[j]? = some (p^[2^j]) := by
  induction k generalizing p with
  | zero => simp [build, Measured.pure]
  | succ k ih =>
    obtain ⟨cost, size, atRow⟩ := ih (p ∘ p)
    rw [build_succ]
    refine ⟨by dsimp only; rw [cost, Nat.succ_mul, Nat.add_comm], ?_, ?_⟩
    · simpa only [List.length_cons] using congrArg Nat.succ size
    intro j lt
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getElem?_cons_succ, atRow j (by omega), square, Nat.pow_succ']

/-- A jump examines the low bit, then continues in the table for the
squared successor map. The count includes leading zero bits. -/
theorem jump_spec (p : Row n) (k d : ℕ) (x : Fin n) (h : d < 2^k) :
    jump (build p k).value d x = ⟨p^[d] x,k⟩ := by
  induction k generalizing p d x with
  | zero =>
    rw [pow_zero] at h
    have : d = 0 := by omega
    subst d
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have bound : d / 2 < 2^k := by omega
    simp only [build_succ, jump, Measured.bind, decide_eq_true_eq,
      ih (p ∘ p) _ _ bound, square, Nat.add_comm 1 k]
    split
    next odd =>
      have eq : p^[d] x = p^[2*(d/2)] (p x) := by
        rw [← iterate_succ_apply, show (2 * (d/2)).succ = d by omega]
      rw [eq]
    next even => rw [show 2 * (d/2) = d by omega]

/-- A table of height `k` reads only the low `k` bits of any jump length.
This applies to arbitrary successor maps, including cyclic ones. -/
theorem jump_mod (p : Row n) (k d : ℕ) (x : Fin n) :
    jump (build p k).value d x = ⟨p^[d % 2^k] x,k⟩ := by
  rw [← jump_spec p k _ x (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  induction k generalizing p d x with
  | zero => rfl
  | succ k ih =>
    simp only [build_succ, jump, Measured.bind, Nat.pow_succ, Nat.mod_mul_left_mod,
      Nat.mod_mul_left_div_self]
    rw [ih (p ∘ p) (d/2)]

theorem coalesced {p : Row n} {x y : Fin n} {j i : ℕ}
    (same : p^[j] x = p^[j] y) (le : j ≤ i) : p^[i] x = p^[i] y := by
  rw [← Nat.sub_add_cancel le, iterate_add_apply, iterate_add_apply, same]

/-- With the rows visited from large jumps to small, a tentative jump
is kept precisely when it still leaves the vertices distinct. -/
theorem together_spec (p : Row n) (k j : ℕ) (x y : Fin n) (h : j < 2^k)
    (dif : p^[j] x ≠ p^[j] y) (same : p^[j+1] x = p^[j+1] y) :
    together (build p k).value x y = ⟨(p^[j] x,p^[j] y),k⟩ := by
  induction k generalizing p j with
  | zero =>
    rw [pow_zero] at h
    have : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have sep : (p ∘ p)^[j/2] x ≠ (p ∘ p)^[j/2] y := by
      rw [square]
      exact fun e => dif (coalesced e (by omega))
    have meet : (p ∘ p)^[j/2+1] x = (p ∘ p)^[j/2+1] y := by
      rw [square]
      exact coalesced same (by omega)
    have result := ih (p ∘ p) (j/2) (by omega) sep meet
    simp only [build_succ, together, Measured.bind, Measured.map, result, square]
    by_cases even : 2 * (j/2) = j
    · rw [even, ← iterate_succ_apply' p, ← iterate_succ_apply' p, ite_eq_left same]
    · have odd : (2 * (j/2)).succ = j := by omega
      rw [← iterate_succ_apply' p, ← iterate_succ_apply' p, odd, ite_eq_right dif]

section Root

variable {p : Row n} {d : Fin n → ℕ} {r x y z w : Fin n}

theorem ancestor.trans (u : ancestor p x y) (v : ancestor p y z) : ancestor p x z := by
  obtain ⟨i, rfl⟩ := u
  obtain ⟨j, rfl⟩ := v
  exact ⟨j + i, iterate_add_apply ..⟩

theorem Rooted.depth (h : Rooted p d r) (x : Fin n) (j : ℕ) :
    d (p^[j] x) = d x - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', h.step, ih]
    omega

theorem Rooted.hit (h : Rooted p d r) (x : Fin n) : p^[d x] x = r :=
  (h.zero _).mp (by rw [h.depth, Nat.sub_self])

/-- A vertex and the ancestors up to and including its root have
pairwise distinct depths. -/
theorem Rooted.depth_lt (h : Rooted p d r) (x : Fin n) : d x < n := by
  let f : Fin (d x + 1) → Fin n := fun i => p^[i.val] x
  have inj : Injective f := by
    intro i j eq
    have dep := congrArg d eq
    simp only [f, h.depth] at dep
    exact Fin.ext (by omega)
  change d x + 1 ≤ n
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- The depth difference gives the exact jump to any ancestor, including
the root where further applications of the parent map have no effect. -/
theorem Rooted.ancestor_depth (h : Rooted p d r) (a : ancestor p x z) :
    d z ≤ d x ∧ p^[d x - d z] x = z := by
  obtain ⟨j, rfl⟩ := a
  rw [h.depth]
  refine ⟨Nat.sub_le _ _, ?_⟩
  by_cases le : j ≤ d x
  · rw [Nat.sub_sub_self le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le), Nat.sub_zero, h.hit]
    exact ((h.zero _).mp (by rw [h.depth]; omega)).symm

theorem Rooted.antisymm (h : Rooted p d r) (a : ancestor p x y)
    (b : ancestor p y x) : x = y := by
  have eq := le_antisymm (h.ancestor_depth b).1 (h.ancestor_depth a).1
  have step := (h.ancestor_depth a).2
  rw [eq, Nat.sub_self] at step
  exact step

theorem Lowest.unique (h : Rooted p d r) (a : Lowest p x y z)
    (b : Lowest p x y w) : z = w :=
  h.antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem Rooted.align (h : Rooted p d r) (a : ancestor p x w)
    {m : ℕ} (lo : d w ≤ m) (hi : m ≤ d x) :
    p^[m - d w] (p^[d x - m] x) = w := by
  rw [← iterate_add_apply, show m - d w + (d x - m) = d x - d w by omega]
  exact (h.ancestor_depth a).2

/-- Once the starting depths agree, the first coalescence is the lowest
common ancestor. Any common ancestor must occur at equal offsets. -/
theorem Rooted.first (h : Rooted p d r) (x y : Fin n) (i : ℕ) :
    let m := min (d x) (d y)
    let a := p^[d x - m] x
    let b := p^[d y - m] y
    p^[i] a = p^[i] b → (∀ j, p^[j] a = p^[j] b → i ≤ j) → Lowest p x y (p^[i] a) := by
  intro m a b eq first
  have ax : ancestor p x a := ⟨_, rfl⟩
  have by' : ancestor p y b := ⟨_, rfl⟩
  refine ⟨ax.trans ⟨i, rfl⟩, by'.trans ⟨i, eq.symm⟩, ?_⟩
  intro w u v
  have lo : d w ≤ m := le_min (h.ancestor_depth u).1 (h.ancestor_depth v).1
  have aw : p^[m - d w] a = w := h.align u lo (min_le_left _ _)
  have bw : p^[m - d w] b = w := h.align v lo (min_le_right _ _)
  have le := first (m - d w) (aw.trans bw.symm)
  exact ⟨m - d w - i, by rw [← iterate_add_apply, Nat.sub_add_cancel le, aw]⟩

/-- A query tests a bit at each level of both alignment jumps. Distinct
aligned vertices require a comparison at each level and a final parent step. -/
theorem lca_exact (h : Rooted p d r) {k : ℕ} (hx : d x < 2^k) (hy : d y < 2^k) :
    let m := min (d x) (d y)
    let a := p^[d x - m] x
    let b := p^[d y - m] y
    let q := lca p d (build p k).value x y
    q.cost = (if a = b then 2*k else 3*k+1) ∧ Lowest p x y q.value := by
  intro m a b q
  have left : jump (build p k).value (d x - m) x = ⟨a, k⟩ :=
    jump_spec _ _ _ _ ((Nat.sub_le _ _).trans_lt hx)
  have right : jump (build p k).value (d y - m) y = ⟨b, k⟩ :=
    jump_spec _ _ _ _ ((Nat.sub_le _ _).trans_lt hy)
  have ma : d a = m := (h.depth _ _).trans (Nat.sub_sub_self (min_le_left _ _))
  have mb : d b = m := (h.depth _ _).trans (Nat.sub_sub_self (min_le_right _ _))
  have meet : p^[m] a = p^[m] b := by
    have ua := h.hit a
    have ub := h.hit b
    rw [ma] at ua
    rw [mb] at ub
    exact ua.trans ub.symm
  have ex : ∃ i, p^[i] a = p^[i] b := ⟨m, meet⟩
  have low : Lowest p x y (p^[Nat.find ex] a) :=
    h.first x y _ (Nat.find_spec ex) (fun _ e => Nat.find_min' ex e)
  unfold m at left right
  simp only [q, lca, left, right, Measured.bind]
  by_cases eq : a = b
  · rw [(Nat.find_eq_zero ex).mpr eq] at low
    simp only [ite_eq_left eq, Measured.pure]
    exact ⟨by omega, low⟩
  · have pos : Nat.find ex ≠ 0 := fun e => eq ((Nat.find_eq_zero ex).mp e)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have bound := Nat.find_min' ex meet
    have small : m < 2^k := (min_le_left _ _).trans_lt hx
    have dif := Nat.find_min ex (show j < Nat.find ex by omega)
    have same := Nat.find_spec ex
    rw [hj] at same low
    have joint := together_spec p k j a b (by omega) dif same
    rw [iterate_succ_apply'] at low
    simp only [ite_eq_right eq, joint]
    exact ⟨by omega, low⟩

end Root

theorem lca_spec {p : Row n} {d : Fin n → ℕ} {r x y : Fin n} (h : Rooted p d r)
    {k : ℕ} (hx : d x < 2^k) (hy : d y < 2^k) :
    (lca p d (build p k).value x y).Ensures (3*k+1) (Lowest p x y) := by
  obtain ⟨cost, low⟩ := lca_exact h hx hy
  refine ⟨?_, low⟩
  rw [cost]
  split <;> omega

/-- A table with ceiling-logarithmic height covers all queries, regardless
of the shape of the tree. -/
theorem lca_clog {p : Row n} {d : Fin n → ℕ} {r : Fin n} (h : Rooted p d r)
    (x y : Fin n) :
    (lca p d (build p (Nat.clog 2 n)).value x y).Ensures
      (3 * Nat.clog 2 n + 1) (Lowest p x y) := by
  have enough := Nat.le_pow_clog (by decide : 1 < 2) n
  exact lca_spec h ((h.depth_lt x).trans_le enough) ((h.depth_lt y).trans_le enough)

end AlgorithmAnalysis.Lifting
