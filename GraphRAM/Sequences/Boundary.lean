module
public import GraphRAM.Analysis.Divide
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Bool.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Search by predicate probes

The interval starts at `s` and has length `n`. When every test fails, the
right endpoint `s + n` is the answer. The endpoint itself is never probed.
-/

@[expose] public section
namespace GraphRAM.Boundary
open Divide

inductive Probe | test

def First (p : ℕ → Bool) (s n a : ℕ) :=
  s ≤ a ∧ a ≤ s+n ∧ (∀ i, s ≤ i → i < a → p i = false) ∧ (a < s+n → p a = true)

def linear (p : ℕ → Bool) : ℕ → ℕ → Measured Probe ℕ
  | s, 0 => .pure s
  | s, n+1 =>
      (Measured.mk (p s) 1).bind fun ok =>
        if ok then .pure s else linear p (s+1) n

def rule (p : ℕ → Bool) : Rule Probe (ℕ × ℕ) ℕ Prod.snd
  | (s,0) => .pure (.done s)
  | (s,n+1) =>
    let m := n / 2
    (Measured.mk (p (s+m)) 1).map fun yes =>
      if yes then .recur (s,m) (by dsimp [m]; omega) Measured.pure
      else .recur (s+m+1,n-m) (by dsimp; omega) Measured.pure

def binary (p : ℕ → Bool) (s n : ℕ) := solve (rule p) (s,n)

theorem First.unique {p : ℕ → Bool} {s n a b : ℕ}
    (ha : First p s n a) (hb : First p s n b) : a = b := by
  obtain ⟨la,ua,fa,ta⟩ := ha
  obtain ⟨lb,ub,fb,tb⟩ := hb
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (Bool.eq_false_iff.mp (fb a la h) (ta (by omega)))
  · exact h
  · exact False.elim (Bool.eq_false_iff.mp (fa b lb h) (tb (by omega)))

theorem linear_spec (p : ℕ → Bool) (s n : ℕ) :
    let z := linear p s n
    z.cost = min n (z.value+1-s) ∧ First p s n z.value := by
  induction n generalizing s with
  | zero => simp [linear, Measured.pure, First]; intros; omega
  | succ n ih =>
    cases e : p s with
    | true =>
      simp only [linear, Measured.bind, e, ite_true, Measured.pure, First]
      exact ⟨by omega, le_rfl, by omega, by intros; omega, fun _ => trivial⟩
    | false =>
      obtain ⟨cost,l,u,before,last⟩ := ih (s+1)
      simp only [linear, Measured.bind, e, Bool.false_eq_true, ite_false]
      refine ⟨by omega, by omega, by omega, ?_, fun h => last (by omega)⟩
      intro i hi lt
      by_cases eq : i = s
      · exact eq.symm ▸ e
      · exact before _ (by omega) lt

private theorem earlier_false {p : ℕ → Bool} (h : Monotone p)
    {i j : ℕ} (ij : i ≤ j) (e : p j = false) : p i = false :=
  Bool.eq_false_iff.mpr fun t => Bool.eq_false_iff.mp e (Bool.le_iff_imp.mp (h ij) t)

private theorem half (n : ℕ) :
    Nat.clog 2 (n+1+1) = Nat.clog 2 (n - n/2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n+1+1)]
  congr 2
  omega

theorem binary_spec {p : ℕ → Bool} (h : Monotone p) (s n : ℕ) :
    (binary p s n).Ensures (Nat.clog 2 (n+1)) (First p s n) := by
  refine solve_spec (rule p) (fun z => First p z.1 z.2)
    (fun z => Nat.clog 2 (z.2+1)) ?_ (s,n)
  rintro ⟨s, _ | n⟩
  · simp [rule, Measured.pure, Plan.Local, First]; intros; omega
  · cases e : p (s+n/2) with
    | true =>
      simp only [rule, Measured.map, e, ite_true, Plan.Local, Measured.pure]
      rintro a ⟨l,u,before,stop⟩
      refine ⟨?_, l, by omega, before, ?_⟩
      · rw [half]
        have := Nat.clog_mono_right 2 (show n/2 + 1 ≤ n - n/2 + 1 by omega)
        omega
      · intro _
        rcases lt_or_eq_of_le u with lt | eq
        · exact stop lt
        · exact eq.symm ▸ e
    | false =>
      simp only [rule, Measured.map, e, Bool.false_eq_true, ite_false, Plan.Local, Measured.pure]
      rintro a ⟨l,u,before,stop⟩
      refine ⟨by rw [half]; omega, by omega, by omega, ?_, fun lt => stop (by omega)⟩
      intro i _ lt
      by_cases le : i ≤ s + n/2
      · exact earlier_false h le e
      · exact before _ (by omega) lt

theorem agree {p : ℕ → Bool} (h : Monotone p) (s n : ℕ) :
    (binary p s n).value = (linear p s n).value :=
  (binary_spec h s n).2.unique (linear_spec p s n).2

theorem sharp (s n : ℕ) :
    (binary (fun _ => false) s n).cost = Nat.clog 2 (n+1) := by
  refine solve_rel (rule (fun _ => false)) (fun z r => r.cost = Nat.clog 2 (z.2+1)) ?_ (s,n)
  rintro ⟨s, _ | n⟩
  · simp [rule, Measured.pure, Plan.Preserves]
  · simp only [rule, Measured.map, Bool.false_eq_true, ite_false, Plan.Preserves, Measured.pure]
    intro a ha
    rw [half]
    omega

/-! ## Worst-case optimality

A deterministic decision tree may probe any index, including indices outside
the interval. The depth budget applies only to runs on monotone predicates.
-/

inductive Tree
  | answer (a : ℕ)
  | ask (i : ℕ) (yes no : Tree)

def Tree.run (p : ℕ → Bool) : Tree → Measured Probe ℕ
  | .answer a => .pure a
  | .ask i yes no => (Measured.mk (p i) 1).bind fun ok =>
      if ok then yes.run p else no.run p

def binaryTree (s : ℕ) : ℕ → Tree
  | 0 => .answer s
  | n+1 => .ask (s+n/2) (binaryTree s (n/2)) (binaryTree (s+n/2+1) (n-n/2))
termination_by n => n
decreasing_by all_goals omega

theorem binaryTree_run (p : ℕ → Bool) (s n : ℕ) :
    (binaryTree s n).run p = binary p s n := by
  symm
  refine solve_rel (rule p) (fun z r => r = (binaryTree z.1 z.2).run p) ?_ (s,n)
  rintro ⟨s, _ | n⟩
  · simp [rule, Measured.pure, Plan.Preserves, binaryTree, Tree.run]
  · cases e : p (s+n/2) <;>
      simp [rule, Measured.map, e, Plan.Preserves, binaryTree, Tree.run, Measured.bind,
        Measured.pure]

def threshold (b i : ℕ) := decide (b ≤ i)

theorem threshold_mono (b : ℕ) : Monotone (threshold b) := by
  intro i j ij
  exact Bool.le_iff_imp.mpr fun hi => decide_eq_true ((of_decide_eq_true hi).trans ij)

/-- At most 2^d consecutive boundaries can be distinguished in d probes. -/
theorem Tree.capacity (t : Tree) (lo hi d : ℕ)
    (ok : ∀ b, lo ≤ b → b < hi → (t.run (threshold b)).Ensures d (· = b)) :
    hi ≤ lo + 2^d := by
  induction t generalizing lo hi d with
  | answer a =>
    have := Nat.two_pow_pos d
    by_contra! far
    have x : a = lo := (ok lo le_rfl (by omega)).2
    have y : a = lo+1 := (ok (lo+1) (by omega) (by omega)).2
    omega
  | ask i yes no left right =>
    cases d with
    | zero =>
      by_contra! far
      have cost := (ok lo le_rfl (by omega)).1
      simp only [Tree.run, Measured.bind] at cost
      omega
    | succ d =>
      have yl := left lo (min hi (i+1)) d (by
        intro b lb bh
        have run := ok b lb (by omega)
        have h : threshold b i = true := decide_eq_true (by omega)
        simp only [Tree.run, Measured.bind, h, ite_true, Measured.Ensures] at run
        exact ⟨by have := run.1; omega, run.2⟩)
      have nr := right (max lo (i+1)) hi d (by
        intro b lb bh
        have run := ok b (by omega) bh
        have h : threshold b i = false := decide_eq_false (by omega)
        simp only [Tree.run, Measured.bind, h, Bool.false_eq_true, ite_false, Measured.Ensures] at run
        exact ⟨by have := run.1; omega, run.2⟩)
      rw [Nat.pow_succ]
      omega

theorem optimal (s n d : ℕ) :
    (∃ t : Tree, ∀ p, Monotone p → (t.run p).Ensures d (First p s n)) ↔
      Nat.clog 2 (n+1) ≤ d := by
  constructor
  · rintro ⟨t,correct⟩
    have bound := t.capacity s (s+n+1) d (by
      intro b lb bh
      obtain ⟨cost,first⟩ := correct _ (threshold_mono b)
      refine ⟨cost, First.unique first ⟨lb,by omega,?_,?_⟩⟩
      · intro i _ lt
        exact decide_eq_false (by omega)
      · exact fun _ => decide_eq_true le_rfl)
    exact Nat.clog_le_of_le_pow (by omega)
  · intro bound
    refine ⟨binaryTree s n,fun p h => ?_⟩
    rw [binaryTree_run]
    exact (binary_spec h s n).weaken bound (fun _ => id)

/-! ## Exponential search

Probe indices 0, 1, 3, 7, … until the predicate succeeds or the next probe
would leave the interval. Search only the gap between the known boundaries.
-/

def bracket (p : ℕ → Bool) (n s i : ℕ) : Measured Probe ℕ :=
  if i < n then
    (Measured.mk (p i) 1).bind fun ok =>
      if ok then binary p s (i-s) else bracket p n (i+1) (2*i+1)
  else binary p s (n-s)
termination_by n-i
decreasing_by omega

def exponential (p : ℕ → Bool) (n : ℕ) := bracket p n 0 0

private theorem gap {p : ℕ → Bool} (h : Monotone p) {s j n k : ℕ}
    (sj : s ≤ j) (jn : j ≤ n) (early : ∀ t < s, p t = false) (late : j < n → p j = true)
    (high : j + 1 ≤ 2^k) (low : 2^k ≤ 2*s+1) :
    let z := binary p s (j-s)
    z.cost ≤ k ∧ k ≤ Nat.clog 2 (z.value+1) ∧ First p 0 n z.value := by
  obtain ⟨cost,l,u,before,stop⟩ := binary_spec h s (j-s)
  refine ⟨cost.trans (Nat.clog_le_of_le_pow (by omega)), ?_, Nat.zero_le _, by omega, ?_, ?_⟩
  · by_contra! lt
    have bad := Nat.pow_le_pow_right (show 0 < 2 by decide) lt
    rw [Nat.pow_succ] at bad
    have := Nat.le_pow_clog (by decide : 1 < 2) ((binary p s (j-s)).value+1)
    omega
  · intro t _ lt
    rcases lt_or_ge t s with ts | ts
    · exact early t ts
    · exact before t ts lt
  · intro lt
    by_cases eq : (binary p s (j-s)).value = j
    · rw [eq]
      exact late (by omega)
    · exact stop (by omega)

/-- At the start of stage k, the first k probes have failed. -/
private theorem bracket_spec {p : ℕ → Bool} (h : Monotone p) (n s i k : ℕ)
    (sn : s ≤ n) (si : s ≤ i) (width : i ≤ 2*s)
    (pow : i+1 = 2^k) (early : ∀ t < s, p t = false) :
    let z := bracket p n s i
    z.cost + k ≤ 2 * Nat.clog 2 (z.value+1) + 1 ∧ First p 0 n z.value := by
  rw [bracket]
  by_cases inside : i < n
  · cases e : p i with
    | true =>
      obtain ⟨cost,steps,spec⟩ := gap h si inside.le early (fun _ => e) pow.le (by omega)
      simp only [inside, ite_true, Measured.bind]
      exact ⟨by omega, spec⟩
    | false =>
      have ih := bracket_spec h n (i+1) (2*i+1) (k+1) inside (by omega) (by omega)
        (by rw [Nat.pow_succ, ← pow]; omega) (fun t lt => earlier_false h (by omega) e)
      simp only [inside, ite_true, Measured.bind, Bool.false_eq_true, ite_false]
      exact ⟨by have := ih.1; omega, ih.2⟩
  · obtain ⟨cost,steps,spec⟩ := gap (k := k) h sn le_rfl early (by intros; omega)
      (by omega) (by omega)
    simp only [inside, ite_false]
    exact ⟨by omega, spec⟩
termination_by n-i
decreasing_by omega

theorem exponential_spec {p : ℕ → Bool} (h : Monotone p) (n : ℕ) :
    let z := exponential p n
    z.Ensures (2 * Nat.clog 2 (z.value+1) + 1) (First p 0 n) := by
  exact bracket_spec h n 0 0 0 (Nat.zero_le n) le_rfl le_rfl rfl (by intros; omega)

theorem exponential_agree {p : ℕ → Bool} (h : Monotone p) (n : ℕ) :
    (exponential p n).value = (binary p 0 n).value :=
  (exponential_spec h n).2.unique (binary_spec h 0 n).2

/-! ## Equal ranges in a sorted vector -/

variable {α : Type} [LinearOrder α] {n : ℕ}

def lower (a : Vector α n) (x : α) := binary (fun i =>
  if h : i < n then decide (x ≤ a[i]) else true) 0 n

def upper (a : Vector α n) (x : α) := binary (fun i =>
  if h : i < n then decide (x < a[i]) else true) 0 n

private theorem vector_spec (a : Vector α n) (h : Monotone a.get)
    (q : α → Bool) (mq : Monotone q) :
    (binary (fun i => if hi : i < n then q a[i] else true) 0 n).Ensures
      (Nat.clog 2 (n+1)) (fun b => b ≤ n ∧ ∀ i : Fin n, i.val < b ↔ q (a.get i) = false) := by
  let p := fun i => if hi : i < n then q a[i] else true
  have mp : Monotone p := by
    intro i j ij
    by_cases jn : j < n
    · simp only [p, dite_eq_left (lt_of_le_of_lt ij jn), dite_eq_left jn]
      exact mq (h (show (⟨i,by omega⟩ : Fin n) ≤ ⟨j,jn⟩ from ij))
    · simp only [p, dite_eq_right jn]
      exact Bool.le_true _
  apply (binary_spec mp 0 n).weaken le_rfl
  rintro b ⟨_,u,before,last⟩
  refine ⟨by omega, fun i => ?_⟩
  have e : p i.val = q (a.get i) := by rw [show p i.val = q a[i.val] by simp [p]]; rfl
  rw [← e]
  constructor
  · exact before _ (Nat.zero_le _)
  · intro f
    by_contra! le
    exact Bool.eq_false_iff.mp (earlier_false mp le f) (last (by omega))

theorem lower_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (lower a x).Ensures (Nat.clog 2 (n+1))
      (fun l => l ≤ n ∧ ∀ i : Fin n, i.val < l ↔ a.get i < x) := by
  have mq : Monotone (fun y => decide (x ≤ y)) := by
    intro i j le
    exact Bool.le_iff_imp.mpr fun hi => decide_eq_true ((of_decide_eq_true hi).trans le)
  simpa [lower] using vector_spec a h _ mq

theorem upper_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (upper a x).Ensures (Nat.clog 2 (n+1))
      (fun u => u ≤ n ∧ ∀ i : Fin n, i.val < u ↔ a.get i ≤ x) := by
  have mq : Monotone (fun y => decide (x < y)) := by
    intro i j le
    exact Bool.le_iff_imp.mpr fun hi => decide_eq_true ((of_decide_eq_true hi).trans_le le)
  simpa [upper] using vector_spec a h _ mq

def locate (a : Vector α n) (x : α) := (lower a x).bind fun l =>
  (upper a x).map fun u => (l,u)

theorem locate_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (locate a x).Ensures (2 * Nat.clog 2 (n+1))
      (fun b => b.1 ≤ b.2 ∧ b.2 ≤ n ∧ ∀ i : Fin n, a.get i = x ↔ b.1 ≤ i.val ∧ i.val < b.2) := by
  rw [Nat.two_mul]
  apply (lower_spec a h x).bind
  rintro l ⟨ln,ll⟩
  apply (upper_spec a h x).map
  rintro u ⟨un,uu⟩
  refine ⟨?_,un,fun i => ?_⟩
  · change l ≤ u
    by_contra! lt
    have lu := (ll ⟨u, by omega⟩).mp lt
    exact Nat.lt_irrefl u ((uu ⟨u,by omega⟩).mpr lu.le)
  · change a.get i = x ↔ l ≤ i.val ∧ i.val < u
    rw [← not_lt, ll, uu, not_lt, le_antisymm_iff, and_comm]

private theorem count_interval (x : α) (xs : List α) (l u : ℕ)
    (bound : u ≤ xs.length)
    (occurs : ∀ i (hi : i < xs.length), xs[i] = x ↔ l ≤ i ∧ i < u) :
    xs.count x = u - l := by
  induction xs generalizing l u with
  | nil => simp at bound; simp [bound]
  | cons y ys ih =>
    have tail : ys.count x = (u-1) - (l-1) := by
      apply ih
      · simp only [List.length_cons] at bound
        omega
      · intro i hi
        have step := occurs (i+1) (by simpa)
        rw [List.getElem_cons_succ] at step
        rw [step]
        omega
    have head : y = x ↔ l ≤ 0 ∧ 0 < u := occurs 0 (by simp)
    simp only [List.count_cons,tail,beq_iff_eq,head]
    split <;> omega

/-- The equal range has exactly the multiplicity of the query key. -/
theorem locate_count (a : Vector α n) (h : Monotone a.get) (x : α) :
    (locate a x).value.2 - (locate a x).value.1 = a.count x := by
  obtain ⟨_,_,bound,occurs⟩ := locate_spec a h x
  rw [← Vector.count_toList]
  symm
  apply count_interval _ _ _ _ (by simpa)
  intro i hi
  rw [Vector.getElem_toList]
  exact occurs ⟨i,by simpa using hi⟩

theorem locate_mem (a : Vector α n) (h : Monotone a.get) (x : α) :
    x ∈ a ↔ (locate a x).value.1 < (locate a x).value.2 := by
  rw [← Vector.count_pos_iff, ← locate_count a h]
  omega

end GraphRAM.Boundary
