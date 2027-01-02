module
public import AlgorithmAnalysis.Graphs.Traversal.Cycle
public import AlgorithmAnalysis.Graphs.Traversal.Lifting
public import Mathlib.Data.Nat.ModEq

/-!
# Doubling windows on a successor graph

A window records the next vertex after the window and the earliest
occurrence of its least label. Starting a long window on a cycle
selects a canonical vertex. Starting just after that vertex recovers
the period from its first return.
-/
@[expose] public section
namespace AlgorithmAnalysis.Functional
open Function Measured Lifting Cycle
variable {n : ℕ} {p : Row n} {x : Fin n}

structure Window (n : ℕ) where
  next : Fin n
  least : Fin n
  offset : ℕ
  deriving Repr

def combine (k : ℕ) (a b : Window n) : Window n :=
  if a.least ≤ b.least then ⟨b.next,a.least,a.offset⟩ else ⟨b.next,b.least,2^k+b.offset⟩

def initial (p : Row n) (x : Fin n) : Window n := ⟨p x,x,0⟩
def double (k : ℕ) (w : Fin n → Window n) (x : Fin n) :=
  let a := w x
  tick Cell (combine k a (w a.next))

def windows (p : Row n) := layers (initial p) double

structure First (p : Row n) (k : ℕ) (x : Fin n) (a : Window n) : Prop where
  next : a.next = p^[2^k] x
  bound : a.offset < 2^k
  hit : p^[a.offset] x = a.least
  minimum : ∀ i, i < 2^k → a.least ≤ p^[i] x
  early : ∀ i, i < 2^k → p^[i] x = a.least → a.offset ≤ i

theorem First.combine_spec {k : ℕ} {a b : Window n} (l : First p k x a)
    (r : First p k a.next b) : First p (k+1) x (combine k a b) := by
  have shift (j : ℕ) : p^[2^k + j] x = p^[j] a.next := by
    rw [l.next,← iterate_add_apply,Nat.add_comm]
  have e : b.next = p^[2^(k+1)] x := by
    rw [r.next,← shift,Nat.pow_succ,Nat.mul_two]
  have size : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ,Nat.mul_two]
  unfold combine
  split
  next le =>
    refine ⟨e,by dsimp; have := l.bound; omega,l.hit,?_,?_⟩
    · intro i hi
      by_cases lt : i < 2^k
      · exact l.minimum _ lt
      · rw [show i = 2^k+(i-2^k) by omega,shift]
        exact le.trans (r.minimum _ (by omega))
    · intro i hi he
      by_cases lt : i < 2^k
      · exact l.early _ lt he
      · exact l.bound.le.trans (by omega)
  next gt =>
    have lt := lt_of_not_ge gt
    refine ⟨e,by dsimp; have := r.bound; omega,(shift _).trans r.hit,?_,?_⟩
    · intro i hi
      by_cases small : i < 2^k
      · exact lt.le.trans (l.minimum _ small)
      · rw [show i = 2^k+(i-2^k) by omega,shift]
        exact r.minimum _ (by omega)
    · intro i hi he
      by_cases small : i < 2^k
      · exact (ne_of_lt (lt.trans_le (l.minimum i small)) he.symm).elim
      · rw [show i = 2^k+(i-2^k) by omega,shift] at he
        dsimp at he ⊢
        have := r.early _ (by omega) he
        omega

theorem windows_spec (p : Row n) (k : ℕ) :
    (windows p k).Ensures (k*n) fun w => ∀ x, First p k x (w x) := by
  have base (i : Fin n) : First p 0 i (initial p i) := by
    refine ⟨rfl,by simp [initial],rfl,?_,fun _ _ _ => Nat.zero_le _⟩
    intro j hj
    rw [show j=0 by simpa using hj]
    exact le_rfl
  have d := layers_spec (initial p) double (First p) (fun _ _ => 1) base
    (fun _ _ r x => ⟨Nat.le_refl _,(r x).combine_spec (r _)⟩) k
  simpa [windows] using d

/-- Forward distance from offset a to residue b on a period t. -/
def gap (t a b : ℕ) := (b+t-a%t)%t

theorem gap_spec {t : ℕ} (pos : 0<t) (a b : ℕ) :
    gap t a b < t ∧ a + gap t a b ≡ b [MOD t] := by
  refine ⟨Nat.mod_lt _ pos,?_⟩
  have le : a%t ≤ b+t := by have := Nat.mod_lt a pos; omega
  unfold Nat.ModEq gap
  rw [Nat.add_mod_mod,← Nat.mod_add_mod,Nat.add_sub_of_le le,Nat.add_mod_right]

theorem periodic {m t : ℕ} (h : Orbit p x m t) {i j : ℕ} (a : m ≤ i) (b : m ≤ j) :
    p^[i] x = p^[j] x ↔ i ≡ j [MOD t] := by
  rcases lt_trichotomy i j with lt|e|gt
  · rw [repeat_iff p h lt,Nat.modEq_iff_dvd' lt.le,and_iff_right a]
  · subst j; exact iff_of_true rfl (Nat.ModEq.refl _)
  · rw [eq_comm,repeat_iff p h gt,and_iff_right b,← Nat.modEq_iff_dvd' gt.le]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem representative {m t : ℕ} (h : Orbit p x m t) {i j : ℕ} (a : m ≤ i) (b : m ≤ j) :
    ∃ d < t, p^[d] (p^[i] x) = p^[j] x := by
  obtain ⟨lt,e⟩ := gap_spec h.1 i j
  refine ⟨_,lt,?_⟩
  rw [← iterate_add_apply,Nat.add_comm]
  exact (periodic h (a.trans (Nat.le_add_right _ _)) b).mpr e

theorem First.onCycle {m t k i : ℕ} {w : Window n} (h : Orbit p x m t) (a : m ≤ i)
    (size : t ≤ 2^k) (b : First p k (p^[i] x) w) :
    w.offset < t ∧ ∀ j, m ≤ j → w.least ≤ p^[j] x := by
  have d := b.hit
  rw [← iterate_add_apply] at d
  obtain ⟨r,lt,e⟩ := representative h a (show m ≤ w.offset+i by omega)
  refine ⟨(b.early _ (lt.trans_le size) (e.trans d)).trans_lt lt,?_⟩
  intro j hj
  obtain ⟨q,u,v⟩ := representative h a hj
  rw [← v]
  exact b.minimum _ (u.trans_le size)

theorem period_spec {m t k : ℕ} (h : Orbit p x m t) (size : m+t ≤ 2^k)
    (w : Fin n → Window n) (first : ∀ i, First p k i (w i)) :
    let a := w (w x).next
    let b := w (p a.least)
    a.offset < t ∧ p^[2^k + a.offset] x = a.least ∧
    (∀ j, m ≤ j → a.least ≤ p^[j] x) ∧ b.offset + 1 = t := by
  let a := w (w x).next
  let b := w (p a.least)
  have fa := first (w x).next
  have fa' : First p k (p^[2^k] x) a := by rw [← (first x).next]; exact fa
  obtain ⟨lt,lo⟩ := fa'.onCycle h (by omega) (by omega)
  have ea : p^[2^k + a.offset] x = a.least := by
    rw [Nat.add_comm,iterate_add_apply,fa'.hit]
  refine ⟨lt,ea,lo,?_⟩
  have fb : First p k (p^[(2^k + a.offset)+1] x) b := by
    rw [iterate_succ_apply',ea]
    exact first _
  obtain ⟨u,v⟩ := fb.onCycle h (by omega) (by omega)
  have same : b.least = a.least := by
    apply le_antisymm
    · rw [← ea]
      exact v _ (by omega)
    · have e := fb.hit
      rw [← iterate_add_apply] at e
      rw [← e]
      exact lo _ (by omega)
  have eq := fb.hit.trans (same.trans ea.symm)
  rw [← iterate_add_apply] at eq
  have dvd := ((repeat_iff p h (by omega : 2^k+a.offset < b.offset+(2^k+a.offset+1))).mp eq.symm).2
  have := Nat.le_of_dvd (by omega) dvd
  change b.offset+1=t
  omega

end AlgorithmAnalysis.Functional
