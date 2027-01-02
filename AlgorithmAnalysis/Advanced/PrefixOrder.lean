module
public import AlgorithmAnalysis.Advanced.Kasai
public import AlgorithmAnalysis.DataStructures.SparseTable

/-! Substring comparisons from ranks and adjacent longest common prefixes.
Words may coincide. Only the rank ordering and adjacent LCPs are needed. -/
@[expose] public section
namespace AlgorithmAnalysis.PrefixOrder
open Kasai SparseTable Windows

theorem triple (a b c : Word) (ab : a ≤ b) (bc : b ≤ c) :
    lcp a c = min (lcp a b) (lcp b c) := by
  induction a generalizing b c with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [List.le_nil] at ab
    | cons y ys =>
      cases c with
      | nil => simp [lcp]
      | cons z zs =>
        rw [List.cons_le_cons_iff] at ab bc
        by_cases eq : x=z
        · have e : x=y ∧ y=z ∧ xs ≤ ys ∧ ys ≤ zs := by grind
          simp only [lcp,ite_eq_left eq,ite_eq_left e.1,ite_eq_left e.2.1,ih _ _ e.2.2.1 e.2.2.2]
          omega
        · by_cases h : x=y
          · simp [lcp,eq,show y ≠ z by omega]
          · simp [lcp,eq,h]

theorem prefix_le (a b : Word) (ab : a ≤ b) (m n : ℕ) (ma : m ≤ a.length) (nb : n ≤ b.length) :
    a.take m ≤ b.take n ↔ m ≤ n ∨ lcp a b < n := by
  induction a generalizing b m n with
  | nil => simp [List.nil_le] at *; omega
  | cons x xs ih =>
    cases b with
    | nil => simp [List.le_nil] at ab
    | cons y ys =>
      cases m with
      | zero => simp [List.nil_le]
      | succ m =>
        cases n with
        | zero => simp [List.le_nil]
        | succ n =>
          rw [List.cons_le_cons_iff] at ab
          simp only [List.length_cons,Nat.succ_le_succ_iff] at ma nb
          rcases ab with lt|⟨rfl,h⟩
          · simp [List.cons_le_cons_iff,lt,lcp,ne_of_lt lt]
          · simp [List.cons_le_cons_iff,lcp,ih _ h m n ma nb]; omega

structure Adjacent (w : ℕ → Word) (a : Array ℕ) : Prop where
  sorted : ∀ i j, i ≤ j → j ≤ a.size → w i ≤ w j
  entries : ∀ i, (h : i < a.size) → a[i] = lcp (w i) (w (i+1))

variable {w : ℕ → Word} {a : Array ℕ} {t : Table (min : ℕ → ℕ → ℕ)}

theorem Adjacent.one (ok : Adjacent w a) {i : ℕ} (hi : i < a.size) :
    segment min a.toList i (i+1) = some (lcp (w i) (w (i+1))) := by
  rw [segment,Nat.add_sub_cancel_left,List.drop_eq_getElem_cons (by simpa using hi)]
  simp [reduce,ok.entries i hi]

theorem Adjacent.minimum (ok : Adjacent w a) (i j : ℕ) (ij : i < j) (ja : j ≤ a.size) :
    segment min a.toList i j = some (lcp (w i) (w j)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst i; exact ok.one ja
    · rw [join min a.toList (show i ≤ j by omega) (Nat.le_succ j),
        ih (by omega) (by omega),ok.one ja,
        triple (w i) (w j) (w (j+1)) (ok.sorted _ _ (by omega) (by omega))
          (ok.sorted _ _ (by omega) ja)]
      rfl

def common (t : Table (min : ℕ → ℕ → ℕ)) (i j : ℕ) :=
  (t.query i j).map (fun k => k.getD 0)

theorem Adjacent.common_spec (ok : Adjacent w a) (tab : Represents min t a)
    {i j : ℕ} (ij : i < j) (ja : j ≤ a.size) :
    (common t i j).value = lcp (w i) (w j) ∧ (common t i j).cost = 1 := by
  obtain ⟨v,c⟩ := tab.query_spec i j
  rw [List.drop_take] at v
  have e := ok.minimum i j ij ja
  unfold segment at e
  simp [common,Measured.map,v,e,c,ja,ij]

/-- Compare two prefixes of words at increasing ranks, also allowing ties. -/
def le (t : Table (min : ℕ → ℕ → ℕ)) (i j m n : ℕ) : Measured Combine Bool :=
  if m ≤ n then .pure true else
    (common t i j).map fun k => decide (k<n)

theorem Adjacent.le_spec (ok : Adjacent w a) (tab : Represents min t a)
    {i j : ℕ} (ij : i < j) (ja : j ≤ a.size) (m n : ℕ)
    (mi : m ≤ (w i).length) (nj : n ≤ (w j).length) :
    ((le t i j m n).value = true ↔ (w i).take m ≤ (w j).take n) ∧
    (le t i j m n).cost = if m ≤ n then 0 else 1 := by
  obtain ⟨v,c⟩ := ok.common_spec tab ij ja
  rw [prefix_le _ _ (ok.sorted _ _ ij.le ja) m n mi nj]
  by_cases h : m ≤ n <;> simp [le,h,Measured.pure,Measured.map,c,v]

theorem prefix_lt (a b : Word) (ab : a ≤ b) (m n : ℕ) (ma : m ≤ a.length) (nb : n ≤ b.length) :
    a.take m < b.take n ↔ m < n ∨ lcp a b < n := by
  induction a generalizing b m n with
  | nil =>
    cases b <;> cases n <;> simp [lcp] at *
  | cons x xs ih =>
    cases b with
    | nil => simp [List.le_nil] at ab
    | cons y ys =>
      cases m with
      | zero => cases n <;> simp
      | succ m =>
        cases n with
        | zero => simp
        | succ n =>
          rw [List.cons_le_cons_iff] at ab
          simp only [List.length_cons,Nat.succ_le_succ_iff] at ma nb
          rcases ab with lt|⟨rfl,h⟩
          · simp [List.cons_lt_cons_iff,lt,lcp,ne_of_lt lt]
          · simp [lcp,ih _ h m n ma nb]; omega

def compareLE (t : Table (min : ℕ → ℕ → ℕ)) (i j m n : ℕ) : Measured Combine Bool :=
  if i < j then le t i j m n
  else if i = j then .pure (decide (m ≤ n))
  else if n < m then .pure false
  else (common t j i).map fun k => decide (m ≤ k)

theorem Adjacent.compare_spec (ok : Adjacent w a) (tab : Represents min t a)
    {i j : ℕ} (ia : i ≤ a.size) (ja : j ≤ a.size) (m n : ℕ)
    (mi : m ≤ (w i).length) (nj : n ≤ (w j).length) :
    ((compareLE t i j m n).value = true ↔ (w i).take m ≤ (w j).take n) ∧
    (compareLE t i j m n).cost = if i < j ∧ n < m ∨ j < i ∧ m ≤ n then 1 else 0 := by
  unfold compareLE
  rcases lt_trichotomy i j with lt|eq|gt
  · obtain ⟨v,c⟩ := ok.le_spec tab lt ja m n mi nj
    rw [ite_eq_left lt,v,c]
    split_ifs <;> simp <;> omega
  · subst j
    have e : (w i).take m ≤ (w i).take n ↔ m ≤ n := by
      have u := prefix_le (w i) (w i) (List.le_refl _) m n mi nj
      have h : ∀ w : Word, lcp w w = w.length := by
        intro x
        induction x with
        | nil => rfl
        | cons _ _ ih => simp [lcp,ih,Nat.add_comm]
      rw [h] at u
      rw [u]; omega
    simp [e,Measured.pure]
  · obtain ⟨v,c⟩ := ok.common_spec tab gt ia
    rw [← List.not_lt,prefix_lt _ _ (ok.sorted _ _ gt.le ia) n m nj mi]
    by_cases h : n<m <;>
      simp [gt,gt.ne',Nat.not_lt_of_ge gt.le,h,Measured.pure,Measured.map,v,c]

end AlgorithmAnalysis.PrefixOrder
