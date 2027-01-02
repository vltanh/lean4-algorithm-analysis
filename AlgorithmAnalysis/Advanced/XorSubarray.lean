module
public import AlgorithmAnalysis.Arithmetic.XorTrie
public import AlgorithmAnalysis.Sequences.Prefixes

/-!
# Maximum XOR of a contiguous subarray

Scan from right to left. Before inserting the new suffix XOR, query the
trie of strictly shorter suffixes. Cancelling one of those suffixes leaves
a nonempty interval starting at the current position.
-/

@[expose] public section
namespace AlgorithmAnalysis.XorSubarray
open XorTrie Measured Prefixes
variable {w x : ℕ} {xs : List ℕ}

structure State (w : ℕ) where
  whole : ℕ
  prior : Trie w
  best : ℕ

def scan (w : ℕ) : List ℕ → Measured Branch (State w)
  | [] => (XorTrie.singleton w 0).map fun t => ⟨0,t,0⟩
  | x::xs =>
    (scan w xs).bind fun s =>
    (tick Branch (x ^^^ s.whole)).bind fun new =>
    (query s.prior new).bind fun hit =>
    (insert s.prior new).map fun t => ⟨new,t,max s.best hit⟩

def maximum (w : ℕ) (xs : List ℕ) := (scan w xs).map State.best

theorem maximum_cost (w : ℕ) (xs : List ℕ) :
    (maximum w xs).cost = w + xs.length*(1+2*w) := by
  simp only [maximum, Measured.map]
  induction xs with
  | nil => simp [scan, Measured.map, singleton_cost]
  | cons x xs ih =>
    simp only [scan, Measured.bind, Measured.map, ih, tick_cost, query_cost, insert_cost,
      List.length_cons, Nat.succ_mul]
    omega

theorem whole (x : ℕ) (xs : List ℕ) : bits (x::xs) = x ^^^ bits xs := by
  rw [bits, List.foldl_cons, Nat.zero_xor, fold_xor]

theorem bound (h : ∀ x ∈ xs, x < 2^w) : bits xs < 2^w := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons x xs ih =>
    rw [whole]
    simp only [List.forall_mem_cons] at h
    exact Nat.xor_lt_two_pow h.1 (ih h.2)

theorem cancel (xs : List ℕ) (i : ℕ) :
    bits xs ^^^ bits (xs.drop i) = bits (xs.take i) := by
  have eq := congrArg bits (List.take_append_drop i xs)
  unfold bits at eq
  rw [List.foldl_append, fold_xor] at eq
  exact (congrArg (· ^^^ bits (xs.drop i)) eq.symm).trans (XorWords.reverse _ _)

structure Correct (xs : List ℕ) (s : State w) : Prop where
  all : s.whole = bits xs
  suffixes : ∀ z, Member s.prior z ↔ ∃ i ≤ xs.length, z = bits (xs.drop i)
  attained : ∃ l d, l+d ≤ xs.length ∧ s.best = bits ((xs.drop l).take d)
  bound : ∀ l d, l+d ≤ xs.length → bits ((xs.drop l).take d) ≤ s.best

theorem scan_spec (h : ∀ x ∈ xs, x < 2^w) : Correct xs (scan w xs).value := by
  induction xs with
  | nil =>
    simp only [scan, Measured.map]
    refine ⟨rfl, fun z => ?_, ⟨0,0,by simp,rfl⟩, fun l d _ => ?_⟩
    · simp [singleton_spec (Nat.two_pow_pos w), bits]
    · simp [bits]
  | cons x xs ih =>
    have small := bound h
    have tail := ih (List.forall_mem_cons.mp h).2
    let s := (scan w xs).value
    let best := (query s.prior (bits (x::xs))).value
    have q : Best (Member s.prior) (bits (x::xs)) best := XorTrie.query_spec _ _
    simp only [scan, Measured.bind, Measured.map, tick_value, tail.all, ← whole]
    refine ⟨rfl, fun z => ?_, ?_, fun l d hl => ?_⟩
    · rw [insert_spec _ small, tail.suffixes]
      constructor
      · rintro (e | ⟨i,hi,e⟩)
        · exact ⟨0, Nat.zero_le _, e⟩
        · exact ⟨i+1, Nat.succ_le_succ hi, e⟩
      · rintro ⟨i,hi,e⟩
        cases i with
        | zero => exact Or.inl e
        | succ i => exact Or.inr ⟨i, Nat.le_of_succ_le_succ hi, e⟩
    · change ∃ l d, _ ∧ max s.best best = _
      by_cases le : best ≤ s.best
      · obtain ⟨l,d,hd,eq⟩ := tail.attained
        exact ⟨l+1,d,by simp; omega, (Nat.max_eq_left le).trans eq⟩
      · obtain ⟨z,hz,eq⟩ := q.witness
        obtain ⟨i,hi,rfl⟩ := (tail.suffixes z).mp hz
        exact ⟨0,i+1,by simp [hi], (Nat.max_eq_right (by omega)).trans
          (eq.trans (cancel (x::xs) (i+1)))⟩
    · rw [List.length_cons] at hl
      cases l with
      | succ l => exact Nat.le_trans (tail.bound l d (by omega)) (Nat.le_max_left _ _)
      | zero =>
        cases d with
        | zero => exact Nat.zero_le _
        | succ d =>
          have mem := (tail.suffixes _).mpr ⟨d,by omega,rfl⟩
          exact Nat.le_trans ((cancel (x::xs) (d+1)).symm.le.trans (q.bound _ mem))
            (Nat.le_max_right _ _)

/-- On a nonempty input the maximum is attained by a nonempty interval. -/
theorem maximum_spec (h : ∀ x ∈ xs, x < 2^w) (ne : xs ≠ []) :
    let z := (maximum w xs).value
    (∃ l d, 0 < d ∧ l+d ≤ xs.length ∧ z = bits ((xs.drop l).take d)) ∧
    ∀ l d, l+d ≤ xs.length → bits ((xs.drop l).take d) ≤ z := by
  have ok := scan_spec h
  refine ⟨?_, ok.bound⟩
  obtain ⟨l,d,hd,eq⟩ := ok.attained
  cases d with
  | succ d => exact ⟨l,d+1,Nat.succ_pos _,hd,eq⟩
  | zero =>
    have len := List.length_pos_of_ne_nil ne
    refine ⟨0,1,Nat.zero_lt_one,len, ?_⟩
    have low := ok.bound 0 1 len
    have e : (scan w xs).value.best = 0 := by simpa [bits] using eq
    exact Nat.le_antisymm (e.trans_le (Nat.zero_le _)) low

end AlgorithmAnalysis.XorSubarray
