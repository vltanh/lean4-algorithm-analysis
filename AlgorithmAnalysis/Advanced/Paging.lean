module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

/-! LRU against any demand-paging schedule, including an offline
clairvoyant optimum. A timestamp of zero means never requested.
The shared prefix tracks the most recent pages still held by the
comparator. A comparator hit extends that prefix. -/

@[expose] public section
namespace AlgorithmAnalysis.Paging
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def newer (r : V → ℕ) (x : V) := univ.filter fun y => r x < r y
def cache (k : ℕ) (r : V → ℕ) :=
  univ.filter fun x => 0 < r x ∧ (newer r x).card < k

def touch (t : ℕ) (r : V → ℕ) (x y : V) := if y = x then t+1 else r y

def faults (k : ℕ) : ℕ → (V → ℕ) → List V → ℕ
  | _, _, [] => 0
  | t, r, x::xs => (if x ∈ cache k r then 0 else 1) + faults k (t+1) (touch t r x) xs

def Clock (t : ℕ) (r : V → ℕ) :=
  (∀ x, r x ≤ t) ∧ ∀ x y, 0 < r x → r x = r y → x = y

omit [Fintype V] in
theorem tick {t : ℕ} {r : V → ℕ} (h : Clock t r) (x : V) :
    Clock (t+1) (touch t r x) := by
  rcases h with ⟨ht,inj⟩
  constructor
  · intro y
    have := ht y
    unfold touch; split <;> omega
  · intro i j pos eq
    have := ht i
    have := ht j
    unfold touch at *
    split at eq <;> split at eq <;> grind

theorem capacity {t : ℕ} {r : V → ℕ} (h : Clock t r) (k : ℕ) :
    (cache k r).card ≤ k := by
  rcases (cache k r).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨x,hx,q⟩ := exists_min_image _ r ne
  obtain ⟨pos,lt⟩ := (mem_filter.mp hx).2
  have sub : (cache k r).erase x ⊆ newer r x := by
    intro y hy
    obtain ⟨n,m⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (q y m)
      (fun eq => n (h.2 x y pos eq).symm)⟩
  have := card_le_card sub
  have := card_erase_add_one hx
  omega

def Prefix (r : V → ℕ) (p : Finset V) :=
  ∀ x ∈ p, 0 < r x ∧ ∀ y, y ∉ p → r y < r x

theorem resident {r : V → ℕ} {p : Finset V} {k : ℕ} (h : Prefix r p)
    (cap : p.card ≤ k) : p ⊆ cache k r := by
  intro x hx
  have sub : newer r x ⊆ p.erase x := by
    intro y hy
    have g := (mem_filter.mp hy).2
    exact mem_erase.mpr ⟨by intro e; subst y; omega,
      by by_contra e; have := (h x hx).2 y e; omega⟩
  have := card_le_card sub
  have := card_erase_add_one hx
  exact mem_filter.mpr ⟨mem_univ _,(h x hx).1,by omega⟩

omit [Fintype V] in
theorem extend {r : V → ℕ} {p : Finset V} {t : ℕ} (hr : Clock t r)
    (hp : Prefix r p) (x : V) : Prefix (touch t r x) (insert x p) := by
  intro i hi
  rw [mem_insert] at hi
  constructor
  · unfold touch; split <;> grind [Prefix]
  · intro y hy
    simp only [mem_insert,not_or] at hy
    have := hr.1 y
    simp only [touch,hy.1,ite_false]
    split <;> grind [Prefix]

/-- A hit leaves the reference cache unchanged. On a fault the
reference may retain any subset and must load the requested page. -/
inductive Schedule (k : ℕ) : Finset V → List V → ℕ → Prop
  | stop {b} : Schedule k b [] 0
  | hit {b x xs m} (held : x ∈ b) (tail : Schedule k b xs m) : Schedule k b (x::xs) m
  | miss {b b' x xs m} (absent : x ∉ b) (loaded : x ∈ b') (keep : b' ⊆ insert x b)
      (cap : b'.card ≤ k) (tail : Schedule k b' xs m) : Schedule k b (x::xs) (m+1)

theorem compare {k t m : ℕ} {r : V → ℕ} {p b : Finset V} {xs : List V}
    (other : Schedule k b xs m) (hr : Clock t r) (hp : Prefix r p)
    (shared : p ⊆ b) (cap : b.card ≤ k) :
    faults k t r xs + p.card ≤ k*m + b.card := by
  induction other generalizing t r p with
  | stop => simpa [faults] using card_le_card shared
  | @hit b x xs m held tail ih =>
    have sub : insert x p ⊆ b := insert_subset held shared
    have a := ih (tick hr x) (extend hr hp x) sub cap
    rw [faults]
    by_cases h : x ∈ p
    · have e := resident hp ((card_le_card shared).trans cap) h
      rw [insert_eq_of_mem h] at a
      simp [e,a]
    · rw [card_insert_of_notMem h] at a
      split <;> omega
  | @miss b b' x xs m absent loaded keep small tail ih =>
    have ep : Prefix r ∅ := by simp [Prefix]
    have a := ih (tick hr x) (extend hr ep x) (insert_subset loaded (empty_subset _)) small
    have := card_le_card shared
    simp at a
    rw [faults,Nat.mul_succ]
    split <;> omega

theorem competitive {k m : ℕ} {xs : List V} (other : Schedule k ∅ xs m) :
    faults k 0 (fun _ => 0) xs ≤ k*m := by
  simpa using compare (p := ∅) (t := 0) (r := fun _ => 0) other
    (by simp [Clock]) (by simp [Prefix]) (by simp) (by simp)

end AlgorithmAnalysis.Paging
