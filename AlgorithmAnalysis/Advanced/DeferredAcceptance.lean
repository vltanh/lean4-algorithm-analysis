module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

/-! Sequential proposer-side deferred acceptance. The state is the
proposal history. Each recipient retains the best offer seen so far.
Larger preference scores are better. -/

@[expose] public section
namespace AlgorithmAnalysis.Deferred
open Finset
variable {n : ℕ}
abbrev Side (n : ℕ) := Fin n
abbrev Scores (n : ℕ) := Fin n → Fin n → ℕ
abbrev History (n : ℕ) := Finset (Fin n × Fin n)
variable (p q : Scores n)

def holds (s : History n) (i j : Fin n) :=
  (i,j) ∈ s ∧ ∀ k, (k,j) ∈ s → q j k ≤ q j i

def free (s : History n) (i : Fin n) := ∀ j, ¬ holds q s i j

inductive Run : History n → Prop
  | empty : Run ∅
  | offer {s i j} (prev : Run s) (single : free q s i) (fresh : (i,j) ∉ s)
      (best : ∀ k, (i,k) ∉ s → p i k ≤ p i j) : Run (insert (i,j) s)

variable {p q} {s : History n}

theorem invariant (h : Run p q s) :
    (∀ i j k, holds q s i j → holds q s i k → j = k) ∧
    (∀ i j, (i,j) ∈ s → ∀ k, (i,k) ∉ s → p i k ≤ p i j) := by
  induction h with
  | empty => simp [holds]
  | @offer s i j _ single fresh best ih =>
    have old (a b) (r : holds q (insert (i,j) s) a b) :
        (a = i ∧ b = j) ∨ holds q s a b := by
      rcases mem_insert.mp r.1 with e|e
      · exact Or.inl (Prod.mk.inj e)
      · exact Or.inr ⟨e,fun k hk => r.2 _ (mem_insert_of_mem hk)⟩
    constructor
    · intro a b c x y
      rcases old a b x with ⟨rfl,rfl⟩|u <;> rcases old a c y with ⟨e,f⟩|v
      · exact f.symm
      · exact False.elim (single _ v)
      · subst a; exact False.elim (single _ u)
      · exact ih.1 _ _ _ u v
    · intro a b e c unseen
      have z : (a,c) ∉ s := fun g => unseen (mem_insert_of_mem g)
      rcases mem_insert.mp e with eq|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact best c z
      · exact ih.2 _ _ h _ z

theorem winner (q : Scores n) (j : Fin n) (seen : ∃ i, (i,j) ∈ s) :
    ∃ i, holds q s i j := by
  obtain ⟨i,h⟩ := seen
  obtain ⟨k,hk,b⟩ := exists_max_image (univ.filter fun a => (a,j) ∈ s) (q j)
    ⟨i,by simp [h]⟩
  exact ⟨k,(mem_filter.mp hk).2,fun a ha => b a (by simp [ha])⟩

theorem missing (h : Run p q s) (i : Fin n) (single : free q s i) :
    ∃ j, ∀ k, (k,j) ∉ s := by
  by_contra none
  have seen (j : Fin n) : ∃ k, (k,j) ∈ s := by
    by_contra no
    exact none ⟨j,fun k e => no ⟨k,e⟩⟩
  choose f hf using fun j => winner q j (seen j)
  have inj : Function.Injective f := by
    intro j k e
    exact (invariant h).1 _ _ _ (hf j) (e.symm ▸ hf k)
  obtain ⟨j,e⟩ := Finite.surjective_of_injective inj i
  exact single j (e ▸ hf j)

theorem before_last (h : Run p q s) (i : Fin n) (single : free q s i) :
    s.card ≤ n*(n-1) := by
  obtain ⟨j,miss⟩ := missing h i single
  have sub : s ⊆ univ ×ˢ (univ.erase j) := by
    rintro ⟨a,b⟩ ht
    have ne : b ≠ j := by rintro rfl; exact miss a ht
    simp [ne]
  simpa [card_product,card_erase_of_mem] using card_le_card sub

theorem proposals (h : Run p q s) : s.card ≤ n*n-n+1 := by
  cases h with
  | empty => simp
  | offer prev single fresh _ =>
    rw [card_insert_of_notMem fresh]
    simpa [Nat.mul_sub] using Nat.succ_le_succ (before_last prev _ single)

/-- An assignment maps proposers bijectively to recipients and admits
no pair that strictly prefer each other to their assigned partners. -/
def Stable (p q : Scores n) (f : Fin n → Fin n) :=
  Function.Bijective f ∧ ∀ i k, p i (f i) < p i (f k) → q (f k) i ≤ q (f k) k

theorem finish (h : Run p q s) (strict : ∀ j, Function.Injective (q j))
    (done : ∀ i, ¬ free q s i) :
    ∃ f, Stable p q f ∧ ∀ i, holds q s i (f i) := by
  have assigned (i) : ∃ j, holds q s i j := by
    by_contra no
    exact done i (fun j hj => no ⟨j,hj⟩)
  choose f hf using assigned
  have inj : Function.Injective f := by
    intro i k e
    have a := hf i
    rw [e] at a
    exact strict _ (le_antisymm ((hf k).2 i a.1) (a.2 k (hf k).1))
  refine ⟨f,⟨⟨inj,Finite.surjective_of_injective inj⟩,?_⟩,hf⟩
  intro i k better
  apply (hf k).2
  by_contra missing
  exact (not_le.mpr better) ((invariant h).2 _ _ (hf i).1 _ missing)

theorem terminate {s : History n} (h : Run p q s) (strict : ∀ j, Function.Injective (q j)) :
    ∃ t : History n, s ⊆ t ∧ Run p q t ∧ t.card ≤ n*n-n+1 ∧
      ∃ f, Stable p q f ∧ ∀ i, holds q t i (f i) := by
  by_cases a : ∃ i, free q s i
  · obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := missing h i hi
    obtain ⟨k,hk,b⟩ := exists_max_image (univ.filter fun k => (i,k) ∉ s) (p i)
      ⟨j,by simp [hj]⟩
    have fresh := (mem_filter.mp hk).2
    have next := Run.offer h hi fresh (fun l hl => b l (by simp [hl]))
    obtain ⟨t,sub,q',cap,w⟩ := terminate next strict
    exact ⟨t,(subset_insert _ _).trans sub,q',cap,w⟩
  · exact ⟨s,fun _ e => e,h,proposals h,finish h strict (fun i f => a ⟨i,f⟩)⟩
termination_by n*n-n+1-s.card
decreasing_by
  have b := proposals next
  rw [card_insert_of_notMem fresh] at b ⊢
  omega


/-- A stable recipient never receives an offer that it strictly prefers
to its partner in that stable assignment. -/
theorem no_rejection (h : Run p q s) (strict : ∀ i, Function.Injective (p i))
    (f : Fin n → Fin n) (stable : Stable p q f) :
    ∀ i k, (k,f i) ∈ s → q (f i) k ≤ q (f i) i := by
  induction h with
  | empty => simp
  | @offer s a b _ single _ best ih =>
    intro i k e
    rcases mem_insert.mp e with eq|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      by_cases h : f k = f i
      · exact le_of_eq (congrArg _ (stable.1.1 h))
      have unseen : (k,f k) ∉ s := fun g => single (f k) ⟨g,ih k⟩
      exact stable.2 k i (lt_of_le_of_ne (best _ unseen) (fun z => h (strict k z)))
    · exact ih _ _ old

theorem proposer_optimal (h : Run p q s) (strict : ∀ i, Function.Injective (p i))
    (f g : Fin n → Fin n)
    (held : ∀ i, holds q s i (f i)) (stable : Stable p q g) (i : Fin n) :
    p i (g i) ≤ p i (f i) := by
  by_cases seen : (i,g i) ∈ s
  · have b : holds q s i (g i) := ⟨seen,no_rejection h strict g stable i⟩
    rw [(invariant h).1 _ _ _ b (held i)]
  · exact (invariant h).2 i _ (held i).1 (g i) seen

end AlgorithmAnalysis.Deferred
