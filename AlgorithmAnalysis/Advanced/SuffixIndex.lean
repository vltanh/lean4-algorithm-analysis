module
public import AlgorithmAnalysis.Advanced.TreeSpace

/-! Existence and exact linear storage of the compressed suffix trie.
The final symbol occurs nowhere earlier. An edge is represented by a
half-open interval in the one original text. No construction-time bound
is needed or claimed. -/

@[expose] public section
namespace AlgorithmAnalysis.SuffixSpace
open Finset
variable (w : ℕ → ℕ) (n : ℕ)

def Terminated := ∀ i, i+1 < n → w i ≠ w (n-1)

def readEdge (x d : ℕ) (e : ℕ × ℕ) :=
  e.1 ≤ e.2 ∧ e.2 ≤ n ∧ x+d+(e.2-e.1) ≤ n ∧
  ∀ j < e.2-e.1, w (x+d+j) = w (e.1+j)

def walk (x : ℕ) : Tree → ℕ → Prop
  | .leaf i,d => x = i ∧ x+d = n
  | .node _ _ lab children,d => ∃ a, readEdge w n x d (lab a) ∧
      walk x (children a) (d+((lab a).2-(lab a).1))

def radix : Tree → Prop
  | .leaf _ => True
  | .node _ _ lab children =>
    Function.Injective (fun a => w (lab a).1) ∧
    ∀ a, (lab a).1 < (lab a).2 ∧ (lab a).2 ≤ n ∧ radix (children a)

abbrev Frame := (ℕ × ℕ) × Tree
def same (s : Finset ℕ) (d : ℕ) := ∀ x ∈ s, ∀ y ∈ s, w (x+d) = w (y+d)

structure Correct (s : Finset ℕ) (d : ℕ) (z : Frame) : Prop where
  representative : ∃ i ∈ s, z.1.1 = i+d
  nonempty : same w s d → z.1.1 < z.1.2
  endpoint : z.1.2 ≤ n
  valid : radix w n z.2
  count : leaves z.2 = s.card
  spells : ∀ x, (readEdge w n x d z.1 ∧ walk w n x z.2 (d+(z.1.2-z.1.1))) ↔ x ∈ s

theorem separate (endmark : Terminated w n) (x y : ℕ) (hx : x < n)
    (hy : y < n) (ne : x ≠ y) : ∃ j, x+j < n ∧ y+j < n ∧ w (x+j) ≠ w (y+j) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · refine ⟨n-1-y,by omega,by omega,?_⟩
    rw [show y+(n-1-y) = n-1 by omega]
    exact endmark _ (by omega)
  · refine ⟨n-1-x,by omega,by omega,?_⟩
    rw [show x+(n-1-x) = n-1 by omega]
    exact Ne.symm (endmark _ (by omega))

def Common (s : Finset ℕ) (d : ℕ) := ∀ j < d, same w s j

theorem branch (endmark : Terminated w n) (s : Finset ℕ) (large : 1 < s.card)
    (bounded : ∀ i ∈ s, i < n) (d : ℕ) (common : Common w s d) :
    ∃ k, d ≤ k ∧ Common w s k ∧ ¬same w s k ∧ ∀ i ∈ s, i+k < n := by
  classical
  have witness (i) (hi : i ∈ s) : ∃ j, i+j < n ∧ ¬same w s j := by
    obtain ⟨y,hy,e⟩ := exists_mem_ne large i
    obtain ⟨j,a,_,b⟩ := separate w n endmark i y (bounded i hi) (bounded y hy) e.symm
    exact ⟨j,a,fun h => b (h i hi y hy)⟩
  obtain ⟨x,hx,_,_,_⟩ := one_lt_card.mp large
  obtain ⟨j,_,p⟩ := witness x hx
  have ex : ∃ k, ¬same w s k := ⟨j,p⟩
  let k := Nat.find ex
  have neq : ¬same w s k := Nat.find_spec ex
  have pref : Common w s k := fun j h => not_not.mp (Nat.find_min ex h)
  refine ⟨k,le_of_not_gt (fun lt => neq (common _ lt)),pref,neq,?_⟩
  intro i hi
  obtain ⟨z,b,c⟩ := witness i hi
  have : k ≤ z := le_of_not_gt (fun lt => c (pref _ lt))
  omega

theorem create (endmark : Terminated w n) (s : Finset ℕ) (ne : s.Nonempty)
    (bounded : ∀ i ∈ s, i < n) (d : ℕ) (common : Common w s d)
    (room : ∀ i ∈ s, i+d < n) : ∃ z, Correct w n s d z := by
  classical
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    obtain ⟨i,hi⟩ := ne
    by_cases small : s.card ≤ 1
    · have eq := eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun y hy => card_le_one.mp small y hy i hi⟩
      subst s
      have len := room i (by simp)
      refine ⟨((i+d,n),.leaf i),⟨i,by simp,rfl⟩,fun _ => len,le_rfl,trivial,
        by simp [leaves],?_⟩
      intro x
      simp only [walk,mem_singleton]
      constructor
      · exact fun h => h.2.1
      · rintro rfl
        exact ⟨⟨by omega,le_rfl,by omega,fun _ _ => rfl⟩,rfl,by omega⟩
    obtain ⟨k,dk,pref,diff,live⟩ := branch w n endmark s (by omega) bounded d common
    let f := fun x => w (x+k)
    let c := s.image f
    let g := fun b => s.filter fun x => f x = b
    have many : 2 ≤ c.card := by
      by_contra h
      apply diff
      exact fun x hx y hy => card_le_one.mp (show c.card ≤ 1 by omega)
        (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy)
    have smaller (b) : g b ⊂ s := by
      refine ⟨filter_subset _ _,fun bad => diff ?_⟩
      intro x hx y hy
      exact (mem_filter.mp (bad hx)).2.trans (mem_filter.mp (bad hy)).2.symm
    have presents (b : c) : (g b).Nonempty :=
      filter_nonempty_iff.mpr (mem_image.mp b.property)
    have child (b : c) : ∃ z, Correct w n (g b) k z :=
      ih (g b) (smaller _) (presents b)
        (fun x hx => bounded x (mem_filter.mp hx).1) k
        (fun j hj x hx y hy => pref j hj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun x hx => live x (mem_filter.mp hx).1)
    choose z hz using child
    let e := c.equivFin.symm
    let lab := fun a => (z (e a)).1
    let ch := fun a => (z (e a)).2
    have starts (a) : w (lab a).1 = (e a).val := by
      obtain ⟨x,hx,l⟩ := (hz (e a)).representative
      unfold lab
      rw [l]
      exact (mem_filter.mp hx).2
    have sz : ∑ a, leaves (ch a) = s.card := by
      have m : ∑ b ∈ c, (g b).card = s.card := by
        rw [show (∑ b ∈ c, (g b).card) =
          (s.filter (fun x => f x ∈ c)).card from sum_card_fiberwise_eq_card_filter s c f,
          filter_eq_self.mpr (fun x hx => mem_image_of_mem f hx)]
      rw [← m,← sum_coe_sort c]
      exact Fintype.sum_equiv e (fun a => leaves (ch a)) (fun b => (g b.val).card) fun a => (hz (e a)).count
    have bound := live i hi
    refine ⟨((i+d,i+k),.node _ many lab ch),⟨i,hi,rfl⟩,?_,bound.le,?_,sz,?_⟩
    · intro h
      have : d ≠ k := fun eq => diff (eq ▸ h)
      dsimp; omega
    · rw [radix]
      constructor
      · intro a b h
        dsimp only at h
        rw [starts,starts] at h
        exact e.injective (Subtype.ext h)
      · intro a
        refine ⟨(hz (e a)).nonempty ?_,(hz (e a)).endpoint,(hz (e a)).valid⟩
        intro x hx y hy
        exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · intro x
      dsimp only
      rw [show d+(i+k-(i+d))=k by omega,walk]
      constructor
      · rintro ⟨_,a,ha⟩
        exact (mem_filter.mp (((hz (e a)).spells x).mp ha)).1
      · intro hx
        have edge : readEdge w n x d (i+d,i+k) := by
          have := live x hx
          refine ⟨by dsimp; omega,bound.le,by dsimp; omega,?_⟩
          intro j hj
          dsimp at hj ⊢
          rw [add_assoc,add_assoc]
          exact pref _ (by omega) x hx i hi
        let b : c := ⟨f x,mem_image_of_mem f hx⟩
        obtain ⟨a,ea⟩ := e.surjective b
        refine ⟨edge,a,((hz (e a)).spells x).mpr ?_⟩
        rw [ea]
        exact mem_filter.mpr ⟨hx,rfl⟩


/-- The incoming interval on the root frame is allowed to be empty.
All proper child intervals are nonempty, with different first symbols.
A walk verifies both the start address and every character of a suffix. -/
theorem index (endmark : Terminated w n) (positive : 0 < n) :
    ∃ z : Frame, radix w n z.2 ∧ leaves z.2 = n ∧ nodes z.2 ≤ 2*n-1 ∧
      2 * explicitChars n = n * (n+1) ∧
      ∀ x, (readEdge w n x 0 z.1 ∧ walk w n x z.2 (z.1.2-z.1.1)) ↔ x < n := by
  obtain ⟨z,h⟩ := create w n endmark (range n) ⟨0,mem_range.mpr positive⟩
    (fun _ hx => mem_range.mp hx) 0 (by simp [Common]) (fun _ hx => mem_range.mp hx)
  have eq : leaves z.2 = n := by simpa using h.count
  obtain ⟨a,b⟩ := storage n z.2 eq
  exact ⟨z,h.valid,eq,a,b,fun x => by simpa using h.spells x⟩

end AlgorithmAnalysis.SuffixSpace
