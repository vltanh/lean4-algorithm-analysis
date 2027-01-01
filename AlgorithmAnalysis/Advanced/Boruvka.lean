module
public import AlgorithmAnalysis.Advanced.HeapPaths

/-! Borůvka scan accounting. Each active component chooses a distinct
neighbor (the same neighbor may be chosen by several components). The
round contracts every chosen edge. Only active new components remain.
The bound permits any choice among ties and arbitrary inactive outputs. -/

@[expose] public section
namespace AlgorithmAnalysis.Boruvka
open Finset
variable {V : Type} [DecidableEq V]

structure Round (s t : Finset V) (choose label : V → V) : Prop where
  active : s.Nonempty
  neighbor : ∀ x ∈ s, choose x ∈ s ∧ x ≠ choose x
  joined : ∀ x ∈ s, label (choose x) = label x
  remaining : t ⊆ s.image label

theorem half {s t : Finset V} {choose label : V → V} (h : Round s t choose label) :
    2 * max 1 t.card ≤ s.card := by
  have ne := h.active.image label
  have lower : max 1 t.card ≤ (s.image label).card :=
    max_le (card_pos.mpr ne) (card_le_card h.remaining)
  refine (Nat.mul_le_mul_left _ lower).trans ?_
  rw [mul_comm, show (s.image label).card * 2 = ∑ _x ∈ s.image label, 2 by simp]
  refine le_trans (b := ∑ a ∈ s.image label, (s.filter fun x => label x = a).card) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hy,ne⟩ := h.neighbor x hx
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,choose x,
      mem_filter.mpr ⟨hy,h.joined x hx⟩,ne⟩
  · rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _

/-- One scan of at most m edge entries plus one visit per active component.
The parameters count rounds, edge inspections and component visits. -/
inductive Run (m : ℕ) : Finset V → ℕ → ℕ → ℕ → Prop
  | done : Run m ∅ 0 0 0
  | step {s t choose label r e a j} (first : Round s t choose label)
      (work : j ≤ m) (tail : Run m t r e a) : Run m s (r+1) (e+j) (a+s.card)

theorem cost {m r e a : ℕ} {s : Finset V} (h : Run m s r e a) :
    2^r ≤ max 1 s.card ∧ e ≤ m*r ∧ a ≤ 2*s.card := by
  induction h with
  | done => simp
  | step first work tail ih =>
    have := half first
    rw [pow_succ',Nat.mul_succ]
    omega

theorem scans {m r e a : ℕ} {s : Finset V} (h : Run m s r e a) :
    r ≤ Nat.log 2 s.card ∧ e ≤ m * Nat.log 2 s.card ∧ a ≤ 2*s.card := by
  obtain ⟨p,q,v⟩ := cost h
  have b := Nat.le_log_of_pow_le (by decide : 1 < 2) p
  have w : r ≤ Nat.log 2 s.card := by
    rcases Nat.eq_zero_or_pos s.card with g | g
    · simpa [g] using b
    · rwa [max_eq_right g] at b
  exact ⟨w,q.trans (Nat.mul_le_mul_left _ w),v⟩

def budget (n m : ℕ) := m * Nat.log 2 n + 2*n

theorem total {m r e a : ℕ} {s : Finset V} (h : Run m s r e a) :
    e + a ≤ budget s.card m :=
  Nat.add_le_add (scans h).2.1 (scans h).2.2

end AlgorithmAnalysis.Boruvka
