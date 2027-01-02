module
public import AlgorithmAnalysis.DataStructures.Reroot

/-! Half-open preorder intervals for the nonroot vertices. The distinguished
root occupies the whole sequence of descendants. -/
@[expose] public section
namespace AlgorithmAnalysis.Reroot
open Forest Measured

/-- A path and its absolute entry and exit times, given the forest offset. -/
inductive Stamp : Forest → ℤ → Path → ℤ → ℤ → Prop
  | here {l r i} : Stamp (cons l r) i [false] i (i+1+n l)
  | child {l r i p a b} : Stamp l (i+1) p a b → Stamp (cons l r) i (false::p) a b
  | next {l r i p a b} : Stamp r (i+1+n l) p a b → Stamp (cons l r) i (true::p) a b

theorem Stamp.bounds {t i p a b} (u : Stamp t i p a b) : i ≤ a ∧ a < b ∧ b ≤ i+n t := by
  have nn : ∀ s, 0 ≤ n s := fun s => Int.natCast_nonneg _
  induction u with
  | @here l r i => rw [n_cons]; have := nn l; have := nn r; omega
  | @child l r i p a b _ ih => rw [n_cons]; have := nn r; omega
  | @next l r i p a b _ ih => rw [n_cons]; have := nn l; omega

theorem Stamp.nonempty {t i p a b} (u : Stamp t i p a b) : p ≠ [] := by cases u <;> simp

theorem Stamp.subtree {t i p a b} (u : Stamp t i p a b) {q x y} (v : Stamp t i q x y) :
    p <+: q ↔ a ≤ x ∧ x < b := by
  induction u generalizing q x y with
  | @here l r i =>
    cases v with
    | here => have : 0 ≤ n l := Int.natCast_nonneg _; simp; omega
    | child w => have := w.bounds; simp; omega
    | next w => have := w.bounds; simp; omega
  | child u ih =>
    cases v with
    | here => have := u.bounds; simp [u.nonempty]; omega
    | child w => simpa using ih w
    | next w => have := u.bounds; have := w.bounds; simp; omega
  | @next l r i p a b u ih =>
    cases v with
    | here =>
      have := u.bounds
      have : 0 ≤ n l := Int.natCast_nonneg _
      simp; omega
    | child w => have := u.bounds; have := w.bounds; simp; omega
    | next w => simpa using ih w

def emitIntervals : Cache → ℤ → List (ℤ × ℤ) → Measured Visit (List (ℤ × ℤ))
  | .nil,_,out => .pure out
  | .cons k l r,i,out => (emitIntervals r (i+k) out).bind fun tail =>
    (emitIntervals l (i+1) tail).bind fun inner => tick Visit ((i,i+k)::inner)

theorem interval_spec (t : Forest) (i : ℤ) (out : List (ℤ × ℤ)) :
    let z := emitIntervals (cache t) i out
    z.cost = size t ∧ z.value.length = size t + out.length ∧
      ∀ a b, (a,b) ∈ z.value ↔ (∃ p, Stamp t i p a b) ∨ (a,b) ∈ out := by
  induction t generalizing i out with
  | nil =>
    refine ⟨rfl,(Nat.zero_add _).symm,fun a b => ⟨Or.inr,?_⟩⟩
    rintro (⟨_,h⟩|h)
    · cases h
    · exact h
  | cons l r hl hr =>
    obtain ⟨cr,nr,mr⟩ := hr (i+1+n l) out
    obtain ⟨cl,nl,ml⟩ := hl (i+1) (emitIntervals (cache r) (i+1+n l) out).value
    simp only [cache,emitIntervals,Measured.bind,tick,← add_assoc i (1:ℤ),cl,cr,
      size,List.length_cons,nl,nr,List.mem_cons,ml,mr,Prod.mk.injEq]
    refine ⟨by omega,by omega,fun a b => ?_⟩
    constructor
    · rintro (⟨rfl,rfl⟩|⟨p,u⟩|⟨p,v⟩|w)
      · exact .inl ⟨_,.here⟩
      · exact .inl ⟨_,.child u⟩
      · exact .inl ⟨_,.next v⟩
      · exact .inr w
    · rintro (⟨p,h⟩|w)
      · cases h with
        | here => exact .inl ⟨rfl,rfl⟩
        | child u => exact .inr (.inl ⟨_,u⟩)
        | next u => exact .inr (.inr (.inl ⟨_,u⟩))
      · exact .inr (.inr (.inr w))

def intervals (t : Forest) := (down t).bind fun z => emitIntervals z.2.2 0 []

theorem intervals_spec (t : Forest) :
    let z := intervals t
    z.cost = 2*size t ∧ z.value.length = size t ∧
      ∀ a b, (a,b) ∈ z.value ↔ ∃ p, Stamp t 0 p a b := by
  obtain ⟨c,s,m⟩ := interval_spec t 0 []
  simp [intervals,down_spec,Measured.bind,c,s,m,Nat.two_mul]

end AlgorithmAnalysis.Reroot
