module
public import Mathlib.Data.Finset.Card

/-! A deterministic one-tape transition reads and writes the current cell.
The head may stay put. Count distinct visited indices including the start. -/

@[expose] public section
namespace AlgorithmAnalysis.Tape

inductive Dir | left | right | stay
def delta : Dir → ℤ | .left => -1 | .right => 1 | .stay => 0
def moves : Dir → ℕ | .stay => 0 | _ => 1

structure Config (Q Γ : Type) where
  state : Q
  head : ℤ
  tape : ℤ → Γ

structure Trace (Q Γ : Type) where
  now : Config Q Γ
  seen : Finset ℤ
  cost : ℕ

variable {Q Γ : Type} (δ : Q → Γ → Q × Γ × Dir)

def step (x : Config Q Γ) (out : Q × Γ × Dir) : Config Q Γ :=
  ⟨out.1,x.head + delta out.2.2,Function.update x.tape x.head out.2.1⟩

def run (x : Config Q Γ) : ℕ → Trace Q Γ
  | 0 => ⟨x,{x.head},0⟩
  | n+1 =>
    let r := run x n
    let o := δ r.now.state (r.now.tape r.now.head)
    let y := step r.now o
    ⟨y,insert y.head r.seen,r.cost + moves o.2.2⟩

theorem budget (x : Config Q Γ) (t : ℕ) :
    let r := run δ x t
    r.now.head ∈ r.seen ∧ r.seen.card ≤ r.cost+1 ∧ r.cost ≤ t ∧
      ∀ i ∉ r.seen, r.now.tape i = x.tape i := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    let r := run δ x t
    obtain ⟨a,b,c,f⟩ := ih
    rw [run]
    dsimp only
    generalize δ _ _ = o
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · have h := Finset.card_insert_le (step r.now o).head r.seen
      change (insert (step r.now o).head r.seen).card ≤ r.cost + moves o.2.2 + 1
      change r.seen.card ≤ r.cost+1 at b
      cases e : o.2.2 with
      | stay =>
        have he : (step r.now o).head = r.now.head := by simp [step,e,delta]
        rw [he,Finset.insert_eq_of_mem a]
        exact b
      | left => simp only [moves]; omega
      | right => simp only [moves]; omega
    · cases o.2.2 <;> simp [moves] <;> omega
    · intro i hi
      have hm : i ∉ r.seen := fun h => hi (Finset.mem_insert_of_mem h)
      have ne : i ≠ r.now.head := fun e => hm (e.symm ▸ a)
      exact (Function.update_of_ne ne _ _).trans (f i hm)

theorem tight (x : Config Q Γ) (t : ℕ) :
    let r := run (fun q a => (q,a,Dir.right)) x t
    r.now.head = x.head + (t : ℤ) ∧ r.seen.card = t+1 ∧
    ∀ i ∈ r.seen, i ≤ r.now.head := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    obtain ⟨h,b,p⟩ := ih
    rw [run]
    simp only [step,delta,h,Int.natCast_succ,Finset.mem_insert]
    rw [Finset.card_insert_of_notMem, b]
    · refine ⟨by omega,rfl,?_⟩
      rintro i (rfl | hi)
      · omega
      · have := p i hi; omega
    · intro hi; have := p _ hi; omega

end AlgorithmAnalysis.Tape
