module
public import Mathlib.Tactic.FinCases

/-! The three-peg puzzle. A position lists one peg per disk, largest first.
The ordering on a peg is forced by the sizes. -/

@[expose] public section
namespace AlgorithmAnalysis.Hanoi
abbrev Peg := Fin 3

def spare (a b : Peg) : Peg :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem other : ∀ a b : Peg, a ≠ b → spare a b ≠ a ∧ spare a b ≠ b := by decide
theorem symmetric : ∀ a b, spare a b = spare b a := by decide

/-- Moving a disk between a and b requires every smaller disk to be
on the remaining peg. Larger disks can stay anywhere. -/
inductive Moves : List Peg → List Peg → ℕ → Prop
  | stay (x) : Moves x x 0
  | top (a b : Peg) (n : ℕ) (h : a ≠ b) :
    Moves (a :: List.replicate n (spare a b)) (b :: List.replicate n (spare a b)) 1
  | under {x y n} (a : Peg) (p : Moves x y n) : Moves (a::x) (a::y) n
  | join {x y z m n} (p : Moves x y m) (q : Moves y z n) : Moves x z (m+n)

def potential (t : Peg) : List Peg → ℕ
  | [] => 0
  | a :: xs =>
    if a = t then potential t xs else 2^xs.length + potential (spare a t) xs

theorem stack (a t : Peg) (n : ℕ) :
    potential t (List.replicate n a) + 1 = if a = t then 1 else 2^n := by
  induction n generalizing t with
  | zero => simp [potential]
  | succ n ih =>
    rw [List.replicate_succ, potential, List.length_replicate]
    split
    · subst a
      simpa using ih t
    · rename_i h
      have ha := (other a t h).1.symm
      rw [Nat.add_assoc, ih, ite_eq_right ha, Nat.pow_succ]
      omega

theorem progress {x y : List Peg} {m : ℕ} (p : Moves x y m) (t : Peg) :
    x.length = y.length ∧ potential t x ≤ potential t y + m := by
  induction p generalizing t with
  | stay => simp
  | top a b n h =>
    have s := stack (spare a b) t n
    have l := stack (spare a b) (spare a t) n
    have r := stack (spare a b) (spare b t) n
    simp only [List.length_cons, List.length_replicate, potential]
    by_cases e : a = t
    · subst t
      simp [h.symm, (other a b h).1, symmetric b a] at *
      omega
    by_cases f : b = t
    · subst t
      simp [h, (other a b h).2] at *
      omega
    have ht : spare a b = t := by
      have unique : ∀ a b c : Peg, a ≠ b → a ≠ c → b ≠ c → spare a b = c := by decide
      exact unique a b t h e f
    rw [ite_eq_right e, ite_eq_right f]
    rw [ht, ite_eq_right (other a t e).2.symm] at l
    rw [ht, ite_eq_right (other b t f).2.symm] at r
    rw [ht]
    refine ⟨trivial, ?_⟩
    omega
  | under a p ih =>
    simp only [List.length_cons, potential]
    split
    · have := ih t
      omega
    · have := ih (spare a t)
      rw [this.1]
      omega
  | join p q ih jh =>
    have := ih t
    have := jh t
    omega

theorem transfer (n : ℕ) (a b : Peg) (h : a ≠ b) :
    Moves (List.replicate n a) (List.replicate n b) (2^n-1) := by
  induction n generalizing a b with
  | zero => exact .stay []
  | succ n ih =>
    obtain ⟨ha,hb⟩ := other a b h
    have eq : 2^(n+1)-1 = (2^n-1) + 1 + (2^n-1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos n
      omega
    rw [eq, List.replicate_succ, List.replicate_succ]
    exact .join (.join (.under a (ih _ _ ha.symm)) (.top a b n h)) (.under b (ih _ _ hb))

theorem optimal (n : ℕ) (a b : Peg) (h : a ≠ b) (m : ℕ)
    (p : Moves (List.replicate n a) (List.replicate n b) m) : 2^n-1 ≤ m := by
  have l := stack a b n
  have r := stack b b n
  simp [h] at l r
  have := (progress p b).2
  omega

end AlgorithmAnalysis.Hanoi
