module
public import AlgorithmAnalysis.Profile.Prices.Rigidity

/-!
# Priority order forced by the minimum span

An optimal price exposing every rank reads the coordinates as digits.
The most significant axis is the exposed unit. Removing it yields the
same problem on the remaining box.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Saturated
open Finset Box
variable {I : Type} [Fintype I] [DecidableEq I] {b w : I → ℕ} {i : I}

omit [DecidableEq I] in
theorem linear_dr (w : I → ℕ) : Diminishing (price w) := by
  intro x y _ z
  simp only [price,Pi.add_apply,Nat.mul_add,sum_add_distrib]
  omega

private theorem split (w x : I → ℕ) (i : I) :
    price w x = price w (zeroAt x i) + w i * x i := by
  simpa using price_at w x i (w i)

omit [Fintype I] in
private theorem zero_le (x : I → ℕ) (i : I) : zeroAt x i ≤ x := by
  intro j
  by_cases h : j = i <;> simp [zeroAt,h]

private theorem first (sat : Saturated b (price w)) (nz : 0 < total b) :
    ∃ i, 0 < b i ∧ price w (zeroAt b i) < w i := by
  have low : (0 : I → ℕ) ≤ b := fun _ => Nat.zero_le _
  have e : Exposes (box b) (price w) 0 := fun _ _ _ _ => Nat.zero_le _
  obtain ⟨i,tb,ex⟩ := sat.step low e (by simpa [total] using nz)
  have val : price w (0 + Pi.single i 1) = w i := by rw [price_single]; simp [price]
  refine ⟨i,show 1 ≤ b i from by simpa using tb i,lt_of_not_ge fun ge => ?_⟩
  have bad := ex _ (mem_box.mpr (zero_le b i)) (val.le.trans ge) i
  simp [zeroAt] at bad

omit [Fintype I] in
/-- Restoring the leading digit in a point of the smaller box. -/
private theorem restore_le {x : I → ℕ} (h : x ≤ zeroAt b i) :
    Function.update x i (b i) ≤ b ∧ zeroAt (Function.update x i (b i)) i = x := by
  refine ⟨update_le_iff.mpr ⟨le_rfl,fun j ne => by simpa [zeroAt,ne] using h j⟩,?_⟩
  ext j
  by_cases e : j = i
  · subst j
    have xi : x i = 0 := by simpa [zeroAt] using h i
    simp [zeroAt,xi]
  simp [zeroAt,e]

private theorem drop (sat : Saturated b (price w)) (big : price w (zeroAt b i) < w i) :
    Saturated (zeroAt b i) (price w) := by
  intro r hr
  obtain ⟨t,tb,rt,ex⟩ := sat (r+b i) ((Nat.add_le_add_right hr _).trans_eq (total_zeroAt b i))
  have fit := zeroAt_mono i tb
  have done : t i = b i := by
    refine le_antisymm (tb _) (le_of_not_gt fun lt => ?_)
    let x := Function.update (0 : I → ℕ) i (b i)
    have ok : (0 : I → ℕ) ≤ zeroAt b i := fun _ => Nat.zero_le _
    obtain ⟨xb,zero⟩ := restore_le ok
    have val : price w t ≤ price w x := by
      rw [split w t i, split w x i, show zeroAt x i = 0 from zero]
      have gap := Nat.mul_le_mul_left (w i) (show t i + 1 ≤ b i from lt)
      have part := (price_mono w fit).trans_lt big
      rw [Nat.mul_succ] at gap
      have xi : x i = b i := Function.update_self _ _ _
      rw [xi]
      omega
    have small : zeroAt t i ≤ 0 := zero ▸ zeroAt_mono i (ex _ (mem_box.mpr xb) val)
    have a := total_mono small
    have q : total (0 : I → ℕ) = 0 := by simp [total]
    have z := total_zeroAt t i
    omega
  refine ⟨_,fit,by have := total_zeroAt t i; omega,?_⟩
  intro y hy le
  obtain ⟨yb,zero⟩ := restore_le (mem_box.mp hy)
  have test : price w t ≤ price w (Function.update y i (b i)) := by
    rw [split w t i,split w (Function.update y i (b i)) i, done,zero,Function.update_self]
    exact Nat.add_le_add_right le _
  exact (zeroAt_mono i (ex _ (mem_box.mpr yb) test)).trans_eq zero

private theorem restrict (sat : Saturated b (price w)) (h : price w b + 1 = ∏ j, (b j + 1)) :
    ∃ axes, axes.Nodup ∧ (∀ j, j ∈ axes ↔ 0 < b j) ∧
      ∀ x ≤ b, price w x = price (positional b axes) x := by
  suffices ∀ n, total b ≤ n → ∃ axes, axes.Nodup ∧ (∀ j, j ∈ axes ↔ 0 < b j) ∧
      ∀ x ≤ b, price w x = price (positional b axes) x from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    intro cap
    by_cases nz : 0 < total b
    case neg =>
      have bot : (0 : I → ℕ) = b :=
        eq_of_total_eq (fun _ => Nat.zero_le _) (by rw [Nat.eq_zero_of_not_pos nz]; simp [total])
      subst b
      refine ⟨[],.nil,by simp,?_⟩
      intro x xb
      rw [le_antisymm xb (fun _ => Nat.zero_le _)]
      simp [price]
    obtain ⟨i,hi,big⟩ := sat.first nz
    let c := zeroAt b i
    have smaller : total c < n := by
      have eq : total c + b i = total b := total_zeroAt b i
      omega
    have sub : Saturated c (price w) := sat.drop big
    have v : (∏ j, (c j + 1)) ≤ price w c + 1 := by
      simpa [price] using sub.lower (linear_dr w)
    have small : (∏ j, (c j + 1)) ≤ w i := v.trans big
    have shares := Nat.mul_le_mul_right (b i) small
    have order : price w c < w i := big
    have sum : price w c + w i * b i + 1 =
        (∏ j, (c j + 1)) * b i + (∏ j, (c j + 1)) := by
      rw [← Nat.mul_succ]
      exact (congrArg (· + 1) (split w b i).symm).trans (h.trans (volume b i).symm)
    have eq : price w c + 1 = ∏ j, (c j + 1) := by omega
    have head : w i = price w c + 1 := by
      have a : w i * b i = (price w c + 1) * b i := by rw [eq]; omega
      exact Nat.eq_of_mul_eq_mul_right hi a
    obtain ⟨axes,distinct,mem,act⟩ := ih _ smaller sub eq le_rfl
    refine ⟨i :: axes, List.nodup_cons.mpr ⟨?_,distinct⟩,?_,?_⟩
    · simp [mem,c,zeroAt]
    · intro j
      by_cases ne : j = i
      · subst j; simp [hi]
      simp [ne,mem,c,zeroAt]
    · intro x xb
      rw [split w x i,head,act _ (zeroAt_mono i xb),act _ le_rfl,positional,price_at]

variable {f : (I → ℕ) → ℕ}

/-- The minimizing prices are the mixed-radix readings of the active coordinates. -/
theorem optimal (sat : Saturated b f) (d : Diminishing f) :
    f 0 + (∏ i, (b i + 1)) = f b + 1 ↔
      ∃ axes, axes.Nodup ∧ (∀ j, j ∈ axes ↔ 0 < b j) ∧
        ∀ x ≤ b, f x = f 0 + price (positional b axes) x := by
  constructor
  · intro h
    obtain ⟨w,aff⟩ := sat.affine d h
    have sw : Saturated b (price w) := by
      intro r hr
      obtain ⟨x,xb,rx,e⟩ := sat r hr
      refine ⟨x,xb,rx,?_⟩
      intro y hy le
      apply e y hy
      rw [aff x xb,aff y (mem_box.mp hy)]
      exact Nat.add_le_add_left le _
    have eq : price w b + 1 = ∏ j, (b j + 1) := by rw [aff b le_rfl] at h; omega
    obtain ⟨axes,no,mem,ok⟩ := sw.restrict eq
    exact ⟨axes,no,mem,fun x hx => (aff _ hx).trans (congrArg (f 0 + ·) (ok x hx))⟩
  · rintro ⟨axes,_,mem,ok⟩
    have cover (j) (ne : b j ≠ 0) := (mem j).mpr (Nat.pos_of_ne_zero ne)
    have eq := (positional_spec _ cover).2
    rw [ok b le_rfl, ← eq, Nat.add_assoc]

end AlgorithmAnalysis.Profile.Saturated
