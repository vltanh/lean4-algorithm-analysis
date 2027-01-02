module
public import AlgorithmAnalysis.DataStructures.SegmentTree

/-! One descent for the longest prefix on which a monotone test still fails. -/
@[expose] public section
namespace AlgorithmAnalysis.SegmentTree
open Tree
variable {α : Type} [Monoid α]
inductive Test | probe

/-- Return the first crossing index, with the number of leaves as sentinel. -/
def seek (P : α → Bool) : ℕ → Tree α → α → Measured Test ℕ
  | 0, t, a => ⟨if P (a * read t) then 0 else 1,1⟩
  | _+1, leaf x, a => ⟨if P (a*x) then 0 else 1,1⟩
  | h+1, branch l _ r, a =>
    let b := a * read l
    let z := if P b then seek P h l a else (seek P h r b).map (2^h + ·)
    ⟨z.value,1+z.cost⟩

private theorem still {P : α → Bool} (mono : ∀ u v, P u = true → P (u*v) = true)
    (xs : List α) (a : α) (j k : ℕ) (le : j ≤ k)
    (hk : P (a * (xs.take k).prod) = false) : P (a * (xs.take j).prod) = false := by
  by_contra! e
  have ep : P (a * (xs.take j).prod) = true := by simpa using e
  have h := mono _ (((xs.take k).drop j).prod) ep
  rw [mul_assoc,← List.prod_append] at h
  have eq := List.take_append_drop j (xs.take k)
  rw [List.take_take,Nat.min_eq_left le] at eq
  rw [eq,hk] at h
  contradiction

theorem seek_spec (P : α → Bool) (mono : ∀ u v, P u = true → P (u*v) = true)
    (h : ℕ) (t : Tree α) (ok : Valid h t) (a : α) (init : P a = false) :
    let z := seek P h t a
    z.cost = h+1 ∧ z.value ≤ 2^h ∧ ∀ j ≤ 2^h,
      P (a * ((values t).take j).prod) = false ↔ j ≤ z.value := by
  induction h generalizing a t with
  | zero =>
    cases t with
    | branch => cases ok
    | leaf x =>
      simp only [seek, read, values, Nat.pow_zero]
      refine ⟨trivial,by by_cases e : P (a*x) = true <;> simp [e],?_⟩
      intro j hj
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> by_cases e : P (a*x) = true <;> simp [e,init]
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨vl,vr,_⟩ := ok
      obtain ⟨lenL,left⟩ := valid_spec _ _ vl
      simp only [seek,values,Nat.pow_succ,Nat.mul_two]
      have eq : ((values l ++ values r).take (2^h)).prod = read l := by
        rw [← lenL,List.take_left,left]
      cases e : P (a * read l)
      · obtain ⟨c,b,f⟩ := ih r vr _ e
        simp only [Bool.false_eq_true,↓reduceIte,Measured.map,c]
        refine ⟨by omega,by omega,?_⟩
        intro j hj
        by_cases small : j ≤ 2^h
        · have fail := still mono (values l ++ values r) a j _ small (by rwa [eq])
          exact iff_of_true fail (by omega)
        rw [List.take_append,List.take_of_length_le (by omega),lenL,List.prod_append,
          ← left,← mul_assoc,f _ (by omega)]
        omega
      · obtain ⟨c,b,f⟩ := ih l vl a init
        simp only [↓reduceIte,c]
        refine ⟨by omega,by omega,?_⟩
        intro j hj
        by_cases small : j ≤ 2^h
        · rw [List.take_append_of_le_length (by omega),f j small]
        have fail : P (a * ((values l ++ values r).take j).prod) ≠ false := by
          intro bad
          have := still mono _ _ (2^h) j (by omega) bad
          rw [eq,e] at this
          contradiction
        exact iff_of_false fail (by omega)

end AlgorithmAnalysis.SegmentTree
