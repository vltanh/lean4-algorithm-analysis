module
public import AlgorithmAnalysis.Graphs.Flow.Residual

@[expose] public section
/-! Finite BFS levels. The unreachable value is n, including for the
accounting argument when a previously reachable vertex becomes unreachable. -/
namespace AlgorithmAnalysis.Flow
open Finset Bucket
variable {n : ℕ} {c f g : Mat n} {s t x y : Fin n}
abbrev Dist (n : ℕ) := Fin n → ℕ
def net (c f : Mat n) : Net n := ⟨fun _ => [],residual c f⟩
def levels (c f : Mat n) (s : Fin n) : Labels n := (bfs (residual c f) [s]).1
def dist (c f : Mat n) (s : Fin n) : Dist n :=
  let l := levels c f s
  fun x => (l[x]'x.isLt).getD n

theorem dist_eq {k} (h : (levels c f s)[x] = some k) : dist c f s x = k := by
  change (levels c f s)[x].getD n = k
  rw [h]; rfl

theorem label (c f : Mat n) (s : Fin n) :
    Exact (net c f) [s] (levels c f s) := Bucket.verified _ _

theorem from_level {k} (h : (levels c f s)[x] = some (k+1)) :
    ∃ v : Fin n, (levels c f s)[v] = some k ∧ f v x < c v x := by
  have L := label c f s
  have w := L.1 x _ h
  cases w with
  | zero _ e => simp [net] at e
  | @one v _ _ p e =>
    obtain ⟨j,r,b⟩ := L.2 _ _ p
    obtain ⟨l,t,o⟩ := L.2 _ _ ((L.1 _ _ b).one e)
    rw [h,Option.some.injEq] at o
    exact ⟨v,by rw [b,show j = k by omega],by simpa [net,residual] using e⟩

theorem lt_n {k} (h : (levels c f s)[x] = some k) : k < n := by
  have r : range (k+1) ⊆ univ.image (dist c f s) := by
    induction k generalizing x with
    | zero =>
      intro i hi
      have e : i = 0 := by simpa using hi
      exact mem_image.mpr ⟨x,mem_univ _,(dist_eq h).trans e.symm⟩
    | succ k ih =>
      obtain ⟨v,b,_⟩ := from_level h
      intro i hi
      rcases (show i < k+1 ∨ i = k+1 by have := mem_range.mp hi; omega) with l|l
      · exact ih b (mem_range.mpr l)
      · exact mem_image.mpr ⟨x,mem_univ _,(dist_eq h).trans l.symm⟩
  change k + 1 ≤ n
  simpa using (card_le_card r).trans card_image_le

theorem level_le (c f : Mat n) (s x : Fin n) : dist c f s x ≤ n := by
  unfold dist
  cases h : (levels c f s)[x] with
  | none => exact le_rfl
  | some k => exact (lt_n h).le

theorem finite {k} (h : dist c f s x = k) (p : k < n) :
    (levels c f s)[x] = some k := by
  unfold dist at h
  cases e : (levels c f s)[x] <;> simp [e] at h <;> simp [*]; omega

theorem base_dist (c f : Mat n) (s : Fin n) : dist c f s s = 0 := by
  obtain ⟨i,h,w⟩ := (label c f s).2 _ _ (.root (x := s) (by simp))
  exact (dist_eq w).trans (Nat.eq_zero_of_le_zero h)

theorem zero_level (h : dist c f s x = 0) : x = s := by
  have w := (label c f s).1 x _ (finite h (Nat.zero_lt_of_lt s.isLt))
  cases w with
  | root p => exact List.mem_singleton.mp p
  | zero _ p => simp [net] at p

theorem residual_step (h : f x y < c x y) : dist c f s y ≤ dist c f s x + 1 := by
  by_cases u : dist c f s x < n
  · have w := (label c f s).1 x _ (finite rfl u)
    obtain ⟨j,b,e⟩ := (label c f s).2 _ _ (w.one (y := y) (by simp [net,residual,h]))
    exact (dist_eq e).le.trans b
  · exact (level_le _ _ _ _).trans (by omega)

theorem levels_mono (z : ∀ i j, f i j < g i j → dist c f s j = dist c f s i + 1)
    (F : ∀ i j, f i j = -f j i) (H : ∀ i j, g i j = -g j i) (v : Fin n) :
    dist c f s v ≤ dist c g s v := by
  have w {y j} (p : Walk (net c g) [s] y j) : dist c f s y ≤ j := by
    induction p with
    | root h => rw [List.mem_singleton.mp h,base_dist]
    | zero _ e => simp [net] at e
    | @one x y k _ e ih =>
      have b : g x y < c x y := by simpa [net,residual] using e
      by_cases r : f x y < c x y
      · exact (residual_step r).trans (by omega)
      · have := z y x (by have := F x y; have := H x y; omega)
        omega
  by_cases h : dist c g s v < n
  · exact w ((label c g s).1 _ _ (finite rfl h))
  · exact (level_le _ _ _ _).trans (not_lt.mp h)

theorem finish {c f : Mat n} {s t : Fin n} (F : Feasible c s t f)
    (u : dist c f s t = n) : Optimal c s t (answer c f s) := by
  let a := (answer c f s).side
  have mem (i) : a i = true ↔ dist c f s i < n := by
    change (levels c f s)[i].isSome = true ↔ _
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨j,h⟩
      exact (dist_eq h).trans_lt (lt_n h)
    · exact fun l => ⟨_,finite rfl l⟩
  have A : Sep s t a := ⟨(mem s).mpr (by rw [base_dist]; exact Nat.zero_lt_of_lt s.isLt),
    by by_contra! h; have := (mem t).mp (by simpa using h); omega⟩
  apply verified
  apply decide_eq_true
  refine ⟨F,A,(across F A).trans ?_⟩
  change cut f a = cut c a
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  next p =>
    simp at p
    apply le_antisymm (F.1 i j).2
    by_contra! e
    have w := (label c f s).1 i _ (finite rfl ((mem i).mp p.1))
    obtain ⟨k,_,h⟩ := (label c f s).2 _ _ (w.one (y := j) (by simp [net,residual,e]))
    have : a j = true := (mem j).mpr (by exact (dist_eq h).trans_lt (lt_n h))
    simp [p.2] at this
  next => rfl
end AlgorithmAnalysis.Flow
