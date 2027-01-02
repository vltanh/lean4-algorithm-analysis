module
public import AlgorithmAnalysis.DynamicProgramming.BlockSums
public import AlgorithmAnalysis.DynamicProgramming.KnuthTable

/-!
# Merging adjacent piles

Combining two neighbors costs their sum and replaces them with
that sum. The final merge partitions the input into consecutive
blocks. Knuth's table minimizes the cost over all merge orders.
-/

@[expose] public section
namespace AlgorithmAnalysis.AdjacentMerge
open BlockSums KnuthTable

inductive Plan : List ℕ → ℕ → Prop
  | leaf (x : ℕ) : Plan [x] 0
  | join {xs ys : List ℕ} {a b : ℕ} : Plan xs a → Plan ys b →
      Plan (xs++ys) ((xs++ys).sum+(a+b))

inductive Play : List ℕ → List ℕ → ℕ → Prop
  | stop (xs : List ℕ) : Play xs xs 0
  | merge (l r : List ℕ) (x y : ℕ) {zs c} :
      Play (l ++ (x+y)::r) zs c → Play (l ++ x::y::r) zs (x+y+c)

variable {xs ys zs : List ℕ} {a b i j k x y : ℕ}

theorem Plan.positive (h : Plan xs a) : 0 < xs.length := by
  induction h with
  | leaf => simp
  | join _ _ l r => rw [List.length_append]; omega

theorem Play.trans (h : Play xs ys a) (g : Play ys zs b) : Play xs zs (a+b) := by
  induction h with
  | stop => simpa using g
  | merge l r x y _ ih =>
    rw [Nat.add_assoc]
    exact .merge l r x y (ih g)

theorem Play.frame (h : Play xs ys a) (pre post : List ℕ) :
    Play (pre++xs++post) (pre++ys++post) a := by
  induction h with
  | stop => exact .stop _
  | merge l r x y _ ih =>
    simpa only [List.append_assoc,List.cons_append] using
      Play.merge (pre++l) (r++post) x y (by
        simpa only [List.append_assoc,List.cons_append] using ih)

theorem Plan.play (h : Plan xs a) : Play xs [xs.sum] a := by
  induction h with
  | leaf x => simpa using Play.stop [x]
  | @join xs ys a b _ _ ih jh =>
    have l : Play (xs++ys) ([xs.sum]++ys) a := by simpa using ih.frame [] ys
    have r : Play ([xs.sum]++ys) [xs.sum,ys.sum] b := by simpa using jh.frame [xs.sum] []
    have final : Play [xs.sum,ys.sum] [xs.sum+ys.sum] (xs.sum+ys.sum) := by
      simpa using Play.merge [] [] xs.sum ys.sum (.stop _)
    rw [List.sum_append,Nat.add_comm _ (a+b)]
    exact (l.trans r).trans final

/-- Each surviving pile records a consecutive block of the original input. -/
inductive Forest : List ℕ → List ℕ → ℕ → Prop
  | empty : Forest [] [] 0
  | cons {xs ys ws : List ℕ} {a b : ℕ} : Plan xs a → Forest ys ws b →
      Forest (xs++ys) (xs.sum::ws) (a+b)

theorem initial (xs : List ℕ) : Forest xs xs 0 := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih => simpa using Forest.cons (.leaf x) ih

theorem Forest.combine (l r : List ℕ) (h : Forest xs (l ++ x::y::r) a) :
    Forest xs (l ++ (x+y)::r) (a+(x+y)) := by
  induction l generalizing xs a with
  | nil =>
    rw [List.nil_append] at h ⊢
    cases h with
    | @cons us _ _ c _ f tail =>
      cases tail with
      | @cons vs ws _ d e g last =>
        have ok := Forest.cons (f.join g) last
        rw [List.append_assoc,List.sum_append] at ok
        convert ok using 1
        omega
  | cons z l ih =>
    rw [List.cons_append] at h ⊢
    cases h with
    | @cons _ _ _ _ _ f tail =>
      rw [Nat.add_assoc]
      exact .cons f (ih tail)

theorem Forest.follow (h : Forest xs ys a) (steps : Play ys zs b) :
    Forest xs zs (a+b) := by
  induction steps generalizing a with
  | stop => simpa using h
  | merge l r x y _ ih =>
    rw [← Nat.add_assoc]
    exact ih (h.combine l r)

theorem plan_iff : Plan xs a ↔ Play xs [xs.sum] a := by
  refine ⟨Plan.play,fun h => ?_⟩
  have f := (initial xs).follow h
  rw [Nat.zero_add] at f
  generalize eq : xs.sum = u at f
  cases f with
  | cons p ts =>
    cases ts
    simpa using p

def weight (xs : List ℕ) : Weight ℕ :=
  let p := prefixes xs
  fun i j => p (j+1)-p i

theorem weight_eq (xs : List ℕ) (le : i ≤ j) :
    weight xs i j = (block xs i (j+1)).sum :=
  BlockSums.sum xs (by omega)

theorem regular (xs : List ℕ) : Regular (weight xs) := by
  have h := prefixes_mono xs
  constructor
  · intro a b c d ab _ cd
    have u := h (show c+1 ≤ d+1 by omega)
    have v := h ab
    dsimp only [weight]
    omega
  · intro a b c d ab bc cd
    have x := h ab
    have y := h (show b ≤ c+1 by omega)
    have z := h (show c+1 ≤ d+1 by omega)
    dsimp only [weight]
    omega

theorem attain (xs : List ℕ) (i j : ℕ) (le : i ≤ j) (room : j < xs.length) :
    Plan (block xs i (j+1)) (cost (weight xs) i j) := by
  by_cases same : i = j
  · subst j
    rw [base]
    have h := BlockSums.length (i := i) (j := i+1) room
    rw [show i+1-i = 1 by omega] at h
    obtain ⟨x,e⟩ := List.length_eq_one_iff.mp h
    rw [e]
    exact .leaf _
  · have lt : i < j := by omega
    obtain ⟨l,r⟩ := position (weight xs) lt
    have left := attain xs i _ l (r.trans room)
    have right := attain xs _ j r room
    have merged := left.join right
    rw [BlockSums.split xs (by omega) (by omega)] at merged
    rw [chosen _ lt,weight_eq xs le]
    exact merged
termination_by j-i
decreasing_by all_goals omega

theorem Plan.lower {us : List ℕ} (h : Plan us a)
    (room : j < xs.length) (span : block xs i (j+1) = us) :
    cost (weight xs) i j ≤ a := by
  induction h generalizing i j with
  | leaf x =>
    have e := congrArg List.length span
    rw [BlockSums.length room,List.length_singleton] at e
    rw [show i = j by omega,base]
  | @join us vs a b p q ih jh =>
    have e := congrArg List.length span
    rw [BlockSums.length room,List.length_append] at e
    have l := p.positive
    have r := q.positive
    let k := i+us.length-1
    have ik : i ≤ k := by unfold k; omega
    have kj : k < j := by unfold k; omega
    have both := (BlockSums.split xs (i := i) (k := k+1) (j := j+1)
      (by omega) (by omega)).trans span
    obtain ⟨u,v⟩ := List.append_inj both (by
      rw [BlockSums.length (kj.trans room)]
      unfold k
      omega)
    have left := ih (kj.trans room) u
    have right := jh room v
    have t := trial (weight xs) ik kj
    rw [weight_eq xs (by omega),span] at t
    exact t.trans (Nat.add_le_add_left (Nat.add_le_add left right) _)

def solve (xs : List ℕ) := (KnuthTable.solve (weight xs) (xs.length-1)).map Prod.snd

theorem solve_spec (xs : List ℕ) (non : xs ≠ []) :
    let z := solve xs
    let n := xs.length-1
    Play xs [xs.sum] z.value ∧ (∀ r, Play xs [xs.sum] r → z.value ≤ r) ∧
      z.cost = trials (weight xs) n ∧ 2*z.cost + 3*n ≤ 3*n*n+2 := by
  let n := xs.length-1
  have pos := List.length_pos_of_ne_nil non
  have room : n < xs.length := by unfold n; omega
  have all : block xs 0 (n+1) = xs := by
    rw [block,show n+1 = xs.length by unfold n; omega,List.take_length,List.drop_zero]
  obtain ⟨e,c,b⟩ := KnuthTable.solve_spec (regular xs) n
  dsimp only [solve,Measured.map]
  unfold n at e
  rw [e]
  refine ⟨plan_iff.mp ?_,fun r p => (plan_iff.mpr p).lower room all,c,b⟩
  have h := attain xs 0 n (Nat.zero_le _) room
  rw [all] at h
  exact h

theorem solve_empty : (solve []).value = 0 ∧ (solve []).cost = 0 := by decide

/-- A heavy pile at each end, with m unit piles between them. -/
def heavyEnds (m : ℕ) := (m*m+1) :: (List.replicate m 1 ++ [m*m+1])

theorem ends_length (m : ℕ) : (heavyEnds m).length = m + 2 := by
  simp [heavyEnds]

private theorem prefix_ends (m t : ℕ) (le : t ≤ m) :
    prefixes (heavyEnds m) (t+1) = (m*m+1) + t := by
  rw [prefix_eq, heavyEnds, List.take_succ_cons, List.sum_cons,
    List.take_append_of_le_length (by simpa using le)]
  simp [List.take_replicate, min_eq_left le]

private theorem outer (m : ℕ) :
    weight (heavyEnds m) 0 0 = m*m+1 ∧ weight (heavyEnds m) (m+1) (m+1) = m*m+1 := by
  unfold weight
  rw [prefix_ends m 0 (by omega), prefix_ends m m le_rfl, prefix_eq, prefix_eq]
  simp [show m + 1 + 1 = (heavyEnds m).length by rw [ends_length],List.take_length]
  simp [heavyEnds]
  omega

private theorem inside (m i j : ℕ) (pos : 0 < i) (le : i ≤ j) (cap : j ≤ m) :
    cost (weight (heavyEnds m)) i j ≤ (j-i)*m := by
  by_cases h : i=j
  · subst j; simp [base]
  have prior := inside m (i+1) j (by omega) (by omega) cap
  have step := trial (weight (heavyEnds m)) (le_refl i) (show i < j by omega)
  have bound : weight (heavyEnds m) i j ≤ m := by
    dsimp only [weight]
    have start := prefix_ends m (i-1) (by omega)
    rw [Nat.sub_add_cancel pos] at start
    rw [start, prefix_ends m j cap]
    omega
  rw [base] at step
  have e : j-i = j-(i+1)+1 := by omega
  rw [e, Nat.succ_mul]
  omega
termination_by j-i

private theorem middle (m i j : ℕ) (pos : 0 < i) (le : i ≤ j) (cap : j ≤ m) :
    cost (weight (heavyEnds m)) i j < m*m+1 :=
  Nat.lt_succ_of_le ((inside m i j pos le cap).trans (Nat.mul_le_mul_right m (by omega)))

/-- Isolating the left endpoint costs less than merging it even once below the root. -/
theorem first_split (m j : ℕ) (pos : 0 < j) (cap : j ≤ m) :
    root (weight (heavyEnds m)) 0 j = 0 := by
  let w := weight (heavyEnds m)
  have a := trial w le_rfl pos
  simp only [base, zero_add] at a
  have b := middle m 1 j (by omega) pos cap
  have c := chosen w pos
  by_contra! h
  have step := chosen w (show 0 < root w 0 j by exact Nat.pos_of_ne_zero h)
  have e := (regular (heavyEnds m)).nested le_rfl le_rfl (Nat.zero_le (root w 0 j))
  rw [(outer m).1] at e
  dsimp only [w, Nat.succ_eq_add_one] at *
  omega

/-- A proper suffix must isolate its right endpoint. -/
theorem last_split (m i : ℕ) (pos : 0 < i) (cap : i ≤ m) :
    root (weight (heavyEnds m)) i (m+1) = m := by
  let w := weight (heavyEnds m)
  have a := trial w cap (Nat.lt_succ_self m)
  rw [base] at a
  have b := middle m i m pos cap le_rfl
  have c := chosen w (show i < m+1 by omega)
  have r := (position w (show i < m+1 by omega)).2
  by_contra! h
  change root w i (m+1) ≠ m at h
  have step := chosen w (show root w i (m+1)+1 < m+1 by omega)
  have e := (regular (heavyEnds m)).nested (show root w i (m+1)+1 ≤ m+1 by omega) le_rfl le_rfl
  rw [(outer m).2] at e
  dsimp only [w, Nat.succ_eq_add_one] at *
  omega

/-- The final cell inspects every possible split of the whole input. -/
theorem full_window (m : ℕ) :
    width (weight (heavyEnds m)) 0 m = m+1 := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [width,hi,lo,zero_add,show 1+m = m+1 by omega]
    rw [first_split _ _ (by omega) (by omega), last_split _ _ (by omega) (by omega)]
    omega

/-- The split budget is attained for every input length above one,
even with all pile weights strictly positive. -/
theorem sharp (m : ℕ) :
    2 * (solve (heavyEnds m)).cost = 3*m*(m+1) + 2 := by
  have eq := (solve_spec (heavyEnds m) (by simp [heavyEnds])).2.2.1
  rw [ends_length] at eq
  rw [eq]
  exact extremes (regular _) m (first_split m) (last_split m)

end AlgorithmAnalysis.AdjacentMerge
