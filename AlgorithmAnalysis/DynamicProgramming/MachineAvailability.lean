module
public import AlgorithmAnalysis.DynamicProgramming.Rooms
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Order.MinMax

/-!
# Comparing machine availability

Score a partial schedule at time `t` by adding the number of accepted
jobs to the number of machines whose last booking ends by `t`. Among
the machines free at the next start, using the latest release maximizes
this score simultaneously at every time before the new finish.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines

def free (slots : List ℕ) (t : ℕ) := (slots.filter (· ≤ t)).length

def score (g : ℕ) (slots : List ℕ) (t : ℕ) := g + free slots t

variable {s e t p g b d f : ℕ} {a a' c c' : List ℕ}

theorem free_cons (p : ℕ) (a : List ℕ) (t : ℕ) :
    free (p::a) t = free a t + if p ≤ t then 1 else 0 := by
  by_cases h : p ≤ t <;> simp [free,h]

theorem free_le (a : List ℕ) (t : ℕ) : free a t ≤ a.length := List.length_filter_le _ _

theorem free_all (h : ∀ p ∈ a, p ≤ t) : free a t = a.length := by
  rw [free,List.filter_eq_self.mpr (fun x m => decide_eq_true (h x m))]

theorem free_mono (h : ∀ p ∈ a, p ≤ t → p ≤ s) : free a t ≤ free a s := by
  induction a with
  | nil => exact le_rfl
  | cons p a ih =>
    have := ih fun q m => h q (.tail _ m)
    have := h p (.head _)
    rw [free_cons,free_cons]
    split <;> split <;> omega

theorem free_erase (m : p ∈ a) (t : ℕ) :
    free a t = free (a.erase p) t + if p ≤ t then 1 else 0 :=
  ((List.perm_cons_erase m).filter _).length_eq.trans (free_cons p _ t)

inductive Move (s e : ℕ) (a : List ℕ) : List ℕ → ℕ → Prop
  | pass : Move s e a a 0
  | use (p : ℕ) (mem : p ∈ a) (ready : p ≤ s) : Move s e a (e :: a.erase p) 1

inductive Latest (s e : ℕ) (a : List ℕ) : List ℕ → ℕ → Prop
  | pass (blocked : ∀ p ∈ a, s < p) : Latest s e a a 0
  | use (p : ℕ) (mem : p ∈ a) (ready : p ≤ s) (best : ∀ q ∈ a, q ≤ s → q ≤ p) :
      Latest s e a (e :: a.erase p) 1

theorem Latest.move (h : Latest s e a a' d) : Move s e a a' d := by
  cases h with
  | pass => exact .pass
  | use p m ok _ => exact .use p m ok

theorem Move.size (h : Move s e a a' d) : a'.length = a.length := by
  cases h with
  | pass => rfl
  | use p m _ =>
    rw [List.length_cons]
    simpa using (List.perm_cons_erase m).length_eq.symm

theorem Move.early (h : Move s e a a' d) (early : ∀ p ∈ a, p ≤ e) :
    ∀ p ∈ a', p ≤ e := by
  cases h with
  | pass => exact early
  | use p m _ =>
    intro q mq
    rcases List.mem_cons.mp mq with rfl|mq
    · exact le_rfl
    · exact early q (List.erase_sublist.subset mq)

theorem Move.count_le (h : Move s e a a' d) (g : ℕ) :
    g+d ≤ min (g+1) (score g a s) := by
  unfold score
  cases h with
  | pass => omega
  | use p m ok =>
    rw [free_erase m,ite_eq_left ok]
    omega

theorem Latest.count_eq (h : Latest s e a a' d) (g : ℕ) :
    g+d = min (g+1) (score g a s) := by
  unfold score
  cases h with
  | pass blocked =>
    have z : free a s = 0 := by
      rw [free,List.filter_eq_nil_iff.mpr (fun x m => by simp [(blocked x m).not_ge])]
      rfl
    omega
  | use p m ok _ =>
    rw [free_erase m,ite_eq_left ok]
    omega

def target (g : ℕ) (a : List ℕ) (s t : ℕ) :=
  if t < s then min (score g a t + 1) (score g a s) else score g a t

theorem Move.score_le (h : Move s e a a' d) (g : ℕ) (early : t < e) :
    score (g+d) a' t ≤ target g a s t := by
  unfold target score
  cases h with
  | pass =>
    split
    next before =>
      have small : free a t ≤ free a s := free_mono fun _ _ ht => ht.trans before.le
      omega
    · omega
  | use p m ok =>
    rw [free_cons,ite_eq_right early.not_ge,free_erase m t,free_erase m s,ite_eq_left ok]
    split
    next before =>
      have small : free (a.erase p) t ≤ free (a.erase p) s :=
        free_mono fun _ _ ht => ht.trans before.le
      split <;> omega
    · rw [ite_eq_left (by omega)]
      omega

theorem Latest.score_eq (h : Latest s e a a' d) (g : ℕ) (early : t < e) :
    score (g+d) a' t = target g a s t := by
  unfold target score
  cases h with
  | pass blocked =>
    split
    next before =>
      have small : free a t = free a s := le_antisymm
        (free_mono fun _ _ ht => ht.trans before.le)
        (free_mono fun x m le => (le.not_gt (blocked x m)).elim)
      omega
    · omega
  | use p m ok best =>
    rw [free_cons,ite_eq_right early.not_ge,free_erase m t,free_erase m s,ite_eq_left ok]
    split
    next before =>
      have small : free (a.erase p) t ≤ free (a.erase p) s :=
        free_mono fun _ _ ht => ht.trans before.le
      split
      next pt =>
        have large : free (a.erase p) s ≤ free (a.erase p) t :=
          free_mono fun x mx le => (best x (List.erase_sublist.subset mx) le).trans pt
        omega
      · omega
    · rw [ite_eq_left (by omega)]
      omega

structure Leads (g : ℕ) (a : List ℕ) (b : ℕ) (c : List ℕ) : Prop where
  count : b ≤ g
  size : c.length = a.length
  profile : ∀ t, score b c t ≤ score g a t

theorem Leads.step (h : Leads g a b c) (early : ∀ p ∈ a, p ≤ e)
    (best : Latest s e a a' d) (other : Move s e c c' f) :
    Leads (g+d) a' (b+f) c' := by
  have count : b+f ≤ g+d := by
    rw [best.count_eq]
    exact (other.count_le b).trans (min_le_min (Nat.add_le_add_right h.count 1) (h.profile s))
  have size := other.size.trans (h.size.trans best.move.size.symm)
  refine ⟨count,size,fun t => ?_⟩
  by_cases lt : t < e
  · rw [best.score_eq _ lt]
    apply (other.score_le b lt).trans
    unfold target
    split
    · exact min_le_min (Nat.add_le_add_right (h.profile t) 1) (h.profile s)
    · exact h.profile t
  · have full : free a' t = a'.length :=
      free_all fun x mx => (best.move.early early x mx).trans (by omega)
    unfold score
    have := free_le c' t
    omega

end AlgorithmAnalysis.Machines
