module
public import AlgorithmAnalysis.Graphs.Flow.ReducedCosts

/-!
# Augmentation on tight arcs

A route lists its arcs in reverse order. Each edge identity is used at
most once, even if the two residual directions coexist. Sending one unit
preserves the price inequalities since a newly opened arc has slack zero.
-/
@[expose] public section
namespace AlgorithmAnalysis.MinCost
open Finset
variable {n m : ℕ}

inductive Route (G : Network n m) (f : Flow m) (p : Price n) (s : Fin n) :
    Fin n → List (Arc m) → Prop
  | root : Route G f p s s []
  | step {a : Arc m} {as : List (Arc m)} :
      Route G f p s (tail G a) as → live G f a → slack G p a = 0 →
      a.1 ∉ as.map Prod.fst → Route G f p s (head G a) (a :: as)

def push (f : Flow m) (a : Arc m) :=
  fun i => if i = a.1 then (if a.2 then f i + 1 else f i - 1) else f i

def augment (f : Flow m) (as : List (Arc m)) := as.foldr (fun a g => push g a) f

def excess (G : Network n m) (d : Fin n → ℤ) (f : Flow m) :=
  ∑ v, (d v - net G f v).toNat

variable {G : Network n m} {d : Fin n → ℤ} {f g : Flow m} {p q : Price n}
  {s t : Fin n} {a : Arc m} {as : List (Arc m)}

theorem push_spec (b : Bounded G f) (h : Dual G f p) (ha : live G f a)
    (tight : slack G p a = 0) : Bounded G (push f a) ∧ Dual G (push f a) p := by
  rcases a with ⟨i,c⟩
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      have := b i
      cases c <;> simp [live,push] at ha ⊢ <;> omega
    · simpa [push,e] using b j
  · rintro ⟨j,l⟩ hj
    by_cases e : j = i
    · subst j
      cases c <;> cases l <;> simp [slack,tail,head] at tight ⊢ <;> omega
    · apply h
      simpa [live,push,e] using hj

theorem net_push (G : Network n m) (f : Flow m) (a : Arc m) (v : Fin n) :
    net G (push f a) v = net G f v + (if tail G a = v then 1 else 0) -
      (if head G a = v then 1 else 0) := by
  rcases a with ⟨i,c⟩
  let term (g : Flow m) (j : Fin m) :=
    (if G.x j = v then g j else 0) - (if G.y j = v then g j else 0)
  have eq : ∑ j ∈ univ.erase i, term (push f (i,c)) j = ∑ j ∈ univ.erase i, term f j := by
    apply sum_congr rfl
    intro j hj
    simp [term,push,(mem_erase.mp hj).1]
  unfold net
  rw [← add_sum_erase univ (term (push f (i,c))) (mem_univ i),
      ← add_sum_erase univ (term f) (mem_univ i),eq]
  cases c <;> simp [tail,head,term,push] <;> split_ifs <;> omega

theorem unchanged {i : Fin m} (h : i ∉ as.map Prod.fst) : augment f as i = f i := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    change push (augment f as) a i = _
    simp [push,h.1,ih h.2]

theorem Route.reprice (r : Route G f p s t as)
    (keep : ∀ a ∈ as, slack G q a = slack G p a) : Route G f q s t as := by
  induction r with
  | root => exact .root
  | step _ l h new ih =>
    exact .step (ih fun a ha => keep a (List.mem_cons_of_mem _ ha)) l
      ((keep _ List.mem_cons_self).trans h) new

theorem Route.augment_spec (r : Route G f p s t as) (b : Bounded G f) (h : Dual G f p) :
    Bounded G (augment f as) ∧ Dual G (augment f as) p ∧
      ∀ v, net G (augment f as) v = net G f v + (if s = v then 1 else 0) -
        (if t = v then 1 else 0) := by
  induction r with
  | root => exact ⟨b,h,fun v => by simp [augment]⟩
  | @step a as r l z fresh ih =>
    obtain ⟨b',h',eq⟩ := ih
    have l' : live G (augment f as) a := by simpa [live,unchanged fresh] using l
    obtain ⟨b'',h''⟩ := push_spec b' h' l' z
    refine ⟨b'',h'',fun v => ?_⟩
    change net G (push (augment f as) a) v = _
    rw [net_push,eq]
    omega

theorem Route.improves (r : Route G f p s t as) (b : Bounded G f) (h : Dual G f p)
    (src : net G f s < d s) (dst : d t < net G f t) :
    excess G d (augment f as) + 1 = excess G d f := by
  have pt (i : Fin n) : (d i - net G f i).toNat =
      (d i - net G (augment f as) i).toNat + if s = i then 1 else 0 := by
    rw [(r.augment_spec b h).2.2 i]
    split_ifs <;> subst_vars <;> omega
  unfold excess
  simp_rw [pt]
  simp [sum_add_distrib]

theorem finished (zero : ∑ v, d v = 0) (b : Bounded G f) (h : Dual G f p)
    (done : excess G d f = 0) : Optimal G d f := by
  have le (i : Fin n) (hi : i ∈ univ) : d i ≤ net G f i := by
    have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp done i hi
    omega
  have eq := (sum_eq_sum_iff_of_le le).mp (zero.trans (net_zero G f).symm)
  exact h.optimal ⟨b,fun i => (eq i (mem_univ _)).symm⟩

end AlgorithmAnalysis.MinCost
