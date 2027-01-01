module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# Forward chaining on indexed implication rules

A rule with no prerequisites is a fact. Activating a label releases
one counter entry per occurrence of that label. Charge a visit for
each rule and each occurrence during preparation, then for each rule
popped and each counter decremented. Indexing, set operations and
the arithmetic of the counters are separate.
-/

@[expose] public section
namespace AlgorithmAnalysis.Forward
open Measured
variable {α : Type} {m : ℕ}

structure Rules (α : Type) (m : ℕ) where
  body : Fin m → List α
  head : Fin m → α

def Closed (p : Rules α m) (s : Set α) :=
  ∀ i, (∀ a ∈ p.body i, a ∈ s) → p.head i ∈ s

def volume (p : Rules α m) := ∑ i, (p.body i).length

def entries (p : Rules α m) :=
  (List.finRange m).flatMap fun i => (p.body i).map (fun x => (x,i))

theorem entries_length (p : Rules α m) : (entries p).length = volume p := by
  simp [entries,volume,List.length_flatMap,List.finRange,List.map_ofFn,List.sum_ofFn]

inductive Event where | rule | premise
abbrev Counters (m : ℕ) := Fin m → ℕ
abbrev Queue (m : ℕ) := List (Fin m)

section
variable [DecidableEq α]

def scatter : List (α × Fin m) → Measured Event (α → Queue m)
  | [] => Measured.pure fun _ => []
  | (x,i) :: xs => (scatter xs).bind fun b =>
      tick Event (Function.update b x (i :: b x))

theorem scatter_spec (xs : List (α × Fin m)) :
    (scatter xs).cost = xs.length ∧
    ∀ x i, ((scatter xs).value x).count i = xs.count (x,i) := by
  induction xs with
  | nil => simp [scatter,Measured.pure]
  | cons a xs ih =>
    obtain ⟨y,j⟩ := a
    refine ⟨by simp [scatter,Measured.bind,ih.1],?_⟩
    intro x i
    by_cases e : x = y
    · subst y
      simp [scatter,Measured.bind,List.count_cons,ih.2]
    simp [scatter,Measured.bind,e,Ne.symm e,ih.2]

theorem index_spec (p : Rules α m) (x : α) (i : Fin m) :
    ((scatter (entries p)).value x).count i = (p.body i).count x := by
  rw [(scatter_spec _).2, entries,List.count_flatMap]
  have atRule (j : Fin m) :
      ((p.body j).map (fun a => (a,j))).count (x,i) =
        if j = i then (p.body i).count x else 0 := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact List.count_map_of_injective (p.body i) (fun a => (a,i))
        (fun _ _ h => (Prod.mk.inj h).1) x
    rw [ite_eq_right e, List.count_eq_zero]
    simp [e]
  simp [List.finRange,List.map_ofFn,List.sum_ofFn,atRule]

def missing (p : Rules α m) (s : Finset α) (i : Fin m) :=
  (p.body i).countP fun x => decide (x ∉ s)

theorem ready_iff (p : Rules α m) (s : Finset α) (i : Fin m) :
    missing p s i = 0 ↔ ∀ a ∈ p.body i, a ∈ s := by
  simp [missing,List.countP_eq_zero]

theorem activate (p : Rules α m) (s : Finset α) (x : α) (i : Fin m) :
    missing p s i =
      (if x ∈ s then 0 else (p.body i).count x) + missing p (insert x s) i := by
  unfold missing
  induction p.body i with
  | nil => simp
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y
      by_cases hx : x ∈ s <;> simp [hx] at ih ⊢
      omega
    simp [List.countP_cons,eq] at ih ⊢
    omega

end

def load (d : Counters m) (i : Fin m) := d i + if d i = 0 then 0 else 1

/-- Each unready rule has credit for its final pop and for each remaining occurrence. -/
def budget (d : Counters m) (q : Queue m) := (∑ i, load d i) + q.length

def lower (d : Counters m) (i : Fin m) :=
  Function.update d i (d i - 1)

def push (d : Counters m) (i : Fin m) (q : Queue m) :=
  if d i = 1 then i :: q else q

theorem lower_budget (d : Counters m) (q : Queue m) (i : Fin m) (pos : 0 < d i) :
    budget d q = 1 + budget (lower d i) (push d i q) := by
  let k := if d i = 1 then 2 else 1
  have point (j : Fin m) : load d j = load (lower d i) j + if i = j then k else 0 := by
    by_cases h : i = j
    · subst j
      simp [load,lower,k]
      split_ifs <;> omega
    simp [load,lower,h,Ne.symm h]
  have e : ∑ j, load d j = (∑ j, load (lower d i) j) + k := by
    conv => lhs; arg 2; ext j; rw [point]
    rw [Finset.sum_add_distrib]
    simp
  rw [budget, budget,e]
  by_cases h : d i = 1 <;> simp [k,push,h] <;> omega

def release : Queue m → Counters m → Queue m → Measured Event (Counters m × Queue m)
  | [], d, q => Measured.pure (d,q)
  | i :: is, d, q =>
    (pay Event 1).bind fun _ => release is (lower d i) (push d i q)

theorem release_spec (ids : Queue m) (d e : Counters m) (q : Queue m)
    (eq : ∀ i, d i = ids.count i + e i) :
    let z := release ids d q
    z.value.1 = e ∧ (∀ i, i ∈ z.value.2 ↔ i ∈ q ∨ (0 < d i ∧ e i = 0)) ∧
      z.cost = ids.length ∧ budget d q = ids.length + budget e z.value.2 := by
  induction ids generalizing d q with
  | nil =>
    have h : d = e := funext fun i => by simpa using eq i
    subst d
    simp [release,Measured.pure]
    intro i hi hz
    omega
  | cons j ids ih =>
    have h := eq j
    simp at h
    have rem (i) : lower d j i = ids.count i + e i := by
      by_cases a : i = j
      · subst i; simp [lower]; omega
      simpa [lower,a,Ne.symm a] using eq i
    obtain ⟨out,mem,c,p⟩ := ih _ (push d j q) rem
    simp only [release,Measured.bind,pay, out,c,List.length_cons, true_and]
    refine ⟨?_,by omega,?_⟩
    · intro i
      rw [mem]
      by_cases a : i = j
      · subst i
        by_cases z : d j = 1
        · simp [push,z,show e j = 0 by omega]
        simp [push,z,lower,show 0 < d j - 1 by omega,show 0 < d j by omega]
      unfold push
      split <;> simp [lower,a]
    rw [lower_budget d q j (by omega),p]
    omega

variable [DecidableEq α]

def drain (p : Rules α m) (watch : α → Queue m) :
    ℕ → Finset α → Counters m → Queue m → Measured Event (Finset α)
  | 0, s, _, _ => Measured.pure s
  | _+1, s, _, [] => Measured.pure s
  | k+1, s, d, j :: q =>
    (tick Event (p.head j)).bind fun x =>
      (release (if x ∈ s then [] else watch x) d q).bind fun z =>
        drain p watch k (insert x s) z.1 z.2

structure Ready (p : Rules α m) (s : Finset α) (d : Counters m) (q : Queue m) : Prop where
  counters : ∀ i, d i = missing p s i
  enabled : ∀ i ∈ q, d i = 0
  cover : ∀ i, d i = 0 → p.head i ∈ s ∨ i ∈ q

theorem Ready.done {p : Rules α m} {s : Finset α} {d : Counters m}
    (ok : Ready p s d []) : Closed p ↑s := by
  intro i h
  have e := (ready_iff p s i).mpr h
  exact (ok.cover i ((ok.counters i).trans e)).resolve_right (List.not_mem_nil)

theorem drain_spec (p : Rules α m) (watch : α → Queue m)
    (index : ∀ x i, (watch x).count i = (p.body i).count x)
    (k : ℕ) (s : Finset α) (d : Counters m) (q : Queue m)
    (ok : Ready p s d q) (enough : budget d q ≤ k) :
    let z := drain p watch k s d q
    z.cost + budget (missing p z.value) [] = budget d q ∧
    Closed p ↑z.value ∧ ∀ t : Set α, Closed p t → ↑s ⊆ t → ↑z.value ⊆ t := by
  induction k generalizing s d q with
  | zero =>
    have e : q = [] := by
      apply List.length_eq_zero_iff.mp
      unfold budget at enough
      omega
    subst q
    have same := funext ok.counters
    exact ⟨by simp [drain,Measured.pure,same],ok.done,fun _ _ sub => sub⟩
  | succ k ih =>
    cases q with
    | nil =>
      have same := funext ok.counters
      exact ⟨by simp [drain,Measured.pure,same],ok.done,fun _ _ sub => sub⟩
    | cons j q =>
      let x := p.head j
      let ids := if x ∈ s then [] else watch x
      let t := insert x s
      let e := missing p t
      let next := (release ids d q).value.2
      have eq (i) : d i = ids.count i + e i := by
        rw [ok.counters,activate p s x i]
        unfold ids e t
        split <;> simp [index]
      obtain ⟨out,mem,c,pot⟩ := release_spec ids d e q eq
      have step : budget d (j :: q) = 1 + ids.length + budget e next := by
        have : budget d (j :: q) = budget d q + 1 := by simp [budget,Nat.add_assoc]
        rw [this,pot]
        unfold next
        omega
      have valid : Ready p t e next := by
        refine ⟨fun _ => rfl,?_,?_⟩
        · intro i hi
          rcases (mem i).mp hi with old|fresh
          · have := ok.enabled i (List.mem_cons_of_mem _ old)
            have := eq i
            omega
          exact fresh.2
        · intro i hi
          by_cases was : d i = 0
          · rcases ok.cover i was with seen|queued
            · exact Or.inl (Finset.mem_insert_of_mem seen)
            rcases List.mem_cons.mp queued with rfl|h
            · exact Or.inl (Finset.mem_insert_self ..)
            exact Or.inr ((mem i).mpr (Or.inl h))
          exact Or.inr ((mem i).mpr (Or.inr ⟨Nat.pos_of_ne_zero was,hi⟩))
      obtain ⟨cost,closed,least⟩ := ih t e next valid (by omega)
      have unfold_step : drain p watch (k+1) s d (j::q) =
          ⟨(drain p watch k t e next).value,1 + (ids.length + (drain p watch k t e next).cost)⟩ := by
        rw [drain]
        change (⟨(drain p watch k t (release ids d q).value.1 next).value,
          1 + ((release ids d q).cost + (drain p watch k t (release ids d q).value.1 next).cost)⟩ :
          Measured Event (Finset α)) = _
        rw [c,out]
      rw [unfold_step]
      refine ⟨by dsimp only; omega, closed,?_⟩
      intro model validModel sub
      apply least model validModel
      have enabled := ok.enabled j List.mem_cons_self
      have input := (ready_iff p s j).mp ((ok.counters j).symm.trans enabled)
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|old
      · exact validModel j (fun b hb => sub (input b hb))
      exact sub old

def initial (p : Rules α m) : Counters m := fun i => (p.body i).length

def facts (p : Rules α m) : Queue m :=
  (List.finRange m).filter fun i => (p.body i).isEmpty

theorem start (p : Rules α m) : Ready p ∅ (initial p) (facts p) := by
  constructor
  · intro i
    simp [initial,missing]
  · intro i hi
    simpa [initial,facts] using hi
  · intro i h
    simp [facts,initial] at h ⊢
    exact h

omit [DecidableEq α] in
theorem start_budget (p : Rules α m) :
    budget (initial p) (facts p) = m + volume p := by
  have count : (facts p).length = ∑ i, if (p.body i).isEmpty then 1 else 0 := by
    have h (l : List (Fin m)) : (l.filter fun i => (p.body i).isEmpty).length =
        (l.map fun i => if (p.body i).isEmpty then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons i is ih =>
        by_cases e : p.body i = [] <;> simp [e,ih,Nat.add_comm]
    rw [facts,h,List.finRange,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [budget,count,← Finset.sum_add_distrib]
  have all : m = ∑ _i : Fin m, (1 : ℕ) := by simp
  unfold volume
  conv => rhs; lhs; rw [all]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [load,initial]
  split <;> omega

/-- Saturate the facts under all rules. Only the finite support of the rules is needed. -/
def closure (p : Rules α m) : Measured Event (Finset α) :=
  let incidences := entries p
  (scatter incidences).bind fun watch =>
    (pay Event m).bind fun _ =>
      drain p watch (m + incidences.length) ∅ (initial p) (facts p)

theorem closure_exact (p : Rules α m) :
    let z := closure p
    z.cost + budget (missing p z.value) [] = 2 * (m + volume p) ∧
    Closed p ↑z.value ∧ ∀ t : Set α, Closed p t → ↑z.value ⊆ t := by
  obtain ⟨c,closed,least⟩ := drain_spec p _ (index_spec p) (m + (entries p).length)
    _ _ _ (start p) (by rw [start_budget, entries_length])
  refine ⟨?_,closed,fun t h => least t h (by simp)⟩
  simp only [closure,Measured.bind,pay,(scatter_spec _).1]
  rw [start_budget] at c
  have := entries_length p
  omega

theorem closure_spec (p : Rules α m) :
    (closure p).Ensures (2 * (m + volume p))
      (fun s => Closed p ↑s ∧ ∀ t : Set α, Closed p t → ↑s ⊆ t) :=
  ⟨Nat.le.intro (closure_exact p).1,(closure_exact p).2⟩

theorem tight_iff (p : Rules α m) :
    (closure p).cost = 2 * (m + volume p) ↔
    ∀ i, ∀ x ∈ p.body i, x ∈ (closure p).value := by
  rw [← (closure_exact p).1, Nat.left_eq_add, budget,
      List.length_nil, Nat.add_zero, Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    apply (ready_iff _ _ _).mp
    have := h i (Finset.mem_univ i)
    unfold load at this
    omega
  intro h i _
  simp [load,(ready_iff _ _ i).mpr (h i)]

end AlgorithmAnalysis.Forward
