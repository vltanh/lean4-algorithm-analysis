module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Core.Minimize
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith

/-! Exact tours on complete directed graphs. One state per remaining
subset and current city. The measurement counts successor trials, and
excludes the representation and indexing of masks. -/

@[expose] public section
namespace AlgorithmAnalysis.HeldKarp
open Finset Minimize
variable {n : ℕ}
abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Path (n : ℕ) := List (Fin n) × ℤ
abbrev Table (n : ℕ) := Mask n → Fin n → Option (Path n)
variable (w : Fin n → Fin n → ℤ) (root : Fin n)

/-- A tour visits each remaining city once, ending with the arc home. -/
inductive Tour : Mask n → Fin n → Path n → Prop
  | done (x) : Tour ∅ x ([root], w x root)
  | step {s x y p} (hy : y ∈ s) (tail : Tour (s.erase y) y p) :
    Tour s x (y::p.1,w x y + p.2)

theorem possible (s : Mask n) (x : Fin n) : ∃ p, Tour w root s x p := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with rfl|⟨y,hy⟩
    · exact ⟨_,.done _⟩
    obtain ⟨p,hp⟩ := ih _ (erase_ssubset hy) y
    exact ⟨_,.step hy hp⟩

def attempt (d : Table n) (s : Mask n) (x y : Fin n) :=
  (d (s.erase y) y).map fun p => (y::p.1,w x y + p.2)

noncomputable def cell (d : Table n) (s : Mask n) (x : Fin n) :
    Measured Trial (Option (Path n)) :=
  if s = ∅ then ⟨some ([root],w x root),0⟩ else
    run Prod.snd (attempt w d s x) s.toList

def Best (d : Table n) (s : Mask n) := ∀ x, Optimal Prod.snd (Tour w root s x) (d s x)

theorem cell_spec (d : Table n) (s : Mask n) (x : Fin n)
    (h : ∀ y ∈ s, Best w root d (s.erase y)) :
    (cell w root d s x).cost = s.card ∧
    Optimal Prod.snd (Tour w root s x) (cell w root d s x).value := by
  unfold cell
  split
  · subst s
    refine ⟨rfl,?_,?_⟩
    · intro p e; cases e; exact .done _
    · intro p t
      cases t with
      | done => exact ⟨_,rfl,le_rfl⟩
      | step hy => simp at hy
  · rename_i ne
    obtain ⟨a,b⟩ := run_spec Prod.snd (attempt w d s x) s.toList
    refine ⟨a.trans (length_toList _),b.transfer ?_ ?_⟩
    · rintro p ⟨y,hy,hp⟩
      obtain ⟨q,eq,rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [mem_toList] at hy
      exact .step hy ((h y hy y).sound q eq)
    · intro p t
      cases t with
      | done => contradiction
      | @step s x y p hy tail =>
        obtain ⟨q,eq,le⟩ := (h y hy y).least p tail
        exact ⟨_,⟨y,mem_toList.mpr hy,by unfold attempt; rw [eq]; rfl⟩,add_le_add_right le _⟩

/-- The tail contains all smaller masks. Each vector of n answers is
materialized before extending the lookup function. -/
noncomputable def build : List (Mask n) → Measured Trial (Table n)
  | [] => ⟨fun _ _ => none,0⟩
  | s::ls =>
    let t := build ls
    let z := Measured.tabulate (cell w root t.value s)
    ⟨Function.update t.value s z.value,t.cost + z.cost⟩

def Closed (ls : List (Mask n)) := ∀ s ∈ ls, ∀ y ∈ s, s.erase y ∈ ls

theorem build_spec (ls : List (Mask n)) (closed : Closed ls)
    (ord : ls.Pairwise fun a b => b.card ≤ a.card) :
    (build w root ls).cost ≤ ls.length * (n*n) ∧
    ∀ s ∈ ls, Best w root (build w root ls).value s := by
  induction ls with
  | nil => simp [build]
  | cons s ls ih =>
    obtain ⟨large,order⟩ := List.pairwise_cons.mp ord
    have tail (u : Mask n) (hu : u ∈ s::ls) (y : Fin n) (hy : y ∈ u) : u.erase y ∈ ls := by
      rcases List.mem_cons.mp (closed u hu y hy) with e|e
      · have b : u.card ≤ s.card := by
          rcases List.mem_cons.mp hu with rfl|h
          · exact le_rfl
          · exact large u h
        have := card_erase_lt_of_mem hy
        rw [e] at this
        omega
      · exact e
    obtain ⟨cap,ok⟩ := ih (fun u hu => tail u (by simp [hu])) order
    have spec := fun x => cell_spec w root _ s x
      (fun y hy => ok _ (tail _ List.mem_cons_self y hy))
    simp only [build,Measured.tabulate_cost,Measured.tabulate_value]
    constructor
    · have b : s.card ≤ n := by simpa using card_le_univ s
      simp only [fun x => (spec x).1,sum_const,card_univ,Fintype.card_fin,List.length_cons,
        Nat.succ_mul]
      exact Nat.add_le_add cap (Nat.mul_le_mul_left n b)
    · intro u hu x
      by_cases e : u = s
      · subst u
        rw [Function.update_self]
        exact (spec x).2
      · rw [Function.update_of_ne e]
        exact ok u ((List.mem_cons.mp hu).resolve_left e) x

noncomputable def masks (s : Mask n) :=
  s.powerset.toList.mergeSort (fun a b => decide (b.card ≤ a.card))

noncomputable def solve : Measured Trial (Option (Path n)) :=
  let s := univ.erase root
  (build w root (masks s)).map fun d => d s root

theorem exact :
    (solve w root).cost ≤ 2^(n-1)*(n*n) ∧
    ∃ p, (solve w root).value = some p ∧ Tour w root (univ.erase root) root p ∧
    ∀ q, Tour w root (univ.erase root) root q → p.2 ≤ q.2 := by
  let s := univ.erase root
  have perm : (masks s).Perm s.powerset.toList := List.mergeSort_perm _ _
  have mem (u : Mask n) : u ∈ masks s ↔ u ⊆ s := by rw [perm.mem_iff,mem_toList,mem_powerset]
  have ord := List.pairwise_mergeSort (le := fun a b : Mask n => decide (b.card ≤ a.card))
    (by simp; intros; omega) (by simp; intros; omega) s.powerset.toList
  simp only [decide_eq_true_eq] at ord
  obtain ⟨b,h⟩ := build_spec w root (masks s)
    (fun u hu y _ => (mem _).mpr ((erase_subset y u).trans ((mem _).mp hu))) ord
  have opt := h s ((mem s).mpr (by exact fun _ p => p)) root
  obtain ⟨p,ok⟩ := possible w root s root
  obtain ⟨q,e,_⟩ := opt.least _ ok
  rw [perm.length_eq,length_toList,card_powerset] at b
  have sc : s.card = n-1 := by simp [s,card_erase_of_mem]
  rw [sc] at b
  exact ⟨b,q,e,opt.sound q e,fun _ t => opt.le e t⟩

end AlgorithmAnalysis.HeldKarp
