module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic

/-!
# R-way prefix trees

A key is a word over `Fin r`. The root can bind the empty word, and an
internal node can bind a key independently of its descendants. A visit
counts a position on the search path, including a terminal or missing node.
Initializing or copying an array of child pointers is outside this unit.
-/

@[expose] public section
namespace AlgorithmAnalysis.Trie
open Measured

inductive Tree (r : ℕ) (α : Type) where
  | empty
  | node (entry : Option α) (children : Array (Tree r α))

inductive Visit where | node
abbrev Key (r : ℕ) := List (Fin r)
variable {r : ℕ} {α : Type}

def root : Tree r α → Option α
  | .empty => none
  | .node v _ => v

def branches : Tree r α → Vector (Tree r α) r
  | .empty => .replicate r .empty
  | .node _ a => if h : a.size = r then ⟨a,h⟩ else .replicate r .empty

def child (t : Tree r α) (i : Fin r) := (branches t)[i.val]

def link (v : Option α) (a : Vector (Tree r α) r) : Tree r α :=
  .node v a.toArray

@[simp] theorem branches_link (v : Option α) (a : Vector (Tree r α) r) :
    branches (link v a) = a := by simp [branches, link]

@[simp] theorem child_empty (i : Fin r) : child (.empty : Tree r α) i = .empty := by
  simp [child, branches]

def binding (t : Tree r α) : Key r → Option α
  | [] => root t
  | i :: rest => binding (child t i) rest

@[simp] theorem empty_spec (w : Key r) : binding (.empty : Tree r α) w = none := by
  induction w <;> simp_all [binding, root]

def lookup (t : Tree r α) (w : Key r) : Measured Visit (Option α) :=
  match t, w with
  | .empty, _ => tick Visit none
  | .node v _, [] => tick Visit v
  | .node v a, i :: rest =>
    (pay Visit 1).bind fun _ => lookup (child (.node v a) i) rest

theorem lookup_spec (t : Tree r α) (w : Key r) :
    (lookup t w).value = binding t w ∧ (lookup t w).cost ≤ w.length + 1 ∧
    (binding t w ≠ none → (lookup t w).cost = w.length + 1) := by
  induction w generalizing t with
  | nil => cases t <;> simp [lookup, binding, root, tick]
  | cons i w ih =>
    cases t with
    | empty => simp [lookup, tick]
    | node v a =>
      obtain ⟨b,c,e⟩ := ih (child (.node v a) i)
      simp only [lookup, binding, Measured.bind, pay, b, List.length_cons]
      exact ⟨trivial, by omega, fun h => by rw [e h, Nat.add_comm]⟩

/-- Write or clear a binding. Clearing leaves the path available for reuse. -/
def set (t : Tree r α) (w : Key r) (v : Option α) : Measured Visit (Tree r α) :=
  match w with
  | [] => tick Visit (link v (branches t))
  | i :: rest => (set (child t i) rest v).bind fun u =>
    tick Visit (link (root t) ((branches t).set i.val u))

def insert (t : Tree r α) (w : Key r) (v : α) := set t w (some v)
def erase (t : Tree r α) (w : Key r) := set t w none

theorem set_spec (t : Tree r α) (w : Key r) (v : Option α) :
    (set t w v).cost = w.length + 1 ∧
    ∀ q, binding (set t w v).value q = if w = q then v else binding t q := by
  induction w generalizing t with
  | nil =>
    refine ⟨rfl, ?_⟩
    rintro (_ | ⟨i,rest⟩)
    · rfl
    · simp [set, tick, binding, child]
  | cons i w ih =>
    obtain ⟨c,eq⟩ := ih (child t i)
    refine ⟨by simp [set, Measured.bind, tick, c], ?_⟩
    rintro (_ | ⟨j,q⟩)
    · rfl
    · simp only [set, Measured.bind, tick, binding, child, branches_link, Vector.getElem_set]
      by_cases h : i = j
      · subst j
        simpa [child] using eq q
      · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem insert_spec (t : Tree r α) (w : Key r) (v : α) :
    (insert t w v).cost = w.length + 1 ∧
    ∀ q, binding (insert t w v).value q = if w = q then some v else binding t q :=
  set_spec _ _ _

theorem erase_spec (t : Tree r α) (w : Key r) :
    (erase t w).cost = w.length + 1 ∧
    ∀ q, binding (erase t w).value q = if w = q then none else binding t q :=
  set_spec _ _ _

def Longest (t : Tree r α) (w : Key r) : Option (Key r × α) → Prop
  | none => ∀ q, q <+: w → binding t q = none
  | some (q,v) => q <+: w ∧ binding t q = some v ∧
    ∀ u, u <+: w → binding t u ≠ none → u <+: q

def here (v : Option α) : Option (Key r × α) := v.map ([], ·)

def longest (t : Tree r α) (w : Key r) : Measured Visit (Option (Key r × α)) :=
  match t, w with
  | .empty, _ => tick Visit none
  | .node v _, [] => tick Visit (here v)
  | .node v a, i :: rest =>
    (longest (child (.node v a) i) rest).bind fun ans =>
      tick Visit (match ans with
        | none => here v
        | some (q,x) => some (i :: q, x))

private theorem fallback (t : Tree r α) (w : Key r)
    (h : ∀ q, q <+: w → q ≠ [] → binding t q = none) :
    Longest t w (here (root t)) := by
  cases hv : root t with
  | none =>
    intro q hq
    by_cases h₀ : q = []
    · subst q
      exact hv
    exact h q hq h₀
  | some v =>
    refine ⟨List.nil_prefix, hv, ?_⟩
    intro u hu f
    exact List.prefix_nil.mpr (by by_contra c; exact f (h u hu c))

theorem longest_spec (t : Tree r α) (w : Key r) :
    Longest t w (longest t w).value ∧ (longest t w).cost ≤ w.length + 1 := by
  induction w generalizing t with
  | nil =>
    cases t with
    | empty => exact ⟨fun q _ => empty_spec q, Nat.le_refl _⟩
    | node v a => exact ⟨fallback _ _ (by simp), Nat.le_refl _⟩
  | cons i w ih =>
    cases t with
    | empty => exact ⟨fun q _ => empty_spec q, by simp [longest, tick]⟩
    | node v a =>
      obtain ⟨best,bound⟩ := ih (child (.node v a) i)
      simp only [longest, Measured.bind, tick, List.length_cons]
      refine ⟨?_, by omega⟩
      cases e : (longest (child (.node v a) i) w).value with
      | none =>
        rw [e] at best
        apply fallback
        rintro (_ | ⟨j,tail⟩) hq ne
        · exact (ne rfl).elim
        obtain ⟨rfl,pre⟩ := List.cons_prefix_cons.mp hq
        exact best tail pre
      | some ans =>
        obtain ⟨q,x⟩ := ans
        rw [e] at best
        obtain ⟨pre,eq,maximal⟩ := best
        refine ⟨(List.prefix_cons_inj i).mpr pre, eq, ?_⟩
        rintro (_ | ⟨j,tail⟩) hq binds
        · exact List.nil_prefix
        obtain ⟨rfl,h⟩ := List.cons_prefix_cons.mp hq
        exact (List.prefix_cons_inj _).mpr (maximal tail h binds)

/-- UTF-8 keys for applications that start with strings. -/
def bytes (s : String) : Key 256 := s.toUTF8.data.toList.map UInt8.toFin

end AlgorithmAnalysis.Trie
