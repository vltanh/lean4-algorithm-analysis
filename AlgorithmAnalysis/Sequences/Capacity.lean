module
public import AlgorithmAnalysis.Core.Parametric

/-!
# Minimum largest block sum
Packing proceeds from right to left. A feasible transcript may close a
block early. The greedy state minimizes the block count, breaking ties by
the smallest unfinished load. The empty input uses zero blocks.
-/
@[expose] public section
namespace AlgorithmAnalysis.Capacity
open Measured

inductive Packs (cap : ℕ) : List ℕ → ℕ → ℕ → Prop
  | empty : Packs cap [] 0 0
  | new {x xs b s} (p : Packs cap xs b s) (fits : x ≤ cap) :
      Packs cap (x::xs) (b+1) x
  | join {x xs b s} (p : Packs cap xs b s) (live : 0 < b) (fits : x+s ≤ cap) :
      Packs cap (x::xs) b (x+s)

def Feasible (xs : List ℕ) (k cap : ℕ) := ∃ b s, Packs cap xs b s ∧ b ≤ k

def put (cap x b s : ℕ) : ℕ × ℕ :=
  if 0 < b ∧ x+s ≤ cap then (b,x+s) else (b+1,x)

inductive Item | inspect

def pack (cap : ℕ) : List ℕ → Measured Item (Option (ℕ × ℕ))
  | [] => .pure (some (0,0))
  | x::xs => (pack cap xs).bind fun p =>
      tick Item (if x ≤ cap then p.map (fun z => put cap x z.1 z.2) else none)

theorem exact_cost (cap : ℕ) (xs : List ℕ) : (pack cap xs).cost = xs.length := by
  induction xs <;> simp [pack,Measured.pure,Measured.bind,tick, *]

theorem witness (cap : ℕ) (xs : List ℕ) {b s : ℕ}
    (eq : (pack cap xs).value = some (b,s)) : Packs cap xs b s := by
  induction xs generalizing b s with
  | nil =>
    simp [pack,Measured.pure] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .empty
  | cons x xs ih =>
    simp only [pack,Measured.bind,tick] at eq
    split at eq
    next h =>
      cases e : (pack cap xs).value with
      | none => simp [e] at eq
      | some z =>
        obtain ⟨u,v⟩ := z
        have p := ih e
        simp only [e,Option.map_some,put] at eq
        split at eq
        next hs =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
          exact .join p hs.1 hs.2
        next =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
          exact .new p h
    next => contradiction

theorem optimal {cap b s : ℕ} {xs : List ℕ} (p : Packs cap xs b s) :
    ∃ u v, (pack cap xs).value = some (u,v) ∧ (u < b ∨ u = b ∧ v ≤ s) := by
  induction p with
  | empty => exact ⟨0,0,rfl,by omega⟩
  | @new x xs b s _ fit ih =>
    obtain ⟨u,v,eq,dom⟩ := ih
    simp only [pack,Measured.bind,tick,ite_eq_left fit,eq,Option.map_some,put]
    split <;> exact ⟨_,_,rfl,by omega⟩
  | @join x xs b s _ live fit ih =>
    obtain ⟨u,v,eq,dom⟩ := ih
    simp only [pack,Measured.bind,tick,ite_eq_left (show x ≤ cap by omega),eq,Option.map_some,put]
    split <;> exact ⟨_,_,rfl,by omega⟩

def test (xs : List ℕ) (k cap : ℕ) : Measured Item Bool :=
  (pack cap xs).map fun z => z.any (fun p => decide (p.1 ≤ k))

theorem test_spec (xs : List ℕ) (k cap : ℕ) :
    (test xs k cap).value = true ↔ Feasible xs k cap := by
  simp only [test,Measured.map]
  constructor
  · intro h
    cases e : (pack cap xs).value with
    | none => simp [e] at h
    | some z =>
      obtain ⟨b,s⟩ := z
      exact ⟨b,s,witness _ _ e,by simpa [e] using h⟩
  · rintro ⟨b,s,p,h⟩
    obtain ⟨u,v,e,dom⟩ := optimal p
    simp [e]
    omega

theorem wider {a b : ℕ} (ab : a ≤ b) {xs : List ℕ} {k s : ℕ}
    (p : Packs a xs k s) : Packs b xs k s := by
  induction p with
  | empty => exact .empty
  | new _ fit ih => exact .new ih (fit.trans ab)
  | join _ live fit ih => exact .join ih live (fit.trans ab)

theorem one (x : ℕ) (xs : List ℕ) :
    Packs (x::xs).sum (x::xs) 1 (x::xs).sum := by
  induction xs generalizing x with
  | nil => exact .new .empty (by simp)
  | cons y ys ih =>
    rw [List.sum_cons]
    exact .join (wider (Nat.le_add_left _ _) (ih y)) (by decide) le_rfl

def minimize (xs : List ℕ) (k : ℕ) := Boundary.priced (test xs k) 0 xs.sum

theorem minimum_spec (xs : List ℕ) {k : ℕ} (pos : 0 < k) :
    let z := minimize xs k
    (∀ cap, Feasible xs k cap ↔ z.value ≤ cap) ∧
    z.cost .calls ≤ Nat.clog 2 (xs.sum+1) ∧
    z.cost .work ≤ z.cost .calls * xs.length := by
  apply Boundary.minimum _ (Feasible xs k) (test_spec xs k)
  · rintro a b h ⟨m,s,p,le⟩
    exact ⟨_,_,wider h p,le⟩
  · cases xs with
    | nil => exact ⟨_,_,.empty,by omega⟩
    | cons x xs => exact ⟨_,_,one x xs,pos⟩
  · intro i _
    exact (exact_cost i xs).le

theorem inspection_count (xs : List ℕ) (k : ℕ) :
    (minimize xs k).cost .work = (minimize xs k).cost .calls * xs.length :=
  Boundary.exact_work (test xs k) _ (fun i => exact_cost i xs) _ _

/-- Any larger feasible number of blocks is realized by cuts between items. -/
theorem refine_count {cap b s : ℕ} {xs : List ℕ} (p : Packs cap xs b s) (k : ℕ)
    (lo : b ≤ k) (hi : k ≤ xs.length) : ∃ t, Packs cap xs k t := by
  induction p generalizing k with
  | empty => have : k=0 := by simpa using hi
             subst k; exact ⟨0,.empty⟩
  | @new x xs b s u ok ih =>
    rw [List.length_cons] at hi
    obtain ⟨t,h⟩ := ih (k-1) (by omega) (by omega)
    rw [show k=k-1+1 by omega]
    exact ⟨x,.new h ok⟩
  | @join x xs b s u live ok ih =>
    by_cases eq : b=k
    · subst k; exact ⟨_,.join u live ok⟩
    rw [List.length_cons] at hi
    obtain ⟨t,h⟩ := ih (k-1) (by omega) (by omega)
    rw [show k=k-1+1 by omega]
    exact ⟨x,.new h (by omega)⟩

theorem exactly (xs : List ℕ) {k : ℕ} (pos : 0 < k) (hi : k ≤ xs.length) (cap : ℕ) :
    (∃ t, Packs cap xs k t) ↔ (minimize xs k).value ≤ cap := by
  rw [← (minimum_spec xs pos).1 cap]
  constructor
  · rintro ⟨t,p⟩
    exact ⟨k,t,p,le_rfl⟩
  · rintro ⟨b,s,p,h⟩
    exact refine_count p k h hi

end AlgorithmAnalysis.Capacity
