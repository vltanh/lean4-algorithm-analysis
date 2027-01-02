module
public import AlgorithmAnalysis.Advanced.SlabSummary

/-!
# A sparse range tree on compressed cuts

A uniform interval occupies one node at any height. A partial update
pushes the parent's lazy increment into its children, then combines
their summaries. A query reads the sum from before the update.
-/

@[expose] public section
namespace AlgorithmAnalysis.SlabSweep
open Finset Measured

def Axis.stop (a : Axis) (h i : ℕ) := a.cut (i + 2^h)
def Axis.span (a : Axis) (h i : ℕ) := Ico (a.cut i) (a.stop h i)

theorem Axis.stop_succ (a : Axis) (h i : ℕ) :
    a.stop (h+1) i = a.stop h (i+2^h) := by rw [stop,split_index]; rfl

variable {a : Axis} {h i : ℕ} {u v d : ℤ} {f g : ℤ → ℤ}

theorem Axis.ordered (mono : Monotone a.cut) (h i : ℕ) : a.cut i ≤ a.stop h i :=
  mono (Nat.le_add_right _ _)

theorem Axis.subspans (mono : Monotone a.cut) (h i : ℕ) :
    a.span h i ⊆ a.span (h+1) i ∧ a.span h (i+2^h) ⊆ a.span (h+1) i := by
  unfold span
  rw [stop_succ]
  exact ⟨Ico_subset_Ico le_rfl (ordered mono h (i+2^h)),
    Ico_subset_Ico (ordered mono h i) le_rfl⟩

inductive Tree where
  | fill (n : ℤ)
  | branch (s : Summary) (d : ℤ) (l r : Tree)
  deriving Repr

namespace Tree
variable {t l r : Tree}

def read (a : Axis) (h i : ℕ) : Tree → Summary
  | fill n => .uniform (a.cut i) (a.stop h i) n
  | branch s _ _ _ => s

def shift (a : Axis) (h i : ℕ) (v : ℤ) : Tree → Tree
  | fill n => fill (n+v)
  | branch s d l r => branch (s.shift (a.cut i) (a.stop h i) v) (d+v) l r

def push (a : Axis) (h i : ℕ) : Tree → Tree × Tree
  | fill n => (fill n,fill n)
  | branch _ d l r => (shift a h i d l,shift a h (i+2^h) d r)

def join (a : Axis) (h i : ℕ) (l r : Tree) : Tree :=
  branch (Summary.join (a.cut i) (a.stop h i) (a.stop (h+1) i)
    (read a h i l) (read a h (i+2^h) r)) 0 l r

inductive Valid (a : Axis) : ℕ → ℕ → Tree → (ℤ → ℤ) → Prop where
  | fill {h i n f} (constant : ∀ y ∈ a.span h i, f y = n) : Valid a h i (.fill n) f
  | branch {h i l r s d f}
      (stats : Summary.Valid (a.cut i) (a.stop (h+1) i) s f)
      (left : Valid a h i l (fun y => f y - d))
      (right : Valid a h (i+2^h) r (fun y => f y - d)) :
      Valid a (h+1) i (.branch s d l r) f

theorem Valid.info (ht : Valid a h i t f) (mono : Monotone a.cut) :
    Summary.Valid (a.cut i) (a.stop h i) (read a h i t) f := by
  cases ht with
  | fill c =>
    exact (Summary.uniform_valid (Axis.ordered mono h i) _).congr fun y m => (c y m).symm
  | branch stats _ _ => exact stats

theorem Valid.congr (ht : Valid a h i t f) (mono : Monotone a.cut)
    (eq : ∀ y ∈ a.span h i, f y = g y) : Valid a h i t g := by
  induction ht generalizing g with
  | fill c => exact .fill fun y m => (eq y m).symm.trans (c y m)
  | @branch h i _ _ _ _ _ stats _ _ ihl ihr =>
    obtain ⟨left,right⟩ := Axis.subspans mono h i
    refine .branch (stats.congr eq) (ihl ?_) (ihr ?_)
    · intro y m; dsimp only; rw [eq _ (left m)]
    · intro y m; dsimp only; rw [eq _ (right m)]

theorem Valid.shifted (ht : Valid a h i t f) (mono : Monotone a.cut) (v : ℤ) :
    Valid a h i (shift a h i v t) (fun y => f y+v) := by
  cases ht with
  | fill c => exact .fill fun y m => congrArg (·+v) (c y m)
  | branch stats left right =>
    refine .branch (stats.shifted (Axis.ordered mono _ _) v) ?_ ?_
    · simpa only [add_sub_add_right_eq_sub] using left
    · simpa only [add_sub_add_right_eq_sub] using right

theorem Valid.pushed (ht : Valid a (h+1) i t f) (mono : Monotone a.cut) :
    Valid a h i (push a h i t).1 f ∧ Valid a h (i+2^h) (push a h i t).2 f := by
  cases ht with
  | fill c =>
    obtain ⟨left,right⟩ := Axis.subspans mono h i
    exact ⟨.fill (fun y m => c _ (left m)),.fill fun y m => c _ (right m)⟩
  | @branch _ _ _ _ _ d _ _ left right =>
    constructor
    · simpa only [push,sub_add_cancel] using left.shifted mono d
    · simpa only [push,sub_add_cancel] using right.shifted mono d

theorem joined (left : Valid a h i l f) (right : Valid a h (i+2^h) r f)
    (mono : Monotone a.cut) : Valid a (h+1) i (join a h i l r) f := by
  apply Valid.branch
  · rw [Axis.stop_succ]
    exact (left.info mono).joined (right.info mono) (Axis.ordered mono h i)
      (Axis.ordered mono h (i+2^h))
  · simpa only [sub_zero] using left
  · simpa only [sub_zero] using right

inductive Split | node

def full (a : Axis) (h i : ℕ) (d : ℤ) (t : Tree) : Tree × ℤ :=
  (shift a h i d t, (read a h i t).total)

/-- Add `d` on `[u,v)` and return the old range sum. -/
def run (a : Axis) (u v d : ℤ) : ℕ → ℕ → Tree → Measured Split (Tree × ℤ)
  | 0,i,t =>
    if u ≤ a.cut i ∧ a.stop 0 i ≤ v then .pure (full a 0 i d t)
    else .pure (t,0)
  | h+1,i,t =>
    if v ≤ a.cut i ∨ a.stop (h+1) i ≤ u then .pure (t,0)
    else if u ≤ a.cut i ∧ a.stop (h+1) i ≤ v then .pure (full a (h+1) i d t)
    else
      let children := push a h i t
      (run a u v d h i children.1).bind fun p =>
        (run a u v d h (i+2^h) children.2).bind fun q =>
          tick Split (join a h i p.1 q.1,p.2+q.2)

def edit (u v d : ℤ) (f : ℤ → ℤ) (y : ℤ) :=
  if u ≤ y ∧ y < v then f y + d else f y

def selected (u v : ℤ) (f : ℤ → ℤ) (y : ℤ) :=
  if u ≤ y ∧ y < v then f y else 0

def Correct (a : Axis) (h i : ℕ) (u v d : ℤ) (f : ℤ → ℤ) (z : Tree × ℤ) : Prop :=
  Valid a h i z.1 (edit u v d f) ∧ z.2 = ∑ y ∈ a.span h i, selected u v f y

theorem Valid.full_correct (ht : Valid a h i t f) (mono : Monotone a.cut)
    (whole : u ≤ a.cut i ∧ a.stop h i ≤ v) (d : ℤ) :
    Correct a h i u v d f (full a h i d t) := by
  have hit : ∀ y ∈ a.span h i, u ≤ y ∧ y < v := by
    intro y my
    rw [Axis.span,mem_Ico] at my
    omega
  constructor
  · exact (ht.shifted mono d).congr mono fun y my => (ite_eq_left (hit y my)).symm
  · exact (ht.info mono).total.trans (sum_congr rfl fun y my => (ite_eq_left (hit y my)).symm)

theorem Valid.empty_correct (ht : Valid a h i t f) (mono : Monotone a.cut)
    (miss : ∀ y ∈ a.span h i, ¬ (u ≤ y ∧ y < v)) (d : ℤ) :
    Correct a h i u v d f (t,0) := by
  exact ⟨ht.congr mono (fun y my => (ite_eq_right (miss y my)).symm),
    (sum_eq_zero fun y my => ite_eq_right (miss y my)).symm⟩

theorem Valid.correct (ht : Valid a h i t f) (mono : Monotone a.cut)
    (lo : a.has u) (hi : a.has v) (d : ℤ) :
    Correct a h i u v d f (run a u v d h i t).value := by
  induction h generalizing i t with
  | zero =>
    rw [run]
    split
    next hit => exact ht.full_correct mono hit d
    next miss =>
      apply ht.empty_correct mono _ d
      intro y my hit
      simp only [Axis.span,Axis.stop,pow_zero] at my miss
      exact miss (elementary mono lo hi my hit)
  | succ h ih =>
    rw [run]
    split
    next miss =>
      apply ht.empty_correct mono _ d
      intro y my
      rw [Axis.span,mem_Ico] at my
      omega
    split
    next hit => exact ht.full_correct mono hit d
    obtain ⟨l,r⟩ := ht.pushed mono
    obtain ⟨vl,sl⟩ := ih l
    obtain ⟨vr,sr⟩ := ih r
    simp only [Measured.bind,tick_value,Correct,sl,sr,Axis.span,Axis.stop_succ]
    exact ⟨joined vl vr mono, sum_split _ (Axis.ordered mono h i) (Axis.ordered mono h (i+2^h))⟩

/-- An interior endpoint accounts for at most one split at each level. -/
def inside (l r k : ℤ) : ℕ := if l < k ∧ k < r then 1 else 0

theorem inside_split {l m r : ℤ} (lm : l ≤ m) (mr : m ≤ r) (k : ℤ) :
    inside l m k + inside m r k ≤ inside l r k := by
  unfold inside
  split_ifs <;> omega

def ends (a : Axis) (h i : ℕ) (u v : ℤ) :=
  inside (a.cut i) (a.stop h i) u + inside (a.cut i) (a.stop h i) v

theorem ends_split (mono : Monotone a.cut) (h i : ℕ) (u v : ℤ) :
    ends a h i u v + ends a h (i+2^h) u v ≤ ends a (h+1) i u v := by
  have l := Axis.ordered mono h i
  have r := Axis.ordered mono h (i+2^h)
  have p := inside_split l r u
  have q := inside_split l r v
  unfold ends
  rw [Axis.stop_succ]
  change inside (a.cut i) (a.stop h i) u + inside (a.cut i) (a.stop h i) v +
    (inside (a.stop h i) _ u + inside (a.stop h i) _ v) ≤ _
  omega

theorem split_budget (mono : Monotone a.cut) (h i : ℕ) (t : Tree) (u v d : ℤ) :
    (run a u v d h i t).cost ≤ h * ends a h i u v := by
  induction h generalizing i t with
  | zero => rw [run]; split <;> exact Nat.zero_le _
  | succ h ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    have pay : 1 ≤ ends a (h+1) i u v := by unfold ends inside; split_ifs <;> omega
    have left := ih i (push a h i t).1
    have right := ih (i+2^h) (push a h i t).2
    have split := Nat.mul_le_mul_left h (ends_split mono h i u v)
    rw [Nat.mul_add] at split
    simp only [Measured.bind,tick_cost,Nat.succ_mul]
    omega

theorem run_cost (mono : Monotone a.cut) (h i : ℕ) (t : Tree) (u v d : ℤ) :
    (run a u v d h i t).cost ≤ 2*h := by
  refine (split_budget mono h i t u v d).trans ?_
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_right
  unfold ends inside
  split_ifs <;> decide

end Tree
end AlgorithmAnalysis.SlabSweep
