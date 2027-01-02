module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Nodup
public import Std.Data.HashMap.Lemmas

/-!
# Longest interval without a repeated key

Scan from right to left. Extending a distinct prefix by one position keeps
its right endpoint unless the same key occurs earlier in the window. The
table holds the first occurrence in the suffix, in absolute coordinates.
-/

@[expose] public section
namespace AlgorithmAnalysis.DistinctWindow
open Measured

structure Window where
  start : ℕ
  width : ℕ
  deriving Repr, BEq

variable {α : Type}

def Prefix (xs : List α) (n : ℕ) := n ≤ xs.length ∧ (xs.take n).Nodup

def Fits (xs : List α) (p : Window) :=
  p.start ≤ xs.length ∧ Prefix (xs.drop p.start) p.width

structure Best (xs : List α) (w : Window) : Prop where
  fits : Fits xs w
  longest : ∀ p, Fits xs p → p.width ≤ w.width
  first : ∀ p, Fits xs p → p.width = w.width → w.start ≤ p.start

def choose (n : ℕ) (w : Window) : Window :=
  if w.width ≤ n then ⟨0,n⟩ else ⟨w.start+1,w.width⟩

theorem best_nil : Best ([] : List α) ⟨0,0⟩ := by
  constructor
  · simp [Fits,Prefix]
  · rintro p ⟨_,le,_⟩
    simpa using le
  · exact fun _ _ _ => Nat.zero_le _

private theorem tail_fits {x : α} {xs : List α} {i n : ℕ} :
    Fits (x::xs) ⟨i+1,n⟩ ↔ Fits xs ⟨i,n⟩ := by
  simp [Fits]

theorem Best.extend {x : α} {xs : List α} {w : Window} {n : ℕ} (b : Best xs w)
    (pref : ∀ k, Prefix (x::xs) k ↔ k ≤ n) : Best (x::xs) (choose n w) := by
  have head : Fits (x::xs) ⟨0,n⟩ :=
    ⟨Nat.zero_le _,(pref n).mpr (Nat.le_refl n)⟩
  have other : Fits (x::xs) ⟨w.start+1,w.width⟩ := tail_fits.mpr b.fits
  constructor
  · rw [choose]
    split <;> assumption
  · rintro ⟨i,k⟩ p
    cases i with
    | zero =>
      have := (pref k).mp p.2
      rw [choose]
      split <;> dsimp <;> omega
    | succ i =>
      have h := b.longest ⟨i,k⟩ (tail_fits.mp p)
      dsimp only at h
      rw [choose]
      split <;> dsimp <;> omega
  · rintro ⟨i,k⟩ p eq
    rw [choose] at eq ⊢
    split
    · exact Nat.zero_le _
    next h =>
      rw [ite_eq_right h] at eq
      cases i with
      | zero =>
        have := (pref k).mp p.2
        dsimp only at eq
        omega
      | succ i => exact Nat.succ_le_succ (b.first ⟨i,k⟩ (tail_fits.mp p) eq)

variable [BEq α] [Hashable α]

inductive Operation | lookup | insert

structure State (α : Type) [BEq α] [Hashable α] where
  next : Std.HashMap α ℕ
  width : ℕ
  best : Window

def cap (i n : ℕ) (next : Option ℕ) := min n (next.getD (i+n) - i)

def sweep (i : ℕ) : List α → Measured Operation (State α)
  | [] => .pure ⟨∅,0,⟨0,0⟩⟩
  | x::xs =>
    (sweep (i+1) xs).bind fun t =>
    (tick Operation t.next[x]?).bind fun hit =>
    let w := cap (i+1) t.width hit + 1
    tick Operation ⟨t.next.insert x i,w,choose w t.best⟩

structure Valid (i : ℕ) (xs : List α) (t : State α) : Prop where
  seen : ∀ y n, y ∉ xs.take n ↔ ∀ j, t.next[y]? = some j → i+n ≤ j
  width : ∀ k, Prefix xs k ↔ k ≤ t.width
  best : Best xs t.best

variable {i : ℕ} {xs : List α} {t : State α}

theorem Valid.cap_spec (v : Valid i xs t) (x : α) (k : ℕ) :
    (Prefix xs k ∧ x ∉ xs.take k) ↔ k ≤ cap i t.width t.next[x]? := by
  rw [v.width,v.seen,cap]
  cases e : t.next[x]? with
  | none => simp
  | some j =>
    have le : i ≤ j := (v.seen x 0).mp (by simp) j e
    simp
    omega

theorem Valid.fresh (v : Valid (i+1) xs t) (x : α) (k : ℕ) :
    Prefix (x::xs) k ↔ k ≤ cap (i+1) t.width t.next[x]? + 1 := by
  cases k with
  | zero => simp [Prefix]
  | succ k =>
    rw [Nat.succ_le_succ_iff,← v.cap_spec,Prefix,Prefix,List.length_cons,
      List.take_succ_cons,List.nodup_cons,Nat.succ_le_succ_iff]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩

variable [LawfulBEq α]

theorem Valid.seen_insert (v : Valid (i+1) xs t) (x y : α) (n : ℕ) :
    y ∉ (x::xs).take n ↔ ∀ j, (t.next.insert x i)[y]? = some j → i+n ≤ j := by
  by_cases e : x = y
  · subst y
    cases n <;> simp
  have ne := Ne.symm e
  rw [Std.HashMap.getElem?_insert,ite_eq_right (by simpa using e)]
  cases n with
  | zero =>
    have h := (v.seen y 0).mp (by simp)
    exact ⟨fun _ j m => Nat.le_trans (by omega) (h j m),fun _ => by simp⟩
  | succ n =>
    simp only [List.take_succ_cons,List.mem_cons,ne,false_or,v.seen]
    rw [show i+(n+1) = i+1+n by omega]

theorem sweep_spec (i : ℕ) (xs : List α) :
    Valid i xs (sweep i xs).value ∧ (sweep i xs).cost = 2*xs.length := by
  induction xs generalizing i with
  | nil =>
    exact ⟨⟨by simp [sweep,Measured.pure],by simp [Prefix,sweep,Measured.pure],best_nil⟩,rfl⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := ih (i+1)
    simp only [sweep,Measured.bind,tick,List.length_cons]
    exact ⟨⟨v.seen_insert x,v.fresh x,v.best.extend (v.fresh x)⟩,by omega⟩

def longest (xs : List α) := (sweep 0 xs).map State.best

theorem longest_spec (xs : List α) :
    Best xs (longest xs).value ∧ (longest xs).cost = 2*xs.length :=
  ⟨(sweep_spec 0 xs).1.best,(sweep_spec 0 xs).2⟩

end AlgorithmAnalysis.DistinctWindow
