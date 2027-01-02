module
public import AlgorithmAnalysis.DataStructures.Subtree
public import Std.Data.HashSet.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Log

/-!
# Distinct subtree colors by merging smaller sets into larger ones

Each merge enumerates the smaller hash set. A transfer is one insertion,
including a collision with a key already present. The analysis charges
the smaller of the two vertex counts, so overlapping colors require no
assumption about how quickly the set of distinct keys grows.
-/
@[expose] public section
namespace AlgorithmAnalysis.SmallToLarge
open Std (HashSet)
open Reroot Forest Measured Finset
variable {α : Type} [DecidableEq α] [Hashable α]
inductive Work | insertion

def Represents (s : HashSet α) (u : Finset α) :=
  (∀ x, x ∈ s ↔ x ∈ u) ∧ s.size = u.card

variable {s t : HashSet α} {u v : Finset α}

theorem Represents.insert (h : Represents s u) (x : α) : Represents (s.insert x) (Insert.insert x u) := by
  obtain ⟨m,c⟩ := h
  refine ⟨fun y => by rw [HashSet.mem_insert,beq_iff_eq,m,mem_insert,eq_comm],?_⟩
  rw [HashSet.size_insert,c]
  by_cases hy : x ∈ u
  · rw [ite_eq_left ((m _).mpr hy),insert_eq_of_mem hy]
  · rw [ite_eq_right ((m _).not.mpr hy),card_insert_of_notMem hy]

def transfer (s : HashSet α) : List α → Measured Work (HashSet α)
  | [] => .pure s
  | x::xs => (tick Work (s.insert x)).bind fun t => transfer t xs

theorem transfer_spec (h : Represents s u) (xs : List α) :
    Represents (transfer s xs).value (u ∪ xs.toFinset) ∧ (transfer s xs).cost = xs.length := by
  induction xs generalizing s u with
  | nil => simpa [transfer,Measured.pure]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (h.insert x)
    simp only [transfer,tick,Measured.bind,b,List.length_cons,List.toFinset_cons,
      Nat.add_comm 1 xs.length]
    exact ⟨by simpa [insert_union,union_insert] using a,trivial⟩

def merge (s t : HashSet α) :=
  if s.size ≤ t.size then transfer t s.toList else transfer s t.toList

theorem merge_spec (a : Represents s u) (b : Represents t v) :
    Represents (merge s t).value (u ∪ v) ∧ (merge s t).cost = min u.card v.card := by
  have setEq {s : HashSet α} {u : Finset α} (a : Represents s u) : s.toList.toFinset = u :=
    Finset.ext fun x => by simp [HashSet.mem_toList,a.1]
  rw [merge,a.2,b.2]
  split
  · rename_i h
    simpa [setEq a,union_comm v u,HashSet.length_toList,a.2,min_eq_left h] using
      transfer_spec b s.toList
  · rename_i h
    simpa [setEq b,HashSet.length_toList,b.2,min_eq_right (le_of_not_ge h)] using
      transfer_spec a t.toList

/-- Vertex mass times its binary logarithm pays for all transfers. -/
def allowance (n : ℕ) := n * Nat.log 2 n

private theorem combine_left (a b : ℕ) (ab : a ≤ b) :
    allowance a + allowance b + a ≤ allowance (a+b) := by
  by_cases zero : a = 0
  · simp [zero,allowance]
  have l := Nat.log_mono_right (b:=2) (show a*2 ≤ a+b by omega)
  rw [Nat.log_mul_base (by decide) zero] at l
  have x := Nat.mul_le_mul_left a l
  have y := Nat.mul_le_mul_left b (Nat.log_mono_right (b:=2) (show b ≤ a+b by omega))
  unfold allowance
  rw [Nat.add_mul]
  rw [Nat.mul_succ] at x
  omega

theorem combine (a b : ℕ) :
    allowance a + allowance b + min a b ≤ allowance (a+b) := by
  rcases le_total a b with e|e
  · rw [min_eq_left e]; exact combine_left _ _ e
  · rw [min_eq_right e,Nat.add_comm a b,Nat.add_comm (allowance a)]; exact combine_left _ _ e

structure Result (α : Type) [DecidableEq α] [Hashable α] where
  next : ℕ
  bag : HashSet α
  emit : List ℕ → List ℕ

variable (color : ℕ → α)

def collect : Forest → ℕ → Measured Work (Result α)
  | nil,i => .pure ⟨i,∅,id⟩
  | Forest.cons l r,i =>
    (collect l (i+1)).bind fun a =>
    (tick Work (a.bag.insert (color i))).bind fun left =>
    (collect r a.next).bind fun b =>
    (merge left b.bag).map fun z =>
      ⟨b.next,z,fun tail => left.size :: a.emit (b.emit tail)⟩

def palette (i k : ℕ) := (Ico i (i+k)).image color

omit [Hashable α] in
theorem palette_join (i l r : ℕ) :
    palette color i (1+l+r) =
      insert (color i) (palette color (i+1) l) ∪ palette color (i+1+l) r := by
  ext y
  simp only [palette,mem_image,mem_union,mem_insert,mem_Ico]
  constructor
  · rintro ⟨j,h,rfl⟩
    by_cases e : j = i
    · exact .inl (.inl (by rw [e]))
    by_cases f : j < i+1+l
    · exact .inl (.inr ⟨j,by omega,rfl⟩)
    · exact .inr ⟨j,by omega,rfl⟩
  · rintro ((e|⟨j,h,rfl⟩)|⟨j,h,rfl⟩)
    · exact ⟨i,by omega,e.symm⟩
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨j,by omega,rfl⟩

omit [Hashable α] in
theorem palette_one (i l : ℕ) :
    palette color i (1+l) = insert (color i) (palette color (i+1) l) := by
  simpa [show palette color (i+1+l) 0 = ∅ by simp [palette]] using palette_join color i l 0

def totals : Forest → ℕ → List ℕ
  | nil,_ => []
  | Forest.cons l r,i => (palette color i (1+size l)).card ::
    (totals l (i+1) ++ totals r (i+1+size l))

omit [Hashable α] in
theorem totals_spec (t : Forest) (i : ℕ) :
    totals color t i = ((emitIntervals (cache t) i []).value.map
      fun e => ((Ico e.1.toNat e.2.toNat).image color).card) := by
  suffices ∀ (out : List (ℤ × ℤ)), (emitIntervals (cache t) i out).value.map
      (fun e => ((Ico e.1.toNat e.2.toNat).image color).card) = totals color t i ++
      out.map (fun e => ((Ico e.1.toNat e.2.toNat).image color).card) by
    simpa using (this []).symm
  induction t generalizing i with
  | nil => intro out; rfl
  | cons l r hl hr =>
    intro out
    have e : n l = size l := by rw [size_eq]; rfl
    have eq := hl (i+1)
    have eq' := hr (i+1+size l)
    simp only [Nat.cast_add,Nat.cast_one] at eq eq'
    simp only [totals,emitIntervals,cache,e,Measured.bind,tick,List.map_cons,← add_assoc,
      eq,eq',List.cons_append,List.append_assoc,palette]
    simp only [← Int.natCast_add,← Int.natCast_one,Int.toNat_natCast]

theorem collect_spec (t : Forest) (i : ℕ) :
    let z := collect color t i
    z.value.next = i + size t ∧ Represents z.value.bag (palette color i (size t)) ∧
    z.cost ≤ size t + allowance (size t) ∧
    ∀ tail, z.value.emit tail = totals color t i ++ tail := by
  induction t generalizing i with
  | nil => simp [collect,Measured.pure,size,Represents,palette,totals]
  | cons l r hl hr =>
    obtain ⟨nl,pl,cl,el⟩ := hl (i+1)
    obtain ⟨nr,pr,cr,er⟩ := hr (i+1+size l)
    have rep : Represents ((collect color l (i+1)).value.bag.insert (color i))
        (palette color i (1+size l)) := (palette_one color i (size l)).symm ▸ pl.insert (color i)
    obtain ⟨u,c⟩ := merge_spec rep pr
    simp only [collect,Measured.bind,Measured.map,tick,nl,nr,size,c,rep.2,el,er,
      totals,List.cons_append,List.append_assoc]
    refine ⟨by omega,?_,?_,fun _ => trivial⟩
    · rwa [palette_join,← palette_one]
    · have lim (x y : ℕ) : (palette color x y).card ≤ y :=
        card_image_le.trans (by simp)
      have used := min_le_min (lim i (1+size l)) (lim (i+1+size l) (size r))
      have gain := combine (1+size l) (size r)
      have mono : allowance (size l) ≤ allowance (1+size l) :=
        Nat.mul_le_mul (by omega) (Nat.log_mono_right (by omega))
      omega

def solve (t : Forest) := (collect color t 0).map (fun z => z.emit [])

theorem solve_spec (t : Forest) :
    let z := solve color t
    z.value = (intervals t).value.map (fun e => ((Ico e.1.toNat e.2.toNat).image color).card) ∧
    z.cost ≤ size t + size t * Nat.log 2 (size t) := by
  obtain ⟨_,_,c,v⟩ := collect_spec color t 0
  exact ⟨by simp [solve,Measured.map,v,totals_spec,intervals,down_spec,Measured.bind],c⟩

end AlgorithmAnalysis.SmallToLarge
