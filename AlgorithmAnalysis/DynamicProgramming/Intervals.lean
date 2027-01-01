module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Dynamic programming on intervals

A row holds answers for every prefix of a suffix, including the empty
prefix. Prepending a symbol produces a row from left to right. A cell for
`a :: middle ++ [b]` reads the intervals without `b`, without `a` and
without either endpoint. The charge counts calls to the combination rule.
-/

@[expose] public section
namespace AlgorithmAnalysis.Intervals
open Measured
variable {α β : Type}
inductive Cell where | combine

structure Rule (α β : Type) where
  empty : β
  single : α → β
  combine : α → α → β → β → β → β

variable (r : Rule α β) (P : List α → β → Prop)

def extend (a : α) (left : β) : List α → List β → Measured Cell (List β)
  | b :: xs, inner :: right :: rest =>
    (tick Cell (r.combine a b left right inner)).bind fun next =>
      (extend a next xs (right :: rest)).map (left :: ·)
  | _, _ => Measured.pure [left]

def table : List α → Measured Cell (List β)
  | [] => Measured.pure [r.empty]
  | a :: xs => (table xs).bind fun below =>
    (extend r a (r.single a) xs below).map (r.empty :: ·)

def solve (xs : List α) : Measured Cell β :=
  (table r xs).map (fun row => row.getLastD r.empty)

inductive Line : List α → List α → List β → Prop
  | last {base z} (valid : P base z) : Line base [] [z]
  | next {base x xs z zs} (valid : P base z) (tail : Line (base ++ [x]) xs zs) :
      Line base (x :: xs) (z :: zs)

structure Local : Prop where
  empty : P [] r.empty
  single : ∀ a, P [a] (r.single a)
  combine : ∀ a b mid l d e, P (a :: mid) l → P (mid ++ [b]) d → P mid e →
    P (a :: (mid ++ [b])) (r.combine a b l d e)

variable {r P}

theorem Line.answer {base xs : List α} {zs : List β} (ok : Line P base xs zs) (fallback : β) :
    P (base ++ xs) (zs.getLastD fallback) := by
  induction ok generalizing fallback with
  | last h => simpa using h
  | next h tail ih =>
    rw [List.getLastD_cons]
    simpa only [List.append_assoc, List.singleton_append] using ih _

theorem Local.extend_spec (ok : Local r P) (a : α) {mid xs : List α} {zs : List β}
    (below : Line P mid xs zs) {l : β} (left : P (a :: mid) l) :
    (extend r a l xs zs).cost = xs.length ∧
    Line P (a :: mid) xs (extend r a l xs zs).value := by
  induction below generalizing l with
  | last => exact ⟨rfl,.last left⟩
  | @next mid b xs e ds inner tail ih =>
    have head : ∃ d rest, ds = d :: rest ∧ P (mid ++ [b]) d := by
      cases tail with
      | last h => exact ⟨_,_,rfl,h⟩
      | next h => exact ⟨_,_,rfl,h⟩
    obtain ⟨d,rest,rfl,valid⟩ := head
    obtain ⟨cost,line⟩ := ih (ok.combine a b mid _ _ _ left valid inner)
    refine ⟨?_,.next left line⟩
    simp [extend, tick, Measured.bind, Measured.map, cost, Nat.add_comm]

theorem Local.table_spec (ok : Local r P) (xs : List α) :
    (table r xs).cost = xs.length.choose 2 ∧ Line P [] xs (table r xs).value := by
  induction xs with
  | nil => exact ⟨rfl, .last ok.empty⟩
  | cons x xs ih =>
    obtain ⟨cost,line⟩ := ok.extend_spec x ih.2 (ok.single x)
    refine ⟨?_, .next ok.empty line⟩
    simp [table, Measured.bind, Measured.map, ih.1, cost, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_comm]

theorem Local.solve_spec (ok : Local r P) (xs : List α) :
    (solve r xs).cost = xs.length.choose 2 ∧ P xs (solve r xs).value := by
  obtain ⟨c,line⟩ := ok.table_spec xs
  exact ⟨c,line.answer _⟩

end AlgorithmAnalysis.Intervals
