module
public import AlgorithmAnalysis.DataStructures.RangeIndex

/-!
# Dynamic palindrome queries with exact positional codes

Each segment stores a power of the alphabet size and the codes in both
directions. The codes are natural numbers. The cost counts products of
segment summaries, whose bit lengths can grow with the segment.
-/
@[expose] public section
namespace AlgorithmAnalysis.PalindromeIndex

structure Block where
  place : ℕ
  forward : ℕ
  backward : ℕ
  deriving Repr

def join (x y : Block) : Block :=
  ⟨x.place*y.place, x.forward*y.place+y.forward, y.backward*x.place+x.backward⟩

instance : Monoid Block where
  mul := join
  one := ⟨1,0,0⟩
  one_mul := by
    intro x
    change join ⟨1,0,0⟩ x = x
    simp [join]
  mul_one := by
    intro x
    change join x ⟨1,0,0⟩ = x
    simp [join]
  mul_assoc := by
    intro x y z
    change join (join x y) z = join x (join y z)
    simp [join,Nat.mul_assoc,Nat.add_mul,Nat.add_assoc]
    rw [Nat.mul_comm x.place y.place]

variable {b : ℕ}

def leaf (x : Fin b) : Block := ⟨b,x,x⟩

def block (w : List (Fin b)) := (w.map leaf).prod

theorem reverse_code (w : List (Fin b)) : (block w.reverse).forward = (block w).backward := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold block at *
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,List.map_cons,List.prod_cons]
    change ((w.reverse.map leaf).prod).forward*b+x.val = ((w.map leaf).prod).backward*b+x.val
    rw [ih]

theorem injective : ∀ u v : List (Fin b), u.length = v.length →
    (block u).backward = (block v).backward → u = v := by
  intro u
  induction u with
  | nil => intro v h _; simpa using h.symm
  | cons x u ih =>
    rintro (_ | ⟨y,v⟩) len h
    · simp at len
    change (block u).backward*b+x.val = (block v).backward*b+y.val at h
    have eq := congrArg (· % b) h
    rw [Nat.mul_comm _ b,Nat.mul_comm (block v).backward b,Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] at eq
    have pos := Nat.zero_lt_of_lt x.isLt
    have tail := Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel (eq ▸ h :
      (block u).backward*b+y.val = (block v).backward*b+y.val))
    rw [Fin.ext eq,ih v (by simpa using len) tail]

theorem symmetric (w : List (Fin b)) :
    (block w).forward = (block w).backward ↔ w = w.reverse := by
  rw [← reverse_code w]
  constructor
  · intro eq
    have e : (block w.reverse).backward = (block w).backward := by
      rw [← reverse_code,List.reverse_reverse,eq,reverse_code]
    exact (injective _ _ (by simp) e).symm
  · exact fun e => congrArg (fun s => (block s).forward) e

def build (w : List (Fin b)) := RangeIndex.build (w.map leaf)

def query (t : RangeIndex Block) (i j : ℕ) :=
  (t.query i j).map fun x => decide (x.forward = x.backward)

def replace (t : RangeIndex Block) (i : ℕ) (x : Fin b) := t.set i (leaf x)

theorem build_spec (w : List (Fin b)) :
    (build w).value.Represents (w.map leaf) ∧
    (build w).cost = 2 ^ Nat.clog 2 w.length - 1 := by
  simpa [build] using RangeIndex.build_spec (w.map leaf)

variable {t : RangeIndex Block} {w : List (Fin b)}

theorem query_spec (ok : t.Represents (w.map leaf)) (i j : ℕ) :
    let u := (w.take j).drop i
    ((query t i j).value = true ↔ u = u.reverse) ∧
    (query t i j).cost ≤ 2 * Nat.clog 2 w.length - 1 := by
  obtain ⟨eq,cost⟩ := RangeIndex.read_map ok i j
  refine ⟨?_,cost⟩
  simp only [query,Measured.map,eq,decide_eq_true_eq]
  exact symmetric _

theorem replace_spec (ok : t.Represents (w.map leaf)) (i : ℕ) (x : Fin b) :
    (replace t i x).value.Represents ((w.set i x).map leaf) ∧
    (replace t i x).cost = if i < w.length then Nat.clog 2 w.length else 0 :=
  RangeIndex.update_map ok i x

end AlgorithmAnalysis.PalindromeIndex
