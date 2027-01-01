module
public import AlgorithmAnalysis.Advanced.Hirschberg
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! A Four Russians method with t-by-one strips. The input word
contains the vertical letters, their score differences, a horizontal
letter and the incoming horizontal difference. -/
@[expose] public section
namespace AlgorithmAnalysis.Strip
open Hirschberg
variable {α : Type}
abbrev Stream (α : Type) := List (α × Bool)

def sum (s : Stream α) := (s.map fun u => u.2.toNat).sum
def letters (s : Stream α) := (s.map Prod.fst).reverse
def blank (s : List α) := s.map fun x => (x,false)

def Edge : List α → List α → ℕ → Stream α → Prop
  | x,y,k,[] => Best x y k
  | x,y,k,(a,u)::s => Best x y k ∧ Edge (a::x) y (k+u.toNat) s

variable {x y : List α} {k : ℕ} {s : Stream α}
theorem front (h : Edge x y k s) : Best x y k := by
  cases s with
  | nil => exact h
  | cons p s => exact h.1

theorem back (h : Edge x y k s) : Best (letters s++x) y (k+sum s) := by
  induction s generalizing x k with
  | nil => simpa [sum,letters] using front h
  | cons p s ih =>
    rcases p with ⟨a,u⟩
    simpa [letters,sum,Nat.add_assoc] using ih h.2

theorem zero (x : List α) : Best x [] 0 :=
  ⟨⟨[],⟨List.nil_sublist _,.refl _⟩,rfl⟩,fun _ e => e.2.length_le⟩

theorem flip (h : Best x y k) : Best y x k :=
  ⟨let ⟨w,m,e⟩ := h.1; ⟨w,⟨m.2,m.1⟩,e⟩,fun w m => h.2 w ⟨m.2,m.1⟩⟩

theorem start (x u : List α) : Edge x [] 0 (blank u) := by
  induction u generalizing x with
  | nil => exact zero x
  | cons a u ih => exact ⟨zero x,ih (a::x)⟩

variable [DecidableEq α]

def tile : Stream α → α → Bool → Stream α × Bool
  | [],_,v => ([],v)
  | (a,u)::us,b,v =>
    let hit := u || v || decide (a=b)
    let t := tile us b (hit && !u)
    ((a,hit && !v)::t.1,t.2)

theorem tile_spec (h : Edge x y k s) (b : α) (v : Bool) (r : Best x (b::y) (k+v.toNat)) :
    let t := tile s b v
    Edge x (b::y) (k+v.toNat) t.1 ∧ letters t.1 = letters s ∧
      Best (letters s++x) (b::y) (k+sum s+t.2.toNat) := by
  induction s generalizing x k v with
  | nil => simpa [tile,letters,sum,Edge] using r
  | cons p s ih =>
    rcases p with ⟨a,u⟩
    let hit := u || v || decide (a=b)
    have eq :
        rule.combine a b (k+v.toNat) (k+u.toNat) k =
          k+u.toNat+(hit && !u).toNat ∧
        k+v.toNat+(hit && !v).toNat = k+u.toNat+(hit && !u).toNat := by
      cases u <;> cases v <;> by_cases d : a=b <;> simp [hit,rule,d]
    have g := cell _ _ _ _ _ _ _ r (front h.2) h.1
    rw [eq.1] at g
    obtain ⟨e,l,w⟩ := ih h.2 (hit && !u) g
    refine ⟨⟨r,?_⟩,?_,?_⟩
    · rw [← eq.2] at e
      exact e
    · simpa [tile,letters,hit] using congrArg (fun z => z++[a]) l
    · simpa [tile,letters,sum,hit,Nat.add_assoc] using w

/-- One table consultation per horizontal letter. -/
def pass (f : Stream α → α → Bool → Stream α × Bool) :
    Stream α → Stream α → Stream α × ℕ
  | _,[] => ([],0)
  | s,(b,v)::row =>
    let t := f s b v
    let z := pass f t.1 row
    ((b,t.2)::z.1,z.2+1)

def Lookup (t : ℕ) (f : Stream α → α → Bool → Stream α × Bool) :=
  ∀ u : Stream α, u.length ≤ t → ∀ b v, f u b v = tile u b v

variable {t : ℕ} {f : Stream α → α → Bool → Stream α × Bool}

theorem pass_spec (a : Lookup t f) (h : Edge x y k s) (l : s.length ≤ t)
    (row : Stream α) (e : Edge y x k row) :
    let z := pass f s row
    Edge y (letters s++x) (k+sum s) z.1 ∧ letters z.1 = letters row ∧ z.2 = row.length := by
  induction row generalizing y k s with
  | nil => exact ⟨flip (back h),rfl,rfl⟩
  | cons p row ih =>
    rcases p with ⟨b,v⟩
    obtain ⟨g,u,w⟩ := tile_spec h b v (flip (front e.2))
    have len : (tile s b v).1.length ≤ t := by
      have d := congrArg List.length u
      simpa [letters] using (show (letters (tile s b v).1).length ≤ t from
        d.trans_le (by simpa [letters] using l))
    have d : k+v.toNat+sum (tile s b v).1 = k+sum s+(tile s b v).2.toNat := by
      have p := back g
      rw [u] at p
      obtain ⟨l,r⟩ := p
      obtain ⟨m,q⟩ := w
      obtain ⟨i,j,b₁⟩ := l
      obtain ⟨o,c,b₂⟩ := m
      exact le_antisymm (b₁ ▸ q i j) (b₂ ▸ r o c)
    obtain ⟨i,j,c⟩ := ih g len e.2
    rw [u,d] at i
    rw [pass,a s l]
    exact ⟨⟨flip (back h),i⟩,by simpa [letters] using congrArg (fun z => z++[b]) j,
      by simp [c]⟩

def blocks (f : Stream α → α → Bool → Stream α × Bool) (t : ℕ) :
    ℕ → List α → Stream α → ℕ × ℕ
  | 0,_,row => (sum row,0)
  | k+1,u,row =>
    let a := pass f (blank (u.take t)) row
    let z := blocks f t k (u.drop t) a.1
    (z.1,a.2+z.2)

theorem blocks_spec (a : Lookup t f) (k : ℕ) (u : List α) (l : u.length ≤ k*t)
    (e : Edge [] x 0 s) :
    let z := blocks f t k u s
    Best (u.reverse++x) (letters s) z.1 ∧ z.2=k*s.length := by
  induction k generalizing u s x with
  | zero =>
    have h : u=[] := List.length_eq_zero_iff.mp (by simpa using l)
    simpa [h,blocks] using flip (back e)
  | succ k ih =>
    obtain ⟨v,h,c⟩ := pass_spec a (start x (u.take t)) (by simp [blank]) s e
    have b (u : List α) : sum (blank u) = 0 := by
      induction u <;> simp_all only [blank,sum,List.map_cons,List.map_nil,List.sum_nil,
        List.sum_cons,Bool.toNat_false,Nat.zero_add]
    rw [b,Nat.zero_add] at v
    rw [Nat.succ_mul] at l
    obtain ⟨r,d⟩ := ih (u.drop t) (by rw [List.length_drop]; omega) v
    rw [h,←List.append_assoc,show (u.drop t).reverse ++ letters (blank (u.take t)) =
      u.reverse from by simp [letters,blank,Function.comp_def,← List.reverse_append]] at r
    have eq := congrArg List.length h
    simp [letters] at eq
    rw [blocks]
    exact ⟨r,by dsimp only; rw [c,d,eq,Nat.succ_mul,Nat.add_comm]⟩

def count (m t : ℕ) := (m+t-1)/t
def lcs (f : Stream α → α → Bool → Stream α × Bool) (t : ℕ) (x y : List α) :=
  blocks f t (count x.length t) x (blank y)

theorem exact (a : Lookup t f) (p : 0 < t) (x y : List α) :
    Best x y (lcs f t x y).1 ∧ (lcs f t x y).2 = count x.length t*y.length := by
  have z : x.length ≤ count x.length t*t := by
    have u := Nat.mod_lt (x.length+t-1) p
    have b := Nat.mod_add_div (x.length+t-1) t
    rw [count,Nat.mul_comm]
    omega
  obtain ⟨v,c⟩ := blocks_spec a _ x z (start [] y)
  simp only [List.append_nil] at v
  exact ⟨rev (by simpa [lcs,letters,blank,Function.comp_def] using v),by simpa [lcs,blank] using c⟩

section Pack
variable [Fintype α]
def radix (α : Type) [Fintype α] := Fintype.card (α × Bool)+1

variable (code : (α × Bool) ≃ Fin (Fintype.card (α × Bool)))

def pack : Stream α → ℕ
  | [] => 0
  | a::u => ((code a).val + 1) + radix α * pack u

def unpack : ℕ → ℕ → Stream α
  | 0,_ => []
  | k+1,i =>
    let digit := i % radix α
    if digit = 0 then []
    else if h : digit-1 < Fintype.card (α × Bool) then
      code.symm ⟨digit-1,h⟩ :: unpack k (i/radix α)
    else []

omit [DecidableEq α] in
theorem bounded (u : Stream α) : pack code u < radix α ^ u.length := by
  induction u with
  | nil => simp [pack]
  | cons a u ih =>
    rw [pack,List.length_cons,pow_succ']
    have r : (code a).val+1 < radix α := Nat.succ_lt_succ (code a).isLt
    have d := Nat.mul_le_mul_left (radix α) ih
    rw [Nat.mul_succ] at d
    omega

omit [DecidableEq α] in
theorem inverse (u : Stream α) (k : ℕ) (h : u.length ≤ k) :
    unpack code k (pack code u) = u := by
  induction u generalizing k with
  | nil => cases k <;> simp [pack,unpack]
  | cons a u ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have r : (code a).val+1 < radix α := Nat.succ_lt_succ (code a).isLt
      have pos : 0 < radix α := Nat.zero_lt_succ _
      simp [pack,unpack,Nat.add_mul_div_left _ _ pos,Nat.mod_eq_of_lt r,
        Nat.div_eq_of_lt r, ih k (by simpa using h)]
      simpa using (code a).isLt

omit [DecidableEq α] in
theorem size (k i : ℕ) : (unpack code k i).length ≤ k := by
  induction k generalizing i with
  | zero => simp [unpack]
  | succ k ih =>
    rw [unpack]
    dsimp only
    split <;> [simp; split <;> simp [ih]]

def generate (t i : ℕ) : ℕ × Bool :=
  match unpack code (t+1) i with
  | [] => (0,false)
  | (b,v)::s =>
    let z := tile s b v
    (pack code z.1,z.2)

def volume (α : Type) [Fintype α] (t : ℕ) := radix α ^ (t+1)

def make (t : ℕ) : Vector (ℕ × Bool) (volume α t) :=
  Vector.ofFn fun i => generate code t i.val

def lookupWord (t : ℕ) (buf : Vector (ℕ × Bool) (volume α t)) (s : Stream α) (b : α) (v : Bool) :=
  let i := pack code ((b,v)::s)
  if l : i < volume α t then
    let z := buf[i]
    (unpack code t z.1,z.2)
  else ([],false)

def consult (t : ℕ) := lookupWord code t (make code t)

theorem table_ok (t : ℕ) : Lookup t (consult code t) := by
  intro u l b v
  have d : pack code ((b,v)::u) < volume α t :=
    (bounded code _).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.succ_le_succ l))
  have r : (tile u b v).1.length ≤ t := by
    suffices (tile u b v).1.length = u.length by omega
    clear l d
    induction u generalizing v with
    | nil => rfl
    | cons a u ih => rcases a with ⟨a,y⟩; simp [tile,ih]
  simp [consult,lookupWord,d,make,generate,inverse code ((b,v)::u) (t+1) (Nat.succ_le_succ l),
    inverse code _ _ r]

def work (t i : ℕ) := ((unpack code (t+1) i).length - 1)
def setup (t : ℕ) := ∑ i ∈ Finset.range (volume α t), work code t i

omit [DecidableEq α] in
theorem build (t : ℕ) : setup code t ≤ volume α t*t := by
  have z := Finset.sum_le_sum (s:=Finset.range (volume α t))
    (fun i _ => show work code t i ≤ t from by
      have := size code (t+1) i
      unfold work
      omega)
  simpa [setup] using z
end Pack

theorem square (t : ℕ) : t*t ≤ 2^(t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases show t=0 ∨ t=1 ∨ t=2 ∨ 3 ≤ t by omega with rfl|rfl|rfl|h
    · decide
    · decide
    · decide
    rw [pow_succ]
    nlinarith

variable [Fintype α]

theorem fast (code : (α × Bool) ≃ Fin (Fintype.card (α × Bool)))
    (x y : List α) (n : ℕ) (u : x.length ≤ n) (v : y.length ≤ n)
    (b : 2 ≤ radix α) (h : 2 ≤ Nat.log (radix α) n) :
    let t := Nat.log (radix α) n - 1
    let z := lcs (consult code t) t x y
    Best x y z.1 ∧ volume α t ≤ n ∧ t*(setup code t + z.2) ≤ 3*n*n := by
  let j := Nat.log (radix α) n - 1
  have p : 0 < j := by unfold j; omega
  have w : volume α j ≤ n := by
    have e : n ≠ 0 := fun r => by simp [r] at h
    rw [volume,show j+1=Nat.log (radix α) n by unfold j; omega]
    exact Nat.pow_log_le_self _ e
  have a := (square j).trans ((Nat.pow_le_pow_left b (j+1)).trans w)
  have l : j ≤ n := by nlinarith
  have d : j*count x.length j ≤ 2*n := by
    have q := Nat.div_mul_le_self (x.length+j-1) j
    rw [Nat.mul_comm,count]; omega
  obtain ⟨g,c⟩ := exact (table_ok code j) p x y
  refine ⟨g,w,?_⟩
  change j*(setup code j + (lcs (consult code j) j x y).2) ≤ _
  rw [c,mul_add,← mul_assoc]
  have r : j*setup code j ≤ n*n := calc
    _ ≤ j*(n*j) := Nat.mul_le_mul_left _ ((build code j).trans (Nat.mul_le_mul_right _ w))
    _ = n*(j*j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a
  exact (Nat.add_le_add r (Nat.mul_le_mul d v)).trans_eq (by ring)

end AlgorithmAnalysis.Strip
