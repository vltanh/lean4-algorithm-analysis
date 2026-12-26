module
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Choose

@[expose] public section
/-! Two buckets suffice for a stack, a FIFO and binary-length shortest paths.
The second bucket is stored in reverse. Stale entries cost one pop each. -/
namespace AlgorithmAnalysis.Bucket
open Finset
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → List (Fin n)
abbrev Labels (n : ℕ) := Vector (Option ℕ) n
structure Net (n : ℕ) where
  zero : Row n
  one : Row n

variable (G : Net n) (S : List (Fin n))
def degree (x : Fin n) := (G.zero x).length + (G.one x).length
def arcs := ((List.finRange n).map (degree G)).sum

inductive Walk : Fin n → ℕ → Prop
  | root {x} : x ∈ S → Walk x 0
  | zero {x y k} : Walk x k → y ∈ G.zero x → Walk y k
  | one {x y k} : Walk x k → y ∈ G.one x → Walk y (k+1)

def loop : ℕ → ℕ → Labels n → List (Fin n) → List (Fin n) → Labels n × ℕ
  | 0, _, d, _, _ => (d, 0)
  | t+1, k, d, [], b =>
    if b.isEmpty then (d, t+1) else loop t (k+1) d b.reverse []
  | t+1, k, d, x::a, b =>
    if (d[x]'x.isLt).isSome then loop t k d a b
    else loop t k (d.set x (some k) x.isLt) (G.zero x ++ a) ((G.one x).reverse ++ b)

def run := loop G (2 * (S.length + arcs G)) 0 (Vector.replicate n none) S []

def offer (k : ℕ) (d : Labels n) (a b : List (Fin n)) (x : Fin n) (j : ℕ) :=
  (∃ i ≤ j, d[x] = some i) ∨ (x ∈ a ∧ k ≤ j) ∨ (x ∈ b ∧ k+1 ≤ j)

structure Inv (k : ℕ) (d : Labels n) (a b : List (Fin n)) : Prop where
  sound : ∀ (x : Fin n) i, d[x] = some i → Walk G S x i
  low : ∀ (x : Fin n) i, d[x] = some i → i ≤ k
  now : ∀ x ∈ a, Walk G S x k
  later : ∀ x ∈ b, Walk G S x (k+1)
  root : ∀ x ∈ S, offer k d a b x 0
  zero : ∀ (x : Fin n) i, d[x] = some i → ∀ y ∈ G.zero x, offer k d a b y i
  one : ∀ (x : Fin n) i, d[x] = some i → ∀ y ∈ G.one x, offer k d a b y (i+1)

variable {G S} {k : ℕ} {d : Labels n} {a b : List (Fin n)} {x : Fin n}

theorem set_at (x y : Fin n) (d : Labels n) (k : ℕ) :
    (d.set x (some k))[y] = if x = y then some k else d[y] := by
  simp [Vector.getElem_set, Fin.ext_iff]

def rest (G : Net n) (d : Labels n) := ∑ x, if d[x] = none then degree G x else 0

theorem spend (h : d[x] = none) :
    rest G (d.set x (some k)) + degree G x = rest G d := by
  unfold rest
  rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (fun z => if d[z] = none then degree G z else 0) (mem_univ x)]
  simp only [set_at,ite_true,reduceCtorEq,ite_false,h,add_zero]
  congr 1
  exact sum_congr rfl fun y hy => by simp [(ne_of_mem_erase hy).symm]

theorem Inv.shift (I : Inv G S k d [] b) : Inv G S (k+1) d b.reverse [] := by
  have m : ∀ y i, offer k d [] b y i → offer (k+1) d b.reverse [] y i := by
    simp [offer]
  exact ⟨I.sound,fun y i h => Nat.le_succ_of_le (I.low y i h),
    fun y h => I.later y (List.mem_reverse.mp h),by simp,
    fun y h => m _ _ (I.root y h),fun y i h z e => m _ _ (I.zero y i h z e),
    fun y i h z e => m _ _ (I.one y i h z e)⟩

theorem Inv.stale (I : Inv G S k d (x::a) b) (H : d[x].isSome = true) :
    Inv G S k d a b := by
  have m : ∀ y i, offer k d (x::a) b y i → offer k d a b y i := by
    rintro y i (e|⟨h,t⟩|e)
    · exact .inl e
    · rcases List.mem_cons.mp h with rfl|h
      · obtain ⟨j,r⟩ := Option.isSome_iff_exists.mp H
        exact .inl ⟨j,(I.low _ _ r).trans t,r⟩
      · exact .inr (.inl ⟨h,t⟩)
    · exact .inr (.inr e)
  exact ⟨I.sound,I.low,fun y h => I.now _ (List.mem_cons_of_mem _ h),I.later,
    fun y h => m _ _ (I.root y h),fun y i h z e => m _ _ (I.zero y i h z e),
    fun y i h z e => m _ _ (I.one y i h z e)⟩

theorem Inv.fresh (I : Inv G S k d (x::a) b) (H : d[x] = none) :
    Inv G S k (d.set x (some k)) (G.zero x ++ a) ((G.one x).reverse ++ b) := by
  have w := I.now x (by simp)
  have m : ∀ y i, offer k d (x::a) b y i →
      offer k (d.set x (some k)) (G.zero x ++ a) ((G.one x).reverse ++ b) y i := by
    rintro y i (⟨j,t,e⟩|⟨h,t⟩|⟨h,t⟩)
    · have ne : x ≠ y := by rintro rfl; simp [H] at e
      exact .inl ⟨j,t,by rw [set_at,ite_eq_right ne,e]⟩
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inl ⟨k,t,by simp⟩
      · exact .inr (.inl ⟨List.mem_append_right _ h,t⟩)
    · exact .inr (.inr ⟨List.mem_append_right _ h,t⟩)
  have dich (y i) (h : (d.set x (some k))[y] = some i) :
      (x = y ∧ k = i) ∨ d[y] = some i := by
    rw [set_at] at h
    split at h
    next e => exact .inl ⟨e,Option.some.inj h⟩
    next => exact .inr h
  constructor
  · intro y i h
    rcases dich _ _ h with ⟨rfl,rfl⟩|e
    · exact w
    · exact I.sound _ _ e
  · intro y i h
    rcases dich _ _ h with ⟨rfl,rfl⟩|e
    · exact le_rfl
    · exact I.low _ _ e
  · intro y h
    rcases List.mem_append.mp h with e|e
    · exact w.zero e
    · exact I.now _ (List.mem_cons_of_mem _ e)
  · intro y h
    rcases List.mem_append.mp h with e|e
    · exact w.one (List.mem_reverse.mp e)
    · exact I.later _ e
  · exact fun y h => m _ _ (I.root y h)
  · intro y i h z e
    rcases dich _ _ h with ⟨rfl,rfl⟩|p
    · exact .inr (.inl ⟨List.mem_append_left _ e,le_rfl⟩)
    · exact m _ _ (I.zero _ _ p z e)
  · intro y i h z e
    rcases dich _ _ h with ⟨rfl,rfl⟩|p
    · exact .inr (.inr ⟨List.mem_append_left _ (List.mem_reverse.mpr e),le_rfl⟩)
    · exact m _ _ (I.one _ _ p z e)

def Exact (G : Net n) (S : List (Fin n)) (d : Labels n) :=
  (∀ (x : Fin n) i, (d[x]'x.isLt) = some i → Walk G S x i) ∧
  (∀ x i, Walk G S x i → ∃ j ≤ i, (d[x]'x.isLt) = some j)

theorem Inv.done (I : Inv G S k d [] []) : Exact G S d := by
  refine ⟨I.sound,?_⟩
  intro x i w
  induction w with
  | root h => simpa [offer] using I.root _ h
  | zero _ e ih =>
    obtain ⟨j,t,h⟩ := ih
    have v := I.zero _ _ h _ e
    simp [offer] at v
    obtain ⟨l,r,p⟩ := v
    exact ⟨l,r.trans t,p⟩
  | one _ e ih =>
    obtain ⟨j,t,h⟩ := ih
    have p := I.one _ _ h _ e
    simp [offer] at p
    obtain ⟨l,r,q⟩ := p
    exact ⟨l,by omega,q⟩

def credits (G : Net n) (d : Labels n) (a b : List (Fin n)) :=
  2 * (a.length + b.length + rest G d) - a.length

theorem finish {t} (I : Inv G S k d a b) (B : credits G d a b ≤ t) :
    Exact G S (loop G t k d a b).1 := by
  induction t generalizing k d a b with
  | zero =>
    unfold credits at B
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    have : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    exact I.done
  | succ t ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact I.done
      | cons y b =>
        simp only [loop,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
        apply ih I.shift
        simp [credits] at B ⊢
        omega
    | cons x a =>
      rw [loop]
      split
      next h =>
        apply ih (I.stale h)
        simp [credits] at B ⊢
        omega
      next h =>
        have hh : d[x] = none := by simpa using h
        apply ih (I.fresh hh)
        have eq := spend (G := G) (k := k) hh
        simp [degree,credits] at B eq ⊢
        omega

theorem verified (G : Net n) (S : List (Fin n)) : Exact G S (run G S).1 := by
  apply finish
  · constructor <;> try simp [offer]
    · exact fun _ h => .root h
  · have eq : arcs G = ∑ x, degree G x := by
      rw [arcs,← List.sum_toFinset _ (List.nodup_finRange n)]
      congr 1
      ext; simp
    simp [credits,rest,eq]

def dfs (g : Row n) (S : List (Fin n)) := run ⟨g,fun _ => []⟩ S
def bfs (g : Row n) (S : List (Fin n)) := run ⟨fun _ => [],g⟩ S
end AlgorithmAnalysis.Bucket

namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ}

inductive Path (a : Row n) (s : Fin n) : Fin n → Prop
  | root : Path a s s
  | step {x y} : Path a s x → y ∈ a x → Path a s y

def reach (a : Row n) (s t : Fin n) := ((dfs a [s]).1[t]'t.isLt).isSome

theorem reach_iff (a : Row n) (s t : Fin n) : reach a s t ↔ Path a s t := by
  rw [reach,Option.isSome_iff_exists]
  let G : Net n := ⟨a,fun _ => []⟩
  have H := verified G [s]
  constructor
  · rintro ⟨i,e⟩
    have u := H.1 t i e
    clear e
    induction u with
    | root h => rw [List.mem_singleton.mp h]; exact .root
    | zero _ e ih => exact .step ih e
    | one _ e => simp [G] at e
  · intro p
    have w : Walk G [s] t 0 := by
      induction p with
      | root => exact .root (by simp)
      | step _ e ih => exact .zero ih e
    obtain ⟨i,_,e⟩ := H.2 _ _ w
    exact ⟨_,e⟩

end AlgorithmAnalysis.Search
