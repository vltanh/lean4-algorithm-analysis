module
public import AlgorithmAnalysis.DataStructures.Reroot
public import AlgorithmAnalysis.Sequences.Ordering
public import Mathlib.Data.List.Lex

/-!
# Canonical forms of unordered rooted trees

An isomorphism can reorder siblings at any node. Each child signature
has a length prefix, so concatenating sorted signatures is injective.
The final word contains one natural number per edge. The comparison
count charges whole keys and excludes their copying and bit costs.
-/
@[expose] public section
namespace AlgorithmAnalysis.TreeIsomorphism
open Reroot Forest Measured AlgorithmAnalysis.Ordering

inductive Iso : Forest → Forest → Prop
  | nil : Iso nil nil
  | cons {l r l' r'} : Iso l l' → Iso r r' → Iso (cons l r) (cons l' r')
  | swap (u v w) : Iso (cons u (cons v w)) (cons v (cons u w))
  | trans {u v w} : Iso u v → Iso v w → Iso u w

theorem Iso.refl (t : Forest) : Iso t t := by
  induction t with
  | nil => exact .nil
  | cons _ _ l r => exact .cons l r

theorem Iso.symm {u v} (h : Iso u v) : Iso v u := by
  induction h with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | swap => exact .swap _ _ _
  | trans _ _ a b => exact .trans b a

abbrev Word := List ℕ

def pack : List Word → Word
  | [] => []
  | x::xs => x.length :: (x ++ pack xs)

theorem pack_inj : Function.Injective pack := by
  intro u v e
  induction u generalizing v with
  | nil => cases v <;> simp [pack] at *
  | cons x xs ih =>
    cases v with
    | nil => simp [pack] at e
    | cons y ys =>
      obtain ⟨len,eq⟩ := List.cons.inj e
      obtain ⟨rfl,p⟩ := List.append_inj eq len
      rw [ih p]

def normalize (xs : List Word) := pack (mergeSort xs).value

theorem normalize_iff {xs ys : List Word} : normalize xs = normalize ys ↔ xs.Perm ys := by
  obtain ⟨a,c⟩ := (mergeSort_spec xs).2
  obtain ⟨b,d⟩ := (mergeSort_spec ys).2
  constructor
  · intro e
    have eq := pack_inj e
    exact a.symm.trans (eq.symm ▸ b)
  · intro e
    exact congrArg pack (List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      c d (a.trans (e.trans b.symm)))

def words : Forest → List Word
  | nil => []
  | cons l r => normalize (words l) :: words r

theorem Iso.perm {s t} (h : Iso s t) : (words s).Perm (words t) := by
  induction h with
  | nil => exact .refl _
  | cons _ _ l r => rw [words,words,normalize_iff.mpr l]; exact r.cons _
  | swap => exact .swap _ _ _
  | trans _ _ a b => exact a.trans b

private theorem expose {x t} (m : x ∈ words t) :
    ∃ u v, Iso (cons u v) t ∧ normalize (words u) = x := by
  induction t with
  | nil => contradiction
  | cons l r _ ih =>
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨l,r,.refl _,rfl⟩
    obtain ⟨u,w,e,k⟩ := ih v
    exact ⟨u,cons l w,.trans (.swap _ _ _) (.cons (.refl _) e),k⟩

theorem words_iff {s t} : (words s).Perm (words t) ↔ Iso s t := by
  refine ⟨?_,Iso.perm⟩
  intro e
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons => have := e.length_eq; simp [words] at this
  | cons l r hl hr =>
    obtain ⟨u,v,z,f⟩ := expose (e.subset (by rw [words]; exact List.mem_cons_self))
    have q := e.trans z.perm.symm
    rw [words,words,f] at q
    exact .trans (.cons (hl (normalize_iff.mp f.symm)) (hr q.cons_inv)) z

private theorem pack_length (xs : List Word) :
    (pack xs).length = (xs.map fun x => 1+x.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pack,ih]; omega

theorem normalize_length (xs : List Word) :
    (normalize xs).length = (xs.map fun x => 1+x.length).sum := by
  rw [normalize,pack_length]
  exact ((mergeSort_spec xs).2.1.map _).sum_eq

theorem length (t : Forest) : (normalize (words t)).length = size t := by
  rw [normalize_length]
  induction t with
  | nil => rfl
  | cons l r hl hr => simp [words,normalize_length,hl,hr,size]

structure Row where
  siblings : List Word
  emit : List Word → List Word

def classify : Forest → Measured Compare Row
  | nil => .pure ⟨[],id⟩
  | cons l r => (classify l).bind fun a => (mergeSort a.siblings).bind fun block =>
    (classify r).map fun b =>
      let key := pack block
      ⟨key :: b.siblings,fun tail => key :: a.emit (b.emit tail)⟩

def subtrees : Forest → List Forest
  | nil => []
  | cons l r => l :: (subtrees l ++ subtrees r)

theorem classify_spec (t : Forest) (n : ℕ) (lim : size t ≤ n) :
    let z := classify t
    z.value.siblings = words t ∧
    (∀ tail, z.value.emit tail =
      ((subtrees t).map fun l => normalize (words l)) ++ tail) ∧
    (words t).length ≤ size t ∧
    z.cost + (words t).length * Nat.clog 2 n ≤ size t * Nat.clog 2 n := by
  induction t with
  | nil => simp [classify,Measured.pure,words,subtrees,size]
  | cons l r hl hr =>
    rw [size] at lim
    obtain ⟨a,ae,al,ac⟩ := hl (by omega)
    obtain ⟨b,be,bl,bc⟩ := hr (by omega)
    have c := (mergeSort_spec (words l)).1.trans
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (show (words l).length ≤ n by omega)))
    simp only [classify,Measured.bind,Measured.map,a,b,ae,be,words,normalize,subtrees,
      List.map_cons,List.map_append,List.cons_append,List.append_assoc,size,List.length_cons]
    refine ⟨trivial,fun _ => trivial,by omega,?_⟩
    rw [Nat.succ_mul,Nat.add_mul,Nat.add_mul,one_mul]
    omega

def codes (t : Forest) := (classify t).bind fun z =>
  (mergeSort z.siblings).map fun xs => pack xs :: z.emit []

theorem codes_spec (t : Forest) :
    let z := codes t
    z.cost ≤ size t * Nat.clog 2 (size t) ∧
    z.value = (t :: subtrees t).map (fun s => normalize (words s)) := by
  obtain ⟨a,e,l,c⟩ := classify_spec t _ le_rfl
  have b := (mergeSort_spec (words t)).1.trans
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 l))
  simp only [codes,Measured.bind,Measured.map,a,e,normalize,List.map_cons,List.append_nil]
  exact ⟨by omega,trivial⟩

def code (t : Forest) := (codes t).map (fun xs => xs.headD [])

theorem code_spec (t : Forest) :
    (code t).value = normalize (words t) ∧ (code t).value.length = size t ∧
    (code t).cost ≤ size t * Nat.clog 2 (size t) := by
  simpa [code,Measured.map,(codes_spec t).2,length] using (codes_spec t).1

theorem isomorphic (s t : Forest) : (code s).value = (code t).value ↔ Iso s t := by
  rw [(code_spec s).1,(code_spec t).1,normalize_iff,words_iff]

end AlgorithmAnalysis.TreeIsomorphism
