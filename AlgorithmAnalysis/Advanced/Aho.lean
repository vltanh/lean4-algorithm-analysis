module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Aho--Corasick on trie state identifiers. Lists specify their
spellings. Trie child probes, cached state fields and output cons
cells are unit operations. Outputs share their failure-list tails. -/
namespace AlgorithmAnalysis.Aho
open List
variable {α : Type} [DecidableEq α] (P : List (List α))

def nodes := insert [] (P.flatMap List.inits).toFinset

theorem node (v : List α) : v ∈ nodes P ↔ v=[] ∨ ∃ p ∈ P, v <+: p := by
  simp [nodes,List.mem_inits]

theorem parent {v : List α} {a : α} (h : v++[a] ∈ nodes P) : v ∈ nodes P := by
  obtain ⟨p,m,u⟩ := (node P _).mp h |>.resolve_left (by simp)
  exact (node P _).mpr (.inr ⟨p,m,(prefix_append _ _).trans u⟩)

theorem trie_size : (nodes P).card ≤ 1 + (P.map List.length).sum := by
  induction P with
  | nil => simp [nodes]
  | cons p ps ih =>
    have h : nodes (p::ps) = nodes ps ∪ p.inits.tail.toFinset := by
      ext x
      have e : p.inits = []::p.inits.tail := by cases p <;> simp [List.inits]
      unfold nodes
      rw [List.flatMap_cons,e]
      simp only [Finset.mem_insert,mem_toFinset,
        List.mem_append,mem_cons,Finset.mem_union]
      tauto
    rw [h,List.map_cons,List.sum_cons]
    have a := Finset.card_union_le (nodes ps) p.inits.tail.toFinset
    have b := List.toFinset_card_le (l:=p.inits.tail)
    simp only [List.length_tail,List.length_inits] at b
    omega

def state : List α → List α
  | [] => []
  | a::v => if a::v ∈ nodes P then a::v else state v

theorem best (v : List α) : state P v ∈ nodes P ∧ state P v <:+ v ∧
    ∀ u ∈ nodes P, u <:+ v → u <:+ state P v := by
  induction v with
  | nil => simp [state,nodes]
  | cons a v ih =>
    rw [state]
    split
    · next e => exact ⟨e,suffix_refl _,fun _ _ h => h⟩
    · next e =>
      refine ⟨ih.1,ih.2.1.trans (suffix_cons _ _),fun u m l => ih.2.2 _ m ?_⟩
      exact (suffix_cons_iff.mp l).resolve_left fun h => e (h ▸ m)

theorem present {v : List α} (h : v ∈ nodes P) : state P v = v := by
  cases v <;> simp [state,h]

def fail (v : List α) := state P v.tail
def jump (v : List α) (a : α) := state P (v++[a])

theorem shorter {v : List α} (e : v ≠ []) : (fail P v).length < v.length := by
  have h := (best P v.tail).2.1.length_le
  rw [length_tail] at h
  unfold fail
  have := length_pos_iff.mpr e
  omega

theorem transition (v : List α) (a : α) : jump P (state P v) a = state P (v++[a]) := by
  have left : state P v ++ [a] <:+ v ++ [a] := suffix_append_self_iff.mpr (best P v).2.1
  have e := best P (v++[a])
  have h := best P (state P v++[a])
  have u : state P (v++[a]) <:+ state P v ++ [a] := by
    rcases suffix_concat_iff.mp e.2.1 with t|⟨p,t,b⟩
    · rw [t]; exact nil_suffix
    have m := parent P (t ▸ e.1 : p++[a] ∈ nodes P)
    rw [t]
    exact suffix_append_self_iff.mpr ((best P v).2.2 _ m b)
  exact (e.2.2 _ h.1 (h.2.1.trans left)).eq_of_length_le (h.2.2 _ e.1 u).length_le

theorem build_fail (v : List α) (a : α) :
    fail P (v++[a]) = if v=[] then [] else jump P (fail P v) a := by
  cases v with
  | nil => rfl
  | cons x xs => simpa [fail] using (transition P xs a).symm

theorem build_jump (v : List α) (a : α) :
    jump P v a = if v++[a] ∈ nodes P then v++[a]
      else if v=[] then [] else jump P (fail P v) a := by
  rw [← build_fail]
  cases v <;> simp [jump,fail,state]

def outputs (v : List α) : List (List α) :=
  let tail := if _e : v=[] then [] else outputs (fail P v)
  if v ∈ P then v::tail else tail
termination_by v.length
decreasing_by exact shorter P _e

theorem reports (v : List α) (m : v ∈ nodes P) :
    (outputs P v).Nodup ∧ ∀ p, p ∈ outputs P v ↔ p ∈ P ∧ p <:+ v := by
  rw [outputs]
  by_cases e : v=[]
  · subst v
    simp only [dite_true]
    split <;> simp_all; grind
  rw [dite_eq_right e]
  obtain ⟨u,h⟩ := reports (fail P v) (best P _).1
  have t (p) : p ∈ P ∧ p <:+ v ↔ (p=v ∧ v∈P) ∨ p ∈ outputs P (fail P v) := by
    rw [h]
    constructor
    · rintro ⟨q,r⟩
      by_cases d : p=v
      · subst p; exact .inl ⟨rfl,q⟩
      have b : p <:+ v.tail := by
        cases v with
        | nil => contradiction
        | cons a l => exact (suffix_cons_iff.mp r).resolve_left d
      exact .inr ⟨q,(best P v.tail).2.2 p ((node P p).mpr (.inr ⟨p,q,prefix_refl _⟩)) b⟩
    · rintro (⟨rfl,z⟩|⟨q,r⟩)
      · exact ⟨z,suffix_refl _⟩
      exact ⟨q,r.trans ((best P v.tail).2.1.trans (tail_suffix _))⟩
  have no : v ∉ outputs P (fail P v) := fun d =>
    (not_le.mpr (shorter P e)) ((h v).mp d).2.length_le
  dsimp only
  split
  · next w => exact ⟨nodup_cons.mpr ⟨no,u⟩,fun p => by rw [mem_cons,t]; simp [w]⟩
  · next w => exact ⟨u,fun p => by rw [t]; simp [w]⟩
termination_by v.length
decreasing_by exact shorter P e

structure Entry (α : Type) where
  back : List α
  step : α → List α
  out : List (List α)

def spec (v : List α) : Entry α := ⟨fail P v, jump P v, outputs P v⟩

def fill (t : List α → Entry α) (v : List α) : Entry α :=
  let b := if h : v=[] then [] else
    if v.dropLast=[] then [] else (t (t v.dropLast).back).step (v.getLast h)
  let s := fun a => if v++[a] ∈ nodes P then v++[a]
    else if v=[] then [] else (t b).step a
  let tail := if v=[] then [] else (t b).out
  ⟨b,s,if v∈P then v::tail else tail⟩

theorem row (t : List α → Entry α) (v : List α) (m : v ∈ nodes P)
    (h : ∀ w ∈ nodes P, w.length < v.length → t w = spec P w) :
    fill P t v = spec P v := by
  have b : (if e : v=[] then [] else
      if v.dropLast=[] then [] else (t (t v.dropLast).back).step (v.getLast e)) =
      fail P v := by
    split
    · next e => subst v; rfl
    next e =>
      have a := List.dropLast_append_getLast e
      have j := parent P (a.symm ▸ m : v.dropLast ++ [v.getLast e] ∈ nodes P)
      have l : v.dropLast.length < v.length := by
        have := length_pos_iff.mpr e
        rw [length_dropLast]
        omega
      rw [h _ j l]
      change (if v.dropLast=[] then [] else (t (fail P v.dropLast)).step _) = _
      rw [h (fail P v.dropLast) (best P v.dropLast.tail).1 (lt_of_le_of_lt ((best P v.dropLast.tail).2.1.length_le.trans
        (by simp)) l)]
      exact (build_fail P v.dropLast (v.getLast e)).symm.trans (congrArg (fail P) a)
  unfold fill
  rw [b]
  dsimp only [spec]
  congr 1
  · funext a
    rw [build_jump]
    by_cases e : v=[]
    · simp [e]
    simp [h (fail P v) (best P v.tail).1 (shorter P e),e,spec]
  · rw [outputs]
    by_cases e : v=[]
    · simp [e]
    simp [h (fail P v) (best P v.tail).1 (shorter P e),e,spec]

/-- Snapshot after filling buckets of depths strictly below d. -/
def table : ℕ → List α → Entry α
  | 0, _ => ⟨[],fun _ => [],[]⟩
  | d+1, v => if v.length=d then fill P (table d) v else table d v

theorem built (d : ℕ) (v : List α) (m : v ∈ nodes P) (l : v.length < d) :
    table P d v = spec P v := by
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    rw [table]
    split
    · exact row P _ v m (fun w u r => ih w u (by omega))
    · exact ih v m (by omega)

def writes (σ : ℕ) := ∑ _v ∈ nodes P, (σ+2)
theorem setup (σ : ℕ) :
    writes P σ ≤ (1+(P.map List.length).sum)*(σ+2) := by
  simpa [writes] using Nat.mul_le_mul_right (σ+2) (trie_size P)

/-- A sparse alternative to the dense transition table. -/
def go (v : List α) (a : α) : List α × ℕ :=
  if v++[a] ∈ nodes P then (v++[a],1)
  else if _e : v=[] then ([],1)
  else let r := go (fail P v) a
       (r.1,r.2+1)
termination_by v.length
decreasing_by exact shorter P _e

theorem cost (v : List α) (a : α) :
    (go P v a).1 = jump P v a ∧
    (go P v a).2 + (go P v a).1.length ≤ v.length+2 := by
  rw [go,build_jump]
  split
  · simp; omega
  · split
    · simp
    next e =>
      obtain ⟨h,l⟩ := cost (fail P v) a
      have := shorter P e
      exact ⟨h,by dsimp; omega⟩
termination_by v.length
decreasing_by exact shorter P (by assumption)

def scan (v : List α) : List α → List (List (List α)) × ℕ
  | [] => ([outputs P v],0)
  | a::xs =>
    let r := go P v a
    let s := scan r.1 xs
    (outputs P v::s.1,r.2+s.2)

theorem probes (v xs : List α) : (scan P v xs).2 ≤ 2*xs.length + v.length := by
  induction xs generalizing v with
  | nil => simp [scan]
  | cons a xs ih =>
    simp only [scan,length_cons]
    have := (cost P v a).2
    specialize ih (go P v a).1
    omega

theorem positions (pre xs : List α) (i : ℕ) (l : i ≤ xs.length) :
    (scan P (state P pre) xs).1[i]? = some (outputs P (state P (pre++xs.take i))) := by
  induction xs generalizing pre i with
  | nil => simp [scan,show i=0 by simpa using l]
  | cons a xs ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      simp only [scan,getElem?_cons_succ,(cost P (state P pre) a).1,transition]
      simpa using ih (pre++[a]) i (by simpa using l)

theorem search (xs : List α) (i : ℕ) (l : i ≤ xs.length) :
    ∃ row, (scan P [] xs).1[i]? = some row ∧ row.Nodup ∧
      ∀ p, p ∈ row ↔ p ∈ P ∧ p <:+ xs.take i := by
  have e := best P (xs.take i)
  obtain ⟨n,h⟩ := reports P _ e.1
  refine ⟨outputs P (state P (xs.take i)),by simpa [state] using positions P [] xs i l,n,fun p => ?_⟩
  rw [h]
  exact and_congr_right fun m => ⟨fun a => a.trans e.2.1,
    e.2.2 p ((node P p).mpr (.inr ⟨p,m,prefix_refl _⟩))⟩

def work (xs : List α) := (scan P [] xs).2 + xs.length+1 +
  ((scan P [] xs).1.map List.length).sum

theorem linear (xs : List α) :
    work P xs ≤ 3*xs.length+1+((scan P [] xs).1.map List.length).sum := by
  have h := probes P [] xs
  simp only [length_nil] at h
  unfold work
  omega

end AlgorithmAnalysis.Aho
