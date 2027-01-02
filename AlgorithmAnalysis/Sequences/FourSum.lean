module
public import AlgorithmAnalysis.Sequences.TwoPointers
public import Std.Data.HashMap.Lemmas

/-!
# Four-sum by disjoint pairs

At position `k` the table contains pairs ending strictly before `k`.
Look up complements of each pair starting at `k`, then insert the pairs
ending there. Equal sums can overwrite each other because every stored
pair lies strictly to the left of both queried positions.
-/

@[expose] public section
namespace AlgorithmAnalysis.FourSum
open Measured TwoPointers

inductive Operation | lookup | insert
abbrev Table := Std.HashMap ℤ (ℕ × ℕ)
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def key (a : Array ℤ) (i j : ℕ) := a[i]?.getD 0 + a[j]?.getD 0

def Solution (a : Array ℤ) (g : ℤ) (q : Quad) :=
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < a.size ∧
    key a q.1 q.2.1 + key a q.2.2.1 q.2.2.2 = g

def Sound (a : Array ℤ) (k : ℕ) (m : Table) :=
  ∀ s p, m[s]? = some p → p.1 < p.2 ∧ p.2 < k ∧ key a p.1 p.2 = s

structure Holds (a : Array ℤ) (k : ℕ) (m : Table) : Prop where
  sound : Sound a k m
  full : ∀ i j, i < j → j < k → ∃ p, m[key a i j]? = some p

variable {a : Array ℤ} {k : ℕ} {m : Table}

theorem empty (a : Array ℤ) : Holds a 0 ∅ := by
  constructor
  · simp [Sound]
  · intro i j _ less
    omega

def insertPairs (a : Array ℤ) (k : ℕ) (m : Table) :
    List ℕ → Measured Operation Table
  | [] => .pure m
  | i::is =>
    (insertPairs a k m is).bind fun t =>
    tick Operation (t.insert (key a i k) (i,k))

theorem Holds.extend (v : Holds a k m) {is : List ℕ} (bound : ∀ i ∈ is, i < k) :
    let z := insertPairs a k m is
    Sound a (k+1) z.value ∧
    (∀ i j, i < j → (j < k ∨ j = k ∧ i ∈ is) → ∃ p, z.value[key a i j]? = some p) ∧
    z.cost = is.length := by
  induction is with
  | nil =>
    refine ⟨fun s p e => ?_,fun i j lt h => ?_,rfl⟩
    · obtain ⟨l,r,eq⟩ := v.sound s p e
      exact ⟨l,by omega,eq⟩
    · exact v.full i j lt (by simpa using h)
  | cons x is ih =>
    obtain ⟨sound,full,cost⟩ := ih fun i hi => bound i (.tail _ hi)
    simp only [insertPairs,Measured.bind,tick,cost,List.length_cons]
    refine ⟨fun s p e => ?_,fun i j lt h => ?_,trivial⟩
    · rw [Std.HashMap.getElem?_insert] at e
      split at e
      next eq =>
        obtain rfl := Option.some.inj e
        exact ⟨bound x (.head _),Nat.lt_succ_self _,beq_iff_eq.mp eq⟩
      · exact sound s p e
    · rw [Std.HashMap.getElem?_insert]
      split
      · exact ⟨_,rfl⟩
      next ne =>
        refine full i j lt ?_
        rcases h with l | ⟨rfl,u⟩
        · exact .inl l
        · rcases List.mem_cons.mp u with rfl | u
          · exact (ne (by simp)).elim
          · exact .inr ⟨rfl,u⟩

theorem Holds.insert_spec (v : Holds a k m) :
    let z := insertPairs a k m (List.range k)
    Holds a (k+1) z.value ∧ z.cost = k := by
  obtain ⟨sound,full,cost⟩ := v.extend (is := List.range k) fun i h => List.mem_range.mp h
  refine ⟨⟨sound,fun i j lt l => full i j lt ?_⟩,cost.trans List.length_range⟩
  rw [List.mem_range]
  omega

def seek (a : Array ℤ) (g : ℤ) (m : Table) (k : ℕ) :
    List ℕ → Measured Operation (Option Quad)
  | [] => .pure none
  | l::ls =>
    (tick Operation (m[g-key a k l]?)).bind fun p =>
    match p with
    | some (i,j) => .pure (some (i,j,k,l))
    | none => seek a g m k ls

def WithThird (a : Array ℤ) (g : ℤ) (k : ℕ) (ls : List ℕ) (q : Quad) :=
  Solution a g q ∧ q.2.2.1 = k ∧ q.2.2.2 ∈ ls

theorem Holds.seek_spec (v : Holds a k m) (g : ℤ) {ls : List ℕ}
    (b : ∀ l ∈ ls, k < l ∧ l < a.size) :
    let z := seek a g m k ls
    Answers (WithThird a g k ls) z.value ∧ z.cost ≤ ls.length ∧
      (z.value = none → z.cost = ls.length) := by
  induction ls with
  | nil => exact ⟨(fun _ w => nomatch w.2.2),le_rfl,fun _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨ans,cost,exactCost⟩ := ih fun y h => b y (.tail _ h)
    simp only [seek,Measured.bind,tick,List.length_cons]
    split
    next i j hit =>
      obtain ⟨ij,jk,sum⟩ := v.sound _ _ hit
      obtain ⟨kl,size⟩ := b l (.head _)
      dsimp only at sum
      exact ⟨⟨⟨ij,jk,kl,size,by dsimp; omega⟩,rfl,.head _⟩,by simp [Measured.pure],
        fun h => nomatch h⟩
    next miss =>
      refine ⟨?_,by omega,fun e => by rw [exactCost e,Nat.add_comm]⟩
      apply ans.congr
      rintro ⟨i,j,k',l'⟩
      refine ⟨fun ⟨w,e,u⟩ => ⟨w,e,?_⟩,fun ⟨w,e,u⟩ => ⟨w,e,.tail _ u⟩⟩
      rcases List.mem_cons.mp u with h|h
      · change k' = k at e
        change l' = l at h
        subst k' l'
        obtain ⟨ij,jk,_,_,sum⟩ := w
        obtain ⟨p,hp⟩ := v.full i j ij jk
        dsimp only at sum
        rw [show g-key a k l=key a i j by omega,hp] at miss
        cases miss
      · exact h


def sweep (a : Array ℤ) (g : ℤ) : Table → ℕ → ℕ → Measured Operation (Option Quad)
  | _,_,0 => .pure none
  | m,k,n+1 =>
    (seek a g m k (List.range' (k+1) n)).bind fun hit =>
    match hit with
    | some q => .pure (some q)
    | none =>
      (insertPairs a k m (List.range k)).bind fun t =>
      sweep a g t (k+1) n

theorem Holds.sweep_spec (v : Holds a k m) (g : ℤ) {n : ℕ} (len : k+n = a.size) :
    let z := sweep a g m k n
    Answers (fun q => Solution a g q ∧ k ≤ q.2.2.1) z.value ∧
      z.cost ≤ n*(a.size-1) ∧ (z.value = none → z.cost = n*(a.size-1)) := by
  induction n generalizing k m with
  | zero =>
    refine ⟨?_,Nat.zero_le _,by simp [sweep,Measured.pure]⟩
    rintro q ⟨⟨_,_,_,_,_⟩,_⟩
    omega
  | succ n ih =>
    have b : ∀ l ∈ List.range' (k+1) n, k < l ∧ l < a.size := by
      intro l ml
      rw [List.mem_range'] at ml
      omega
    obtain ⟨ans,cost,exactCost⟩ := v.seek_spec g b
    rw [List.length_range'] at cost exactCost
    simp only [sweep,Measured.bind,Nat.succ_mul n]
    split
    next q found =>
      rw [found] at ans
      have w : WithThird a g k (List.range' (k+1) n) q := ans
      exact ⟨⟨w.1,w.2.1.symm.le⟩,by simp only [Measured.pure]; omega,fun h => nomatch h⟩
    next noneFound =>
      rw [noneFound] at ans
      obtain ⟨vm,ci⟩ := v.insert_spec
      obtain ⟨rest,cr,fail⟩ := ih vm (by omega : k+1+n = a.size)
      have ce := exactCost noneFound
      dsimp only
      refine ⟨?_,by omega,fun e => by rw [fail e]; omega⟩
      apply rest.congr
      intro q
      refine ⟨fun ⟨w,h⟩ => ⟨w,?_⟩,fun ⟨w,h⟩ => ⟨w,by omega⟩⟩
      by_contra small
      have hit : WithThird a g k (List.range' (k+1) n) q := by
        refine ⟨w,by omega,?_⟩
        obtain ⟨_,_,kl,size,_⟩ := w
        rw [List.mem_range']
        refine ⟨q.2.2.2-(k+1),?_⟩
        omega
      exact ans q hit

def find (a : Array ℤ) (g : ℤ) := sweep a g ∅ 0 a.size

theorem find_spec (a : Array ℤ) (g : ℤ) :
    let z := find a g
    Answers (Solution a g) z.value ∧ z.cost ≤ a.size * (a.size-1) ∧
      (z.value = none → z.cost = a.size * (a.size-1)) := by
  obtain ⟨ans,b⟩ := (empty a).sweep_spec g (Nat.zero_add a.size)
  exact ⟨ans.congr (fun _ => by simp),b⟩

theorem find_sharp (n : ℕ) :
    find (Array.replicate n 0) 1 = ⟨none,n*(n-1)⟩ := by
  obtain ⟨ans,_,fail⟩ := find_spec (Array.replicate n 0) 1
  have miss : (find (Array.replicate n 0) 1).value = none := by
    cases e : (find (Array.replicate n 0) 1).value with
    | none => rfl
    | some q =>
      rw [e] at ans
      obtain ⟨ij,jk,kl,b,sum⟩ : Solution (Array.replicate n 0) 1 q := ans
      rw [Array.size_replicate] at b
      simp [key,ij.trans (jk.trans (kl.trans b)),jk.trans (kl.trans b),
        kl.trans b,b] at sum
  have cost := fail miss
  rw [Array.size_replicate] at cost
  exact congrArg₂ Measured.mk miss cost

end AlgorithmAnalysis.FourSum
