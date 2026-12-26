module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket

@[expose] public section
/-! The ledger follows the queue states of the executable loop. Its
event counts depend on the adjacency entries of reached vertices,
including loops and parallel arcs. -/
namespace AlgorithmAnalysis.Bucket
variable {n : ℕ}
open Finset

def ones (G : Net n) (d : Labels n) :=
  ∑ x, if d[x] = none then (G.one x).length else 0

/-- Emptying the current bucket reverses the next one. The last indices
count pops, arc visits, reversed entries, level changes and peak queue size. -/
inductive Ledger (G : Net n) :
    ℕ → Labels n → List (Fin n) → List (Fin n) → Labels n → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | stop {k d} : Ledger G k d [] [] d 0 0 0 0 0
  | level {k d b r p e v j m} (h : b ≠ [])
      (q : Ledger G (k+1) d b.reverse [] r p e v j m) :
      Ledger G k d [] b r p e (v+b.length) (j+1) (max b.length m)
  | stale {k} {d : Labels n} {x : Fin n} {a b r p e v j m} (h : (d[x]'x.isLt).isSome = true)
      (q : Ledger G k d a b r p e v j m) :
      Ledger G k d (x::a) b r (p+1) e v j (max (a.length+1+b.length) m)
  | new {k} {d : Labels n} {x : Fin n} {a b r p e v j m} (h : (d[x]'x.isLt) = none)
      (q : Ledger G k (d.set x (some k) x.isLt) (G.zero x ++ a) ((G.one x).reverse ++ b)
        r p e v j m) :
      Ledger G k d (x::a) b r (p+1) (e + degree G x) v j (max (a.length+1+b.length) m)

variable {G : Net n} {k : ℕ} {d : Labels n} {a b : List (Fin n)} {x : Fin n}
theorem spend_one (h : d[x] = none) :
    ones G (d.set x (some k)) + (G.one x).length = ones G d := by
  unfold ones
  rw [← sum_erase_add _ _ (mem_univ x),
    ← sum_erase_add _ (fun z => if d[z] = none then (G.one z).length else 0) (mem_univ x)]
  simp only [set_at,ite_true,reduceCtorEq,ite_false,h,add_zero]
  congr 1
  exact sum_congr rfl fun y hy => by simp [(ne_of_mem_erase hy).symm]

theorem account {t} (B : credits G d a b ≤ t) (k : ℕ) :
    ∃ p e v j m, Ledger G k d a b (loop G t k d a b).1 p e v j m ∧
      (loop G t k d a b).2 + p + j = t := by
  induction t generalizing k d a b with
  | zero =>
    unfold credits at B
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    have : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    exact ⟨_,_,_,_,_,.stop,rfl⟩
  | succ t ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact ⟨_,_,_,_,_,.stop,rfl⟩
      | cons y b =>
        have u : credits G d (y::b).reverse [] ≤ t := by simp [credits] at B ⊢; omega
        obtain ⟨_,_,_,_,_,l,r⟩ := ih u (k+1)
        simp only [loop,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
        exact ⟨_,_,_,_,_,.level (by simp) l,by omega⟩
    | cons x a =>
      rw [loop]
      split
      next h =>
        have u : credits G d a b ≤ t := by simp [credits] at B ⊢; omega
        obtain ⟨_,_,_,_,_,l,r⟩ := ih u k
        exact ⟨_,_,_,_,_,.stale h l,by omega⟩
      next h =>
        have hh : d[x] = none := by simpa using h
        have u : credits G (d.set x (some k)) (G.zero x ++ a) ((G.one x).reverse ++ b) ≤ t := by
          have eq := spend (G := G) (k := k) hh
          simp [degree,credits] at B eq ⊢
          omega
        obtain ⟨_,_,_,_,_,l,r⟩ := ih u k
        exact ⟨_,_,_,_,_,.new hh l,by omega⟩

theorem audit {r p e v j m} (L : Ledger G k d a b r p e v j m) :
    p = a.length + b.length + e ∧ e + rest G r = rest G d ∧
    v + ones G r = b.length + ones G d ∧ j ≤ v ∧ m ≤ p := by
  induction L with
  | stop => simp
  | level h _ ih =>
    have := List.length_pos_of_ne_nil h
    simp only [List.length_reverse,List.length_nil] at *
    omega
  | stale h _ ih => simp only [List.length_cons]; omega
  | @new k d x a b _ _ _ _ _ _ h _ ih =>
    have := spend (G := G) (k := k) h
    have := spend_one (G := G) (k := k) h
    simp only [List.length_cons,List.length_append,List.length_reverse,degree] at *
    omega

def visited (G : Net n) (d : Labels n) :=
  ∑ x, if d[x]'x.isLt = none then 0 else degree G x

/-- The same ledger accounts for consumed fuel, removals, reached arcs
and transfers from the next bucket. -/
theorem accounted (G : Net n) (S : List (Fin n)) :
    let d := (run G S).1
    ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] d p e v j m ∧
      p = S.length + e ∧ e = visited G d ∧ e ≤ arcs G ∧
      v ≤ e ∧ j ≤ v ∧ m ≤ p ∧ (run G S).2 + p + j = 2*(S.length+arcs G) := by
  let z : Labels n := Vector.replicate n none
  have init : rest G z = arcs G := by
    rw [arcs,← List.sum_toFinset _ (List.nodup_finRange n)]
    have a : (List.finRange n).toFinset = univ := by ext; simp
    simp [a,rest,z]
  have bound : credits G z S [] ≤ 2*(S.length+arcs G) := by simp [credits,init]
  obtain ⟨p,e,v,j,m,L,t⟩ := account bound 0
  have w := audit L
  let d := (run G S).1
  have h : visited G d + rest G d = rest G z := by
    unfold visited rest
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [z]; split <;> simp
  have o : ones G z ≤ visited G d + ones G d := by
    unfold ones visited
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp [z,degree]
    split <;> omega
  change p = S.length + 0 + e ∧ e + rest G d = rest G z ∧
    v + ones G d = 0 + ones G z ∧ j ≤ v ∧ m ≤ p at w
  refine ⟨p,e,v,j,m,L,?_⟩
  change p = S.length + e ∧ e = visited G d ∧ _
  change (loop G (2*(S.length+arcs G)) 0 z S []).2 + p + j = _ at t
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, t⟩

theorem work (G : Net n) (S : List (Fin n)) :
    let d := (run G S).1
    ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] d p e v j m ∧
      p = S.length + e ∧ e = visited G d ∧ e ≤ arcs G ∧
      v ≤ e ∧ j ≤ v ∧ m ≤ p ∧ p+j ≤ 2*(S.length+arcs G) := by
  obtain ⟨p,e,v,j,m,L,hp,he,le,hv,hj,hm,budget⟩ := accounted G S
  exact ⟨p,e,v,j,m,L,hp,he,le,hv,hj,hm,by omega⟩

end AlgorithmAnalysis.Bucket
