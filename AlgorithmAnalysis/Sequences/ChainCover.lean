module
public import AlgorithmAnalysis.Sequences.Boundary
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise

/-!
# Decreasing chains and nondecreasing subsequences

Keep the original positions to distinguish repeated keys. Each column
lists a strictly decreasing chain from the most recent item back to the
earliest one. A nondecreasing subsequence meets each column at most once.
-/

@[expose] public section
namespace AlgorithmAnalysis.Towers

abbrev Item (α : Type) := α × ℕ
abbrev Column (α : Type) := List (Item α)

variable {α : Type} [LinearOrder α]

def Above (p q : Item α) := p.1 < q.1 ∧ q.2 < p.2

structure Cover (xs : List α) (cols : List (Column α)) : Prop where
  perm : cols.flatten.Perm xs.zipIdx
  chains : ∀ c ∈ cols, c.Pairwise Above

structure Rising (xs : List α) (ys : Column α) : Prop where
  sub : ys.Sublist xs.zipIdx
  sorted : ys.Pairwise fun p q => p.1 ≤ q.1

variable {xs : List α} {ys : Column α} {cols : List (Column α)}

theorem Rising.ordered (r : Rising xs ys) :
    ∀ p ∈ ys, ∀ q ∈ ys, p.2 < q.2 → p.1 ≤ q.1 := by
  have order : ys.Pairwise (fun p q => p.2 < q.2) := by
    apply List.Pairwise.sublist r.sub
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simpa only [List.getElem_zipIdx,Nat.zero_add] using lt
  have values := r.sorted
  clear r
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨idx,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨key,keys⟩ := List.pairwise_cons.mp values
    intro p mp q mq lt
    rcases List.mem_cons.mp mp with rfl|mp <;> rcases List.mem_cons.mp mq with eq|mq
    · subst q
      exact le_rfl
    · exact key q mq
    · subst q
      exact (lt.asymm (idx _ mp)).elim
    · exact ih tail keys p mp q mq lt

theorem Rising.one (r : Rising xs ys) (c : Column α) (o : c.Pairwise Above) :
    (c.filter (fun p => decide (p ∈ ys))).length ≤ 1 := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons p c ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    rw [List.filter_cons]
    split
    next inY =>
      have e : c.filter (fun q => decide (q ∈ ys)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q m
        have no : q ∉ ys := fun mq =>
          (first q m).1.not_ge (r.ordered q mq p (of_decide_eq_true inY) (first q m).2)
        simp [no]
      rw [e]
      exact le_rfl
    · exact ih tail

theorem Cover.lower_bound (c : Cover xs cols) (r : Rising xs ys) :
    ys.length ≤ cols.length := by
  let keep := fun p => decide (p ∈ ys)
  have small (cs : List (Column α)) (ok : ∀ z ∈ cs, z.Pairwise Above) :
      (cs.flatten.filter keep).length ≤ cs.length := by
    induction cs with
    | nil => exact le_rfl
    | cons z cs ih =>
      have h : (z.filter keep).length ≤ 1 := r.one z (ok z (.head _))
      have t := ih fun u m => ok u (.tail _ m)
      rw [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
      omega
  have h := (r.sub.filter keep).length_le
  rw [List.filter_eq_self.mpr (by simp [keep]), ← (c.perm.filter keep).length_eq] at h
  exact h.trans (small _ c.chains)

theorem Cover.start (v : Cover xs cols) (x : α) :
    Cover (xs ++ [x]) (cols ++ [[(x,xs.length)]]) := by
  constructor
  · rw [List.flatten_append,List.zipIdx_append,List.zipIdx_singleton,Nat.zero_add]
    exact v.perm.append_right _
  · intro c m
    rcases List.mem_append.mp m with m|m
    · exact v.chains c m
    · rw [List.mem_singleton.mp m]
      exact List.pairwise_singleton _ _

theorem Cover.place {before after : List (Column α)} {p : Item α} {rest : Column α}
    (v : Cover xs (before ++ (p::rest)::after)) {x : α} (lt : x < p.1) :
    Cover (xs ++ [x]) (before ++ ((x,xs.length)::p::rest)::after) := by
  have col := v.chains (p::rest) (by simp)
  have idx : p.2 < xs.length := by
    have mem : p ∈ xs.zipIdx := v.perm.mem_iff.mp (List.mem_flatten.mpr
      ⟨p::rest,by simp,.head _⟩)
    have h := (List.mem_zipIdx (x := p.1) (i := p.2) mem).2.1
    simpa using h
  constructor
  · have p0 := v.perm
    rw [List.flatten_append,List.flatten_cons] at p0
    rw [List.flatten_append,List.flatten_cons,List.cons_append,
      List.zipIdx_append,List.zipIdx_singleton,Nat.zero_add]
    exact List.perm_middle.trans ((p0.cons _).trans
      (List.perm_append_comm (l₁ := [(x,xs.length)]) (l₂ := xs.zipIdx)))
  · intro c m
    rcases List.mem_append.mp m with m|m
    · exact v.chains c (List.mem_append.mpr (.inl m))
    rcases List.mem_cons.mp m with rfl|m
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_,col⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨lt,idx⟩
      · have h := (List.pairwise_cons.mp col).1 y hy
        exact ⟨lt.trans h.1,h.2.trans idx⟩
    · exact v.chains c (List.mem_append.mpr (.inr (.tail _ m)))

end AlgorithmAnalysis.Towers
