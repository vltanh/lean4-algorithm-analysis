module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import AlgorithmAnalysis.Sequences.Ordering

/-! Merge with simultaneous inversion counting. A right winner passes
every remaining left key. Equal keys are taken from the left. -/

@[expose] public section
namespace AlgorithmAnalysis.InversionCount
open AlgorithmAnalysis.Ordering Divide
variable {α : Type} [LinearOrder α]

def cross (l r : List α) := (l.map fun a => (r.filter fun b => b < a).length).sum

theorem append (l r : List α) :
    inversions (l ++ r) = inversions l + inversions r + cross l r := by
  induction l with
  | nil => simp [inversions,cross]
  | cons x xs ih =>
    unfold cross at *
    simp only [List.cons_append,inversions,List.filter_append,List.length_append,ih,
      List.map_cons,List.sum_cons]
    omega

theorem perm {l r u v : List α} (hl : l.Perm u) (hr : r.Perm v) :
    cross l r = cross u v := by
  unfold cross
  rw [(hl.map (fun a => (r.filter fun b => b < a).length)).sum_eq]
  congr 1
  exact List.map_congr_left fun a _ => (hr.filter _).length_eq

theorem pass (l r : List α) (y : α) (h : ∀ x ∈ l, y < x) :
    cross l (y::r) = l.length + cross l r := by
  induction l with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    unfold cross at *
    simp [h.1,ih]
    omega

def combine : List α → List α → Measured Compare (List α × ℕ)
  | [],r => ⟨(r,0),0⟩
  | l,[] => ⟨(l,0),0⟩
  | x::l,y::r =>
    if x ≤ y then
      let z := combine l (y::r)
      ⟨(x::z.value.1,z.value.2),1+z.cost⟩
    else
      let z := combine (x::l) r
      ⟨(y::z.value.1,(x::l).length + z.value.2),1+z.cost⟩
termination_by l r => l.length + r.length

theorem spec (l r : List α) (a : l.Pairwise (· ≤ ·)) (b : r.Pairwise (· ≤ ·)) :
    (combine l r).value = ((merge l r).value,cross l r) ∧
    (combine l r).cost = (merge l r).cost := by
  induction l,r using merge.induct with
  | case1 r => simp [combine,merge,cross,Measured.pure]
  | case2 l ne =>
    rw [combine.eq_2 l ne,merge.eq_2 l ne]
    simp [cross,Measured.pure]
  | case3 x l y r ihl ihr =>
    obtain ⟨hx,al⟩ := List.pairwise_cons.mp a
    obtain ⟨hy,br⟩ := List.pairwise_cons.mp b
    rw [combine,merge]
    simp only [Measured.bind,decide_eq_true_eq,Measured.map]
    split
    · rename_i h
      have z : ((y::r).filter fun w => w < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw
        have t : y ≤ w := by
          rcases List.mem_cons.mp hw with rfl|p
          · exact le_rfl
          · exact hy _ p
        simp [(h.trans t).not_gt]
      obtain ⟨f,c⟩ := ihl al b
      simp [f,c,cross,z]
    · rename_i h
      have all : ∀ w ∈ x::l, y < w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | p
        · exact lt_of_not_ge h
        · exact (lt_of_not_ge h).trans_le (hx _ p)
      obtain ⟨f,c⟩ := ihr a br
      simp [f,c,pass _ _ _ all]

def join (a b : List α × ℕ) :=
  (combine a.1 b.1).map (fun z => (z.1,a.2+b.2+z.2))

def rule : Rule Compare (List α) (List α × ℕ) List.length := fun xs =>
  if h : xs.length ≤ 1 then .pure (.done (xs,0)) else
    let n := xs.length / 2
    .pure (.fork (xs.take n) (xs.drop n) (by simp [n]; omega) (by simp [n]; omega) join)

def count (xs : List α) := solve rule xs

theorem correct (xs : List α) :
    (count xs).Ensures (xs.length * Nat.clog 2 xs.length)
      (fun z => Ordered xs z.1 ∧ z.2 = inversions xs) := by
  apply solve_spec rule (fun l z => Ordered l z.1 ∧ z.2 = inversions l)
    (fun l => l.length * Nat.clog 2 l.length)
  intro l
  unfold rule
  split
  · rename_i h
    exact ⟨Nat.zero_le _,⟨.refl _,by
      match l with
      | [] => exact .nil
      | [_] => exact List.pairwise_singleton _ _
      | _::_::_ => simp at h⟩,by
        match l with
        | [] => rfl
        | [_] => rfl
        | _::_::_ => simp at h⟩
  · rename_i big
    simp only [Measured.pure,Plan.Local]
    rintro x y ⟨a,hx⟩ ⟨b,hy⟩
    obtain ⟨f,c⟩ := spec x.1 y.1 a.2 b.2
    obtain ⟨bound,ord⟩ := merge_spec _ _ a.2 b.2
    rw [a.1.length_eq,b.1.length_eq] at bound
    simp only [join,Measured.map,f,c,hx,hy]
    refine ⟨merge_budget _ _ _ _ (lt_of_not_ge big) ?_ ?_ bound,ord.perm ?_,?_⟩
    · rw [List.length_take]; omega
    · rw [List.length_take,List.length_drop]; omega
    · simpa only [List.take_append_drop] using a.1.append b.1
    · rw [perm a.1 b.1,← append,List.take_append_drop]

theorem decreasing (xs : List α) (h : xs.Pairwise (· > ·)) :
    (count xs).value.2 = pairs xs.length := by
  rw [(correct xs).2.2]
  induction xs with
  | nil => simp [inversions,pairs]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [inversions,List.filter_eq_self.mpr (fun y hy => decide_eq_true (a y hy)),
      ih b,List.length_cons,pairs_succ]

end AlgorithmAnalysis.InversionCount
