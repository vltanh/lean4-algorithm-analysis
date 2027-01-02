module
public import AlgorithmAnalysis.DataStructures.LiveRanks
import Mathlib.Tactic.Ring

/-!
# Sliding medians and absolute deviations

Frequency and first-moment trees share the same keys. The selection
descent gives both the lower median and the number of smaller keys,
so only the prefix sum of their weights needs another query.
-/

@[expose] public section
namespace AlgorithmAnalysis.SlidingMedian
open Fenwick Measured LiveRanks Finset

/-- Sum of absolute deviations about a proposed center. -/
def loss (xs : List ℕ) (m : ℕ) : ℤ :=
  (xs.map fun a : ℕ => (((a : ℤ)-m).natAbs : ℤ)).sum

def weight (xs : List ℕ) (i : ℕ) : ℤ := i * (xs.count i : ℤ)

theorem weight_cons (x : ℕ) (xs : List ℕ) :
    weight (x::xs) = RangeSums.bump (weight xs) x x := by
  funext i
  simp only [weight,RangeSums.bump,List.count_cons,beq_iff_eq]
  split
  · subst i; simp [mul_add]
  · simp

theorem identity (xs : List ℕ) (m : ℕ) :
    loss xs m = (xs.sum : ℤ) - m * (xs.length : ℤ) +
      2 * (m * (below xs m : ℤ) - ∑ j ∈ range m, weight xs j) := by
  induction xs with
  | nil => simp [loss,below,weight]
  | cons a xs ih =>
    unfold loss at *
    rw [List.map_cons,List.sum_cons,ih,weight_cons,RangeSums.sum_bump,
      List.length_cons,List.sum_cons]
    simp only [below,List.countP_cons,decide_eq_true_eq,Nat.cast_add,Nat.cast_succ]
    split
    next h =>
      rw [show (((a : ℤ)-m).natAbs : ℤ) = m-(a : ℤ) by omega]
      ring
    next h =>
      rw [show (((a : ℤ)-m).natAbs : ℤ) = (a : ℤ)-m by omega]
      ring

theorem derivative (xs : List ℕ) (m : ℕ) :
    loss xs (m+1) = loss xs m + 2 * (below xs (m+1) : ℤ) - xs.length := by
  induction xs with
  | nil => simp [loss,below]
  | cons a xs ih =>
    simp only [loss,below,List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,
      List.length_cons] at *
    split <;> omega

/-- The returned median is the least minimizer, even at an even width. -/
structure Result (xs : List ℕ) (p : ℕ × ℤ) : Prop where
  median : ∀ j, below xs j ≤ (xs.length-1)/2 ↔ j ≤ p.1
  exactLoss : p.2 = loss xs p.1
  best : ∀ j, p.2 ≤ loss xs j
  first : ∀ j < p.1, p.2 < loss xs j

theorem optimal {xs : List ℕ} (len : 0 < xs.length) {m : ℕ} {c : ℤ}
    (cut : ∀ j, below xs j ≤ (xs.length-1)/2 ↔ j ≤ m) (eq : c = loss xs m) :
    Result xs (m,c) := by
  have lt (j : ℕ) (h : j < m) : loss xs m < loss xs j := by
    suffices aux : ∀ k, j+1 ≤ k → k ≤ m → loss xs k < loss xs j from aux m h le_rfl
    intro k hk
    induction hk with
    | refl =>
      intro hj
      have := (cut (j+1)).mpr hj
      rw [derivative]
      omega
    | @step i hi ih =>
      intro hm
      have := (cut (i+1)).mpr hm
      have := ih (by omega)
      rw [derivative]
      omega
  have ge (j : ℕ) (h : m ≤ j) : loss xs m ≤ loss xs j := by
    induction h with
    | refl => exact le_rfl
    | @step i hi ih =>
      have := (cut (i+1)).not.mpr (not_le_of_gt (Nat.lt_succ_of_le hi))
      rw [derivative]
      omega
  refine ⟨cut,eq,fun j => eq.le.trans ?_,fun j hj => eq.le.trans_lt (lt j hj)⟩
  rcases lt_or_ge j m with h|h
  · exact (lt j h).le
  · exact ge j h

structure State where
  freq : Tree
  cost : Tree
  total : ℤ

structure Valid (s : State) (n : ℕ) (xs : List ℕ) : Prop where
  counts : Holds s.freq n xs
  weights : Represents s.cost n (weight xs)
  total : s.total = xs.sum

variable {s : State} {n : ℕ} {xs : List ℕ}

theorem Valid.perm (v : Valid s n xs) {ys : List ℕ} (p : xs.Perm ys) : Valid s n ys :=
  ⟨v.counts.perm p, v.weights.congr (fun i _ => by rw [weight,weight,p.count_eq]),
   v.total.trans (by rw [p.sum_eq])⟩

def change (s : State) (x : ℕ) (d : ℤ) : Measured Access State :=
  let a := Fenwick.add s.freq x d
  let b := Fenwick.add s.cost x (x*d)
  ⟨⟨a.value,b.value,s.total+x*d⟩,a.cost+b.cost⟩

theorem Valid.insert (v : Valid s n xs) {x : ℕ} (h : x < n) :
    Valid (change s x 1).value n (x::xs) ∧ (change s x 1).cost ≤ 2*bits n := by
  obtain ⟨a,c⟩ := v.counts.insert h
  obtain ⟨b,d,_⟩ := v.weights.add_spec x x
  rw [← weight_cons] at b
  simp only [change,mul_one]
  exact ⟨⟨a,b, by dsimp only; rw [v.total,List.sum_cons]; omega⟩,by omega⟩

theorem Valid.delete {x : ℕ} (v : Valid s n (x::xs)) :
    Valid (change s x (-1)).value n xs ∧ (change s x (-1)).cost ≤ 2*bits n := by
  obtain ⟨a,c⟩ := v.counts.erase List.mem_cons_self
  rw [List.erase_cons_head] at a
  obtain ⟨b,d,_⟩ := v.weights.add_spec x (-x)
  have e : RangeSums.bump (weight (x::xs)) x (-x) = weight xs := by
    rw [weight_cons]
    funext i
    simp [RangeSums.bump]; split <;> omega
  rw [e] at b
  simp only [change,mul_neg,mul_one]
  exact ⟨⟨a,b,by dsimp only; rw [v.total,List.sum_cons]; omega⟩, by omega⟩

def answer (s : State) (w : ℕ) : Measured Access (ℕ × ℤ) :=
  let z := select (((w-1)/2:ℕ) + (1:ℤ)) s.freq
  let m := z.value.1
  let u := prefixSum s.cost m
  ⟨(m,s.total - m*(w:ℤ) + 2 * (m*z.value.2-u.value)), z.cost+u.cost⟩

theorem Valid.answer_spec (v : Valid s n xs) (pos : 0 < xs.length) :
    (answer s xs.length).Ensures (2*bits n) (Result xs) := by
  let i := (xs.length-1)/2
  let z := select ((i : ℤ)+1) s.freq
  let m := z.value.1
  obtain ⟨le,cut,c⟩ := v.counts.rank i
  have lt : m < n := by
    have h := cut n le_rfl
    rw [below_all v.counts.bounded] at h
    unfold m z
    unfold i at *
    omega
  have all (j : ℕ) : below xs j ≤ i ↔ j ≤ m := by
    by_cases h : j ≤ n
    · exact cut j h
    have b : below xs j = xs.length := below_all (fun x hx => (v.counts.bounded x hx).trans (by omega))
    rw [b]
    unfold i
    omega
  have value := (v.counts.rep.select_crossing ((i : ℤ)+1) (by omega)).2.1
  rw [histogram] at value
  obtain ⟨q,b,p⟩ := v.weights.prefix_spec lt.le
  refine ⟨?_, optimal pos all ?_⟩
  · change z.cost + (prefixSum s.cost m).cost ≤ _
    have : z.cost ≤ bits n := c
    omega
  · change s.total - m*(xs.length:ℤ) + 2 * (m*z.value.2 - (prefixSum s.cost m).value) = loss xs m
    have r : z.value.2 = (below xs m : ℤ) := value
    rw [q,r,v.total,identity]

def prepare (n : ℕ) : List ℕ → Measured Access State
  | [] =>
    let t := (Fenwick.buildFrom n (fun _ => 0)).value
    .pure ⟨t,t,0⟩
  | x::l => (prepare n l).bind fun a => change a x 1

theorem prepare_spec (h : ∀ x ∈ xs, x < n) :
    Valid (prepare n xs).value n xs ∧ (prepare n xs).cost ≤ xs.length * (2 * bits n) := by
  induction xs with
  | nil =>
    have v := (Fenwick.buildFrom_spec n (fun _ => 0)).1
    refine ⟨⟨⟨v.congr ?_,h⟩,v.congr ?_,rfl⟩,Nat.zero_le _⟩ <;> simp [weight]
  | cons a xs ih =>
    obtain ⟨x,b⟩ := List.forall_mem_cons.mp h
    obtain ⟨r,c⟩ := ih b
    obtain ⟨v,d⟩ := r.insert x
    exact ⟨v,by rw [List.length_cons,Nat.succ_mul]; exact Nat.add_le_add c d⟩

def roll (w : ℕ) (s : State) : List ℕ → List ℕ → Measured Access (List (ℕ × ℤ))
  | x::xs,y::ys =>
    (answer s w).bind fun p =>
      (change s x (-1)).bind fun u =>
        (change u y 1).bind fun v =>
          (roll w v xs ys).map (p::·)
  | _,[] | [], _::_ => (answer s w).map (· :: [])

structure Answers (xs : List ℕ) (w : ℕ) (ps : List (ℕ × ℤ)) : Prop where
  length : ps.length = xs.length+1-w
  valid : ∀ i, (hi : i < ps.length) → Result ((xs.drop i).take w) ps[i]

theorem roll_spec {w : ℕ} (h : ∀ x ∈ xs, x < n) (hw : w < xs.length)
    (v : Valid s n (xs.take (w+1))) (ys : List ℕ) (eq : xs.drop (w+1) = ys) :
    (roll (w+1) s xs ys).Ensures ((2+6*ys.length)*bits n) (Answers xs (w+1)) := by
  induction ys generalizing s xs with
  | nil =>
    have len := congrArg List.length eq
    rw [List.length_drop,List.length_nil] at len
    have size : (xs.take (w+1)).length = w+1 := List.length_take_of_le hw
    have a := v.answer_spec (by omega)
    rw [size] at a
    cases xs with
    | nil => simp at hw
    | cons x xs =>
      rw [roll]
      refine ⟨by simpa [Measured.map] using a.1, ⟨?_,?_⟩⟩
      · simp only [Measured.map,List.length_singleton]; omega
      · intro i hi
        have : i = 0 := by simpa [Measured.map] using hi
        subst i
        exact a.2
  | cons y ys ih =>
    cases xs with
    | nil => simp at hw
    | cons x xs =>
      rw [List.drop_succ_cons] at eq
      have lt : w < xs.length := by
        have len := congrArg List.length eq
        rw [List.length_drop,List.length_cons] at len
        omega
      have front := List.drop_eq_getElem_cons lt
      rw [front] at eq
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      have size : ((x::xs).take (w+1)).length = w+1 := List.length_take_of_le hw
      have a := v.answer_spec (by omega)
      rw [size] at a
      rw [List.take_succ_cons] at v
      have h' := (List.forall_mem_cons.mp h).2
      obtain ⟨u,c⟩ := v.delete
      obtain ⟨d,b⟩ := u.insert (h' _ (List.getElem_mem lt))
      have e : (xs[w]::xs.take w).Perm (xs.take (w+1)) := by
        rw [List.take_succ_eq_append_getElem lt]
        exact List.perm_append_comm (l₁:=[xs[w]])
      obtain ⟨cost,res⟩ := ih h' lt (d.perm e) tail
      rw [roll]
      simp only [Measured.bind,Measured.map,Measured.Ensures,List.length_cons]
      refine ⟨?_,⟨?_,?_⟩⟩
      · have hcost := a.1
        rw [show 2 + 6*(ys.length+1) = (2+6*ys.length)+6 by omega,Nat.add_mul]
        omega
      · rw [List.length_cons,List.length_cons,res.length]; omega
      · intro i hi
        cases i with
        | zero => exact a.2
        | succ i => exact res.valid i (Nat.lt_of_succ_lt_succ hi)

/-- Report the lower median and minimum absolute deviation in each
complete window. Width zero and widths above the input length give no rows. -/
def slide (n w : ℕ) (xs : List ℕ) : Measured Access (List (ℕ × ℤ)) :=
  let first := xs.take w
  if w = 0 ∨ first.length < w then .pure []
  else (prepare n first).bind fun s => roll w s xs (xs.drop w)

theorem slide_spec (n w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < n)
    (pos : 0 < w) (fit : w ≤ xs.length) :
    (slide n w xs).Ensures ((2*w+2+6*(xs.length-w))*bits n) (Answers xs w) := by
  have size := List.length_take_of_le fit
  obtain ⟨v,c⟩ := prepare_spec (n:=n) (xs:=xs.take w)
    (fun x hx => h x (List.mem_of_mem_take hx))
  rw [size] at c
  unfold slide
  dsimp only
  rw [ite_eq_right (by omega)]
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨b,res⟩ := roll_spec h fit v (xs.drop (w+1)) rfl
    refine ⟨?_,res⟩
    rw [List.length_drop] at b
    simp only [Measured.bind]
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at c
    rw [Nat.add_assoc,Nat.add_mul]
    exact Nat.add_le_add c b

end AlgorithmAnalysis.SlidingMedian
