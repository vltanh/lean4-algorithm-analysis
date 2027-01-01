module
public import AlgorithmAnalysis.Graphs.Forests.Disjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Full path compression with union by size. Costs are parent touches.
The inverse Ackermann hierarchy and credits are proof data only. -/
@[expose] public section
namespace AlgorithmAnalysis.Compression
open Function AlgorithmAnalysis.Disjoint Finset

def A : ℕ → ℕ → ℕ
  | 0,x => x+1
  | k+1,x => (A k)^[x+1] x

theorem inc (k x : ℕ) : x < A k x := by
  induction k generalizing x with
  | zero => simp [A]
  | succ k ih =>
    have h (j : ℕ) : x+j ≤ (A k)^[j] x := by
      induction j with
      | zero => simp
      | succ j e => rw [iterate_succ_apply']; exact Nat.succ_le_of_lt (e.trans_lt (ih _))
    rw [A]
    exact lt_of_lt_of_le (by omega) (h (x+1))

theorem times (k x : ℕ) : Monotone (fun j => (A k)^[j] x) := by
  apply monotone_nat_of_le_succ
  intro j
  change (A k)^[j] x ≤ (A k)^[j+1] x
  rw [iterate_succ_apply']
  exact (inc k _).le

theorem argument (k : ℕ) : Monotone (A k) := by
  induction k with
  | zero => intro i j l; simp [A,l]
  | succ k ih =>
    intro i j l
    rw [A,A]
    exact ((ih.iterate (i+1)) l).trans (times k j (Nat.succ_le_succ l))

theorem height (x : ℕ) : Monotone (fun k => A k x) := by
  apply monotone_nat_of_le_succ
  intro k
  exact times k x (show 1 ≤ x+1 by omega)

theorem grows (k : ℕ) : k+1 < A k 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [A,iterate_succ_apply']
    exact lt_of_le_of_lt (show k+2 ≤ A k 1 from ih) (inc k _)

theorem exists_bound (n : ℕ) : ∃ a, 1 ≤ a ∧ Nat.log 2 n+1 < A a 1 :=
  ⟨Nat.log 2 n+1,by omega,lt_trans (Nat.lt_succ_self _) (grows _)⟩

def alpha (n : ℕ) := Nat.find (exists_bound n)

theorem threshold (n : ℕ) : 1 ≤ alpha n ∧ Nat.log 2 n+1 < A (alpha n) 1 :=
  Nat.find_spec (exists_bound n)

def level (a x y : ℕ) := Nat.findGreatest (fun k => A k x ≤ y) a
def index (k x y : ℕ) := Nat.findGreatest (fun j => (A k)^[j] x ≤ y) x
def earned (a x y : ℕ) := level a x y * x + index (level a x y) x y
def credit (a x y : ℕ) := a*x-earned a x y

variable {a x y z k : ℕ}
theorem level_spec (a : ℕ) (p : x < y) : A (level a x y) x ≤ y :=
  Nat.findGreatest_spec (P:=fun k => A k x ≤ y) (Nat.zero_le a) (show A 0 x ≤ y from p)

theorem levels (l : 0 < x) (p : x < y) (u : y < A a 1) : level a x y < a := by
  by_contra! e
  exact u.not_ge (((argument a l).trans (height x e)).trans (level_spec a p))

theorem index_spec (k : ℕ) (p : x ≤ y) :
    (A k)^[index k x y] x ≤ y :=
  Nat.findGreatest_spec (P:=fun j => (A k)^[j] x ≤ y) (Nat.zero_le x) (show (A k)^[0] x ≤ y from p)

theorem earned_le (l : 0 < x) (p : x < y) (u : y < A a 1) : earned a x y ≤ a*x := by
  have m := Nat.mul_le_mul_right x (levels l p u)
  rw [Nat.succ_mul] at m
  exact (Nat.add_le_add_left (show index (level a x y) x y ≤ x from Nat.findGreatest_le _) _).trans m

theorem rises (l : 0 < x) (p : x < y) (q : y ≤ z) (u : z < A a 1) :
    earned a x y ≤ earned a x z := by
  have g : level a x y ≤ level a x z :=
    Nat.le_findGreatest (levels l p (q.trans_lt u)).le ((level_spec a p).trans q)
  unfold earned
  rcases g.eq_or_lt with e|e
  · rw [e]
    apply Nat.add_le_add_left
    exact Nat.le_findGreatest (show index (level a x z) x y ≤ x from Nat.findGreatest_le _) ((index_spec _ p.le).trans q)
  · have b := Nat.mul_le_mul_right x e
    rw [Nat.succ_mul] at b
    exact (Nat.add_le_add_left (show index (level a x y) x y ≤ x from Nat.findGreatest_le _) _).trans
      (b.trans (Nat.le_add_right _ _))

theorem gain (l : 0 < x) (p : x < y) (u : z < A a 1)
    (g : A (level a x y) y ≤ z) : credit a x z + 1 ≤ credit a x y := by
  have q := (inc _ y).le.trans g
  have d := levels l p (q.trans_lt u)
  have h := earned_le l (p.trans_le q) u
  let k := level a x y
  let j := index k x y
  have w : index k x y ≤ x := Nat.findGreatest_le _
  have step : (A k)^[j+1] x ≤ z := by
    rw [iterate_succ_apply']
    exact ((argument _ ) (index_spec k p.le)).trans g
  have t : k ≤ level a x z := Nat.le_findGreatest d.le ((level_spec a p).trans q)
  have e : earned a x y < earned a x z := by
    change k*x+j < _
    unfold earned
    rcases t.eq_or_lt with r|r
    · have b : j < x := by
        by_contra! o
        have b : A (k+1) x ≤ z := by
          rw [A]; exact (times _ _ (Nat.succ_le_succ o)).trans step
        have m : k+1 ≤ level a x z := Nat.le_findGreatest d b
        omega
      rw [←r]
      exact Nat.add_lt_add_left (Nat.le_findGreatest b step) _
    · have v : 1 ≤ index (level a x z) x z := Nat.le_findGreatest l
        (show (A (level a x z))^[1] x ≤ z from level_spec a (p.trans_le q))
      have b := Nat.mul_le_mul_right x r
      rw [Nat.succ_mul] at b
      unfold j; omega
  unfold credit; omega

theorem full (a x : ℕ) : credit a x x = a*x := by
  have l : level a x x = 0 :=
    Nat.findGreatest_eq_zero_iff.mpr (fun _ _ _ => (inc _ x).not_ge)
  have i : index 0 x x = 0 :=
    Nat.findGreatest_eq_zero_iff.mpr fun j p _ =>
      ((inc 0 x).trans_le (times 0 x (show 1 ≤ j from p))).not_ge
  simp [credit,earned,l,i]

variable {V : Type} [Fintype V] [DecidableEq V]
variable {t : Table V} {f : V → V}

def rank (t : Table V) (i : V) := Nat.log 2 (t.size i) + 1
def stake (a : ℕ) (t : Table V) (i : V) := credit a (rank t i) (rank t (t.parent i))
def bank (a : ℕ) (t : Table V) := ∑ i, stake a t i

theorem higher (H : Valid t f) {i : V} (p : t.parent i ≠ i) :
    rank t i < rank t (t.parent i) := by
  have b := H.growth i p
  rw [Nat.mul_comm] at b
  have w := Nat.log_mono_right (b:=2) b
  rw [Nat.log_mul_base (by decide) (H.positive i).ne'] at w
  unfold rank; omega

theorem top (H : Valid t f) (i : V) :
    rank t i < A (alpha (Fintype.card V)) 1 :=
  (Nat.succ_le_succ (Nat.log_mono_right (H.bounded i))).trans_lt (threshold _).2

theorem path (H : Valid t f) {i j : V} (p : OnPath t i j) : rank t i ≤ rank t j := by
  induction p with
  | here => exact le_rfl
  | @step x _ _ ih =>
    by_cases e : t.parent x = x
    · simpa [e] using ih
    exact (higher H e).le.trans ih

theorem change (a : ℕ) (t : Table V) (i j : V) :
    bank a (shortcut t i j) + stake a t i =
    bank a t + credit a (rank t i) (rank t j) := by
  have e : ∑ x ∈ univ.erase i, stake a (shortcut t i j) x =
      ∑ x ∈ univ.erase i, stake a t x := by
    apply sum_congr rfl
    intro x l
    simp [stake,rank,shortcut,(mem_erase.mp l).1]
  rw [bank,bank,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (stake a t) (mem_univ i),e]
  simp [stake,rank,shortcut,add_right_comm]

theorem walk (H : Valid t f) (i : V) (k : ℕ)
    (fuel : Fintype.card V < 2 ^ k * t.size i) :
    let a := alpha (Fintype.card V)
    let z := compressLoop t k i
    ∃ j ≤ a, z.cost + bank a z.value.1 ≤ bank a t + 1 + j ∧
      (j = 0 ∨ A (j-1) (rank t i) ≤ rank t (f i)) := by
  let a := alpha (Fintype.card V)
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,one_mul] at fuel
    exact (fuel.not_ge (H.bounded i)).elim
  | succ k ih =>
    by_cases e : t.parent i = i
    · exact ⟨0,Nat.zero_le _,by simp [compressLoop,e,Measured.bind,Measured.pure,add_comm],.inl rfl⟩
    have d := H.step i k e fuel
    obtain ⟨j,b,r,w⟩ := ih (t.parent i) d
    let u := compressLoop t k (t.parent i)
    obtain ⟨m,_,s,_,g⟩ := H.compressLoop_spec _ _ d
    rw [H.same] at m w
    have p := higher H e
    have eq : u.value.1.parent i = t.parent i :=
      g i (fun h => p.not_ge (path H h))
    have rs : rank u.value.1 = rank t := by unfold rank; rw [show u.value.1.size=t.size from s]
    have q : rank t (t.parent i) ≤ rank t (f i) := by
      have l := (H.follow_spec (t.parent i) _ (H.fuel _)).2.2
      rw [H.same] at l
      exact Nat.succ_le_succ (Nat.log_mono_right l)
    have c := change a u.value.1 i (f i)
    rw [stake,eq,rs] at c
    let u₁ := rank t i
    let u₂ := rank t (t.parent i)
    let u₃ := rank t (f i)
    have l : 0 < u₁ := Nat.succ_pos _
    have y := top H (f i)
    let b₁ := level a u₁ u₂
    have lev : b₁ < a := levels l p (q.trans_lt y)
    change u.cost + bank a u.value.1 ≤ bank a t + 1 + j at r
    simp only [compressLoop,Measured.bind,Measured.map,e,↓reduceIte,m]
    by_cases h : j ≤ b₁
    · have z : A b₁ u₁ ≤ u₃ := (level_spec a p).trans q
      have t₁ : credit a u₁ u₃ ≤ credit a u₁ u₂ :=
        Nat.sub_le_sub_left (rises l p q y) _
      refine ⟨b₁+1,lev,?_,.inr z⟩
      change 1 + u.cost + bank a (shortcut u.value.1 i (f i)) ≤ bank a t + 1 + (b₁+1)
      change credit a (rank t i) (rank t (f i)) ≤ credit a (rank t i) (rank t (t.parent i)) at t₁
      omega
    · have z : A (j-1) u₂ ≤ u₃ := w.resolve_left (by omega)
      have t₁ := gain l p y ((height u₂ (show b₁ ≤ j-1 by omega)).trans z)
      refine ⟨j,b,?_,.inr (((argument _) p.le).trans z)⟩
      change 1 + u.cost + bank a (shortcut u.value.1 i (f i)) ≤ bank a t + 1 + j
      change credit a (rank t i) (rank t (f i)) + 1 ≤ credit a (rank t i) (rank t (t.parent i)) at t₁
      omega

theorem paid (H : Valid t f) (i : V) :
    let a := alpha (Fintype.card V)
    (compress t i).cost + bank a (compress t i).value.1 ≤ bank a t + 1 + a := by
  obtain ⟨j,b,d,_⟩ := walk H i _ (H.fuel i)
  exact d.trans (Nat.add_le_add_left b _)

theorem merge (H : Valid t f) {i j : V} (s : f i = i) (r : f j = j)
    (e : i ≠ j) (b : t.size i ≤ t.size j) :
    let a := alpha (Fintype.card V)
    bank a (link t i j) ≤ bank a t + a := by
  let a := alpha (Fintype.card V)
  have v := H.link_valid s r e b
  have l (x : V) : rank t x ≤ rank (link t i j) x := by
    apply Nat.succ_le_succ
    apply Nat.log_mono_right
    by_cases u : x=j <;> simp [link,u]
  have w : rank (link t i j) j ≤ rank t j+1 := by
    have z := Nat.log_mono_right (b:=2) (show t.size i+t.size j ≤ t.size j * 2 by omega)
    rw [Nat.log_mul_base (by decide) (H.positive j).ne'] at z
    simp only [link,rank,update_self]; omega
  have root : stake a (link t i j) j ≤ stake a t j + a := by
    rw [stake,stake,(H.root j).mpr r,full,credit]
    have := Nat.mul_le_mul_left a w
    rw [Nat.mul_succ] at this
    omega
  have z : ∑ x ∈ univ.erase j, stake a (link t i j) x ≤ ∑ x ∈ univ.erase j, stake a t x := by
    apply sum_le_sum
    intro x m
    have h := (mem_erase.mp m).1
    have eq : rank (link t i j) x = rank t x := by simp [rank,link,h]
    rw [stake,stake,eq]
    by_cases q : t.parent x=x
    · rw [q,full,credit]
      exact Nat.sub_le _ _
    · have d : x ≠ i := by rintro rfl; exact q ((H.root x).mpr s)
      have u : (link t i j).parent x = t.parent x := by simp [link,d]
      rw [u,credit,credit]
      exact Nat.sub_le_sub_left (rises (Nat.succ_pos _) (higher H q) (l _) (top v _)) _
  change bank a _ ≤ bank a _ + a
  rw [bank,bank,← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (stake a t) (mem_univ j),
    add_assoc]
  exact Nat.add_le_add z root

inductive Touch | access

/-- A read on entry to each vertex, a write on return from each nonroot. -/
def lookup (t : Table V) (i : V) : Measured Touch (Table V × V) :=
  let z := compress t i
  ⟨z.value,z.cost+(z.cost-1)⟩

def join (t : Table V) (x y : V) : Measured Touch (Table V) :=
  (lookup t x).bind fun p =>
    (lookup p.1 y).bind fun q =>
      if p.2=q.2 then .pure q.1
      else if q.1.size p.2 ≤ q.1.size q.2 then .tick _ (link q.1 p.2 q.2)
      else .tick _ (link q.1 q.2 p.2)

theorem join_spec (H : Valid t f) (x y : V) :
    let z := join t x y
    let a := alpha (Fintype.card V)
    z.cost + 2*bank a z.value ≤ 2*bank a t + 6*a+5 ∧
    ∃ g, Valid z.value g ∧ ∀ i j, g i=g j ↔ Joined f x y i j := by
  obtain ⟨u,b,_⟩ := (H.compress_spec x).2
  obtain ⟨v,c,_⟩ := (b.compress_spec y).2
  have m := paid H x
  have n := paid b y
  simp only [join,lookup,Measured.bind,u,v]
  split
  · next e =>
    refine ⟨by simp only [Measured.pure]; omega,f,c,?_⟩
    intro i j; unfold Joined; grind
  next e =>
    split
    · next l =>
      have r := merge c (c.fixed x) (c.fixed y) e l
      exact ⟨by simp only [Measured.tick]; omega,_,
        c.link_valid (c.fixed x) (c.fixed y) e l,relabel_eq f x y⟩
    next l =>
      have q := (le_of_not_ge l)
      have r := merge c (c.fixed y) (c.fixed x) (Ne.symm e) q
      exact ⟨by simp only [Measured.tick]; omega,_,
        c.link_valid (c.fixed y) (c.fixed x) (Ne.symm e) q,
        fun i j => (relabel_eq f y x i j).trans (joined_swap f y x i j)⟩

def edges : List (V × Option V) → List (V × V)
  | [] => []
  | (_,none)::es => edges es
  | (x,some y)::es => (x,y)::edges es

def run : List (V × Option V) → Table V → Measured Touch (Table V)
  | [], t => .pure t
  | (x,none)::es,t => (lookup t x).bind fun p => run es p.1
  | (x,some y)::es,t => (join t x y).bind (run es)

def fee (n : ℕ) : List (V × Option V) → ℕ
  | [] => 0
  | (_,none)::es => 2*alpha n+2+fee n es
  | (_,some _)::es => 6*alpha n+5+fee n es

theorem stream (H : Valid t f) (es : List (V × Option V)) :
    let z := run es t
    let n := Fintype.card V
    z.cost + 2*bank (alpha n) z.value ≤ 2*bank (alpha n) t + fee n es ∧
    ∃ g, Valid z.value g ∧ ClosureOf f g (edges es) := by
  induction es generalizing t f with
  | nil =>
    exact ⟨by simp [run,Measured.pure,fee],f,H,fun _ _ p => p,by simp [edges],fun _ _ p _ => p⟩
  | cons p es ih =>
    rcases p with ⟨x,_|y⟩
    · have c := paid H x
      obtain ⟨b,g⟩ := ih (H.compress_spec x).2.2.1
      exact ⟨by simp only [run,Measured.bind,lookup,fee]; omega,g⟩
    · obtain ⟨l,u,d,r⟩ := join_spec H x y
      obtain ⟨b,w,v,e⟩ := ih d
      exact ⟨by simp only [run,Measured.bind,fee]; omega,w,v,e.cons r⟩

omit [Fintype V] [DecidableEq V] in
theorem unit_bound (n : ℕ) (es : List (V × Option V)) :
    fee n es ≤ (6*alpha n+5)*es.length := by
  induction es with
  | nil => simp [fee]
  | cons x es ih =>
    rcases x with ⟨x,_|y⟩ <;> simp only [fee,List.length_cons,Nat.mul_succ] <;> omega

theorem total (es : List (V × Option V)) :
    let z := run es (Disjoint.empty V)
    let n := Fintype.card V
    z.cost ≤ 2*n*alpha n + (6*alpha n+5)*es.length ∧
      ∀ i j, (lookup z.value i).value.2 = (lookup z.value j).value.2 ↔
        Connected (edges es) i j := by
  have base (a : ℕ) : bank a (Disjoint.empty V) = Fintype.card V * a := by
    simp [bank,stake,Disjoint.empty,rank,full]
  obtain ⟨l,g,h,p⟩ := stream (valid_empty V) es
  rw [base] at l
  refine ⟨?_,fun i j => ?_⟩
  · have := unit_bound (Fintype.card V) es
    rw [Nat.mul_assoc]
    omega
  · exact ((congrArg₂ Eq (h.compress_spec i).2.1 (h.compress_spec j).2.1).to_iff).trans
      (p.connected_iff i j)

end AlgorithmAnalysis.Compression
