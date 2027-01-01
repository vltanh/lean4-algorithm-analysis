module
public import AlgorithmAnalysis.Graphs.Traversal.Lifting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Word RAM range minima. Each block retains one bit mask per prefix.
Set bits are the monotone stack of suffix minima. A single shared
trailing-zero table suffices for all the blocks. -/
@[expose] public section
namespace AlgorithmAnalysis.StaticMin

abbrev Keys := ℕ → ℕ
variable {x : Keys} {i j k a b c m n r w : ℕ} {s : List ℕ}

def Best (x : Keys) (a b k : ℕ) :=
  a ≤ k ∧ k < b ∧ ∀ j, a ≤ j → j < b → x k ≤ x j

def choose (x : Keys) (a b : ℕ) := if x a ≤ x b then a else b

theorem join (h : Best x a b i) (l : Best x c m j)
    (u : a ≤ c) (v : c ≤ b) (z : b ≤ m) : Best x a m (choose x i j) := by
  obtain ⟨p,q,r⟩ := h
  obtain ⟨d,e,f⟩ := l
  unfold choose
  split <;> refine ⟨by omega,by omega,fun y hy gy => ?_⟩ <;> by_cases t : y < b
  all_goals first | solve | have := r y hy (by omega); omega | have := f y (by omega) gy; omega

def trim (x : Keys) (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | i::s => if x k < x i then trim x k s else i::s

def stack (x : Keys) : ℕ → List ℕ
  | 0 => []
  | k+1 => k :: trim x k (stack x k)

def events (x : Keys) : ℕ → ℕ
  | 0 => 0
  | k+1 => events x k + ((stack x k).length - (trim x k (stack x k)).length) + 1

theorem shorter (x : Keys) (k : ℕ) (s : List ℕ) :
    (trim x k s).length ≤ s.length := by
  induction s with
  | nil => simp [trim]
  | cons _ _ ih => rw [trim]; split <;> simp only [List.length_cons] <;> omega

theorem build (x : Keys) (k : ℕ) : events x k + (stack x k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [events,stack,List.length_cons]; have := shorter x k (stack x k); omega

def Ordered (x : Keys) (s : List ℕ) := s.Pairwise (fun i j => x j ≤ x i)

theorem pop (h : Ordered x s) (k : ℕ) : Ordered x (trim x k s) ∧
    ∀ i, i ∈ trim x k s ↔ i ∈ s ∧ x i ≤ x k := by
  induction s with
  | nil => simp [trim,Ordered]
  | cons i s ih =>
    have l := List.pairwise_cons.mp h
    rw [trim]
    split
    next p =>
      obtain ⟨d,e⟩ := ih l.2
      refine ⟨d,fun j => ?_⟩
      rw [e,List.mem_cons]; by_cases v : j=i
      · simp [v,not_le.mpr p]
      simp [v]
    next p =>
      refine ⟨h, fun j => ⟨fun m => ⟨m,?_⟩,fun w => w.1⟩⟩
      rcases List.mem_cons.mp m with rfl|q
      · omega
      exact (l.1 j q).trans (by omega)

theorem suffix (x : Keys) (k : ℕ) : Ordered x (stack x k) ∧
    ∀ i, i ∈ stack x k ↔ Best x i k i := by
  induction k with
  | zero => simp [stack,Best,Ordered]
  | succ k ih =>
    obtain ⟨d,e⟩ := pop ih.1 k
    rw [stack]
    refine ⟨List.pairwise_cons.mpr ⟨fun i h => ((e i).mp h).2,d⟩,fun i => ?_⟩
    rw [List.mem_cons,e,ih.2]
    constructor
    · rintro (rfl|⟨⟨_,a,w⟩,b⟩)
      · exact ⟨le_rfl,by omega,fun j p q => le_of_eq (congrArg x (by omega))⟩
      exact ⟨le_rfl,by omega,fun j p q => by
        by_cases r : j=k
        · exact r.symm ▸ b
        exact w j p (by omega)⟩
    · rintro ⟨_,a,w⟩
      by_cases q : i=k
      · exact .inl q
      exact .inr ⟨⟨le_rfl,by omega,fun j p v => w j p (by omega)⟩,w k (by omega) (by omega)⟩

def mask : List ℕ → ℕ
  | [] => 0
  | i::s => 2^i ||| mask s

theorem bit (s : List ℕ) (i : ℕ) : (mask s).testBit i = true ↔ i ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons j s ih => rw [mask,Nat.testBit_or,Nat.testBit_two_pow]; rw [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=j)]

def low (x : ℕ) : ℕ := if x = 0 ∨ x.testBit 0 then 0 else low (x/2)+1
termination_by x
decreasing_by omega

theorem lowbit (x j : ℕ) (h : x.testBit j) : (x.testBit (low x)) ∧ low x ≤ j := by
  induction j generalizing x with
  | zero => rw [low,ite_eq_left (.inr h)]; simp [h]
  | succ j ih =>
    rw [low]
    split
    next q =>
      rcases q with rfl|q
      · simp at h
      simp [q]
    obtain ⟨v,z⟩ := ih (x/2) (by rwa [Nat.testBit_div_two])
    rw [Nat.testBit_succ]; exact ⟨v,by omega⟩

def micro (x : Keys) (a b : ℕ) := a + low ((mask (stack x b)) >>> a)

theorem inside (x : Keys) (p : a < b) : Best x a b (micro x a b) := by
  have e : ∀ j, (((mask (stack x b)) >>> a).testBit j) ↔ Best x (a+j) b (a+j) :=
    fun j => by rw [Nat.testBit_shiftRight,bit,(suffix x b).2]
  have exists_min (i : ℕ) (q : i < b) : ∃ j, Best x i b j := by
    generalize he : b-i = d
    induction d generalizing i with
    | zero => omega
    | succ d ih =>
      by_cases r : i+1=b
      · exact ⟨i,le_rfl,by omega,fun j u v => le_of_eq (congrArg x (by omega))⟩
      obtain ⟨j,z⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨_,join (i:=i) (b:=i+1) ⟨le_rfl,by omega,fun y u v =>
        le_of_eq (congrArg x (by omega))⟩ z (by omega) le_rfl (by omega)⟩
  obtain ⟨j,r,s,w⟩ := exists_min a p
  have z : Best x (a+(j-a)) b (a+(j-a)) := by
    rw [Nat.add_sub_of_le r]; exact ⟨le_rfl,s,fun y u v => w _ (by omega) v⟩
  obtain ⟨v,l⟩ := lowbit _ _ ((e _).mpr z)
  obtain ⟨_,t,f⟩ := (e _).mp v
  exact ⟨by unfold micro; omega,t,fun i u v => (f j (by omega) s).trans (w _ u v)⟩


def localMin (x : Keys) (u i j : ℕ) := u + micro (fun y => x (u+y)) (i-u) (j-u)

theorem local_best (x : Keys) (h : k ≤ a) (l : a<b) :
    Best x a b (localMin x k a b) := by
  obtain ⟨v,p,q⟩ := inside (fun y => x (k+y)) (a:=a-k) (b:=b-k) (by omega)
  unfold localMin
  refine ⟨by omega,by omega,fun j u r => ?_⟩
  have := q (j-k) (by omega) (by omega)
  dsimp only at this; rwa [Nat.add_sub_of_le (h.trans u)] at this

def table (x : Keys) (w : ℕ) : ℕ → ℕ → ℕ
  | 0,i => localMin x (w*i) (w*i) (w*(i+1))
  | d+1,i => choose x (table x w d i) (table x w d (i+2^d))

theorem sparse (x : Keys) (p : 0<w) (d i : ℕ) :
    Best x (w*i) (w*(i+2^d)) (table x w d i) := by
  induction d generalizing i with
  | zero => rw [table,pow_zero]; exact local_best x le_rfl (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) p)
  | succ d ih =>
    rw [table,show i+2^(d+1)=i+2^d+2^d by rw [pow_succ]; omega]
    exact join (ih i) (ih (i+2^d)) (Nat.mul_le_mul_left w (Nat.le_add_right _ _)) le_rfl
      (Nat.mul_le_mul_left w (Nat.le_add_right _ _))

def middle (x : Keys) (w i j : ℕ) :=
  let d := Nat.log 2 (j-i)
  choose x (table x w d i) (table x w d (j-2^d))

theorem center (x : Keys) (p : 0<w) (l : i<j) :
    Best x (w*i) (w*j) (middle x w i j) := by
  let d := Nat.log 2 (j-i)
  have e : 2^d ≤ j-i := Nat.pow_log_le_self 2 (by omega)
  have h : j-i < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h
  have z := sparse x p d (j-2^d)
  rw [show j-2^d+2^d=j by omega] at z
  exact join (sparse x p d i) z (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

def query (x : Keys) (w a b : ℕ) :=
  let i := a/w
  let j := (b-1)/w
  if i=j then localMin x (w*i) a b else
    let l := localMin x (w*i) a (w*(i+1))
    let r := localMin x (w*j) (w*j) b
    choose x (if i+1=j then l else choose x l (middle x w (i+1) j)) r

theorem rmq (x : Keys) (p : 0<w) (l : a<b) : Best x a b (query x w a b) := by
  let i := a/w
  let j := (b-1)/w
  have u : w*i ≤ a := Nat.mul_div_le _ _
  have v : a < w*(i+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have t : w*j < b := by have : w*j≤b-1 := Nat.mul_div_le _ _; omega
  have e : i≤j := Nat.div_le_div_right (by omega : a≤b-1)
  unfold query; dsimp only
  split
  · exact local_best _ u l
  next h =>
    have q : i+1≤j := by change i ≠ j at h; omega
    have z := Nat.mul_le_mul_left w q
    have y := local_best x u v
    have r := local_best x le_rfl t
    split
    next g =>
      change i+1=j at g
      exact join y r (v.le.trans z) (le_of_eq (congrArg (w*·) g.symm)) (z.trans t.le)
    next g =>
      change i+1≠j at g
      exact join (join y (center x p (lt_of_le_of_ne q g)) v.le le_rfl z)
        r (v.le.trans z) le_rfl t.le


theorem address (x : Keys) (h : b≤w) (a : ℕ) :
    (mask (stack x b)) >>> a < 2^w := by
  apply lt_of_le_of_lt (Nat.shiftRight_le _ _)
  by_cases e : mask (stack x b)=0
  · rw [e]; exact Nat.two_pow_pos _
  exact (Nat.log2_lt e).mp (((suffix x b).2 _ |>.mp ((bit _ _).mp (Nat.testBit_log2 e))).2.1.trans_le h)

def width (n : ℕ) := Nat.log 2 n + 1
def padded (n : ℕ) := width n * (n / width n + 1)
def budget (n : ℕ) := 2*padded n + padded n + 2^(width n) + (n+1)
def probes (w a b : ℕ) :=
  if a/w=(b-1)/w then 2 else 4 + (if a/w+1=(b-1)/w then 0 else 3) + 6

theorem linear (e : 0<n) : budget n ≤ 9*n+1 ∧ n < 2^(width n) := by
  have l : width n ≤ n := Nat.log_lt_self 2 e.ne'
  have z : padded n ≤ 2*n := by
    unfold padded
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le n (width n)
    omega
  have u : 2^(width n) ≤ 2*n := by
    unfold width; rw [pow_succ]; have := Nat.pow_log_le_self 2 e.ne'; omega
  exact ⟨by unfold budget; omega,Nat.lt_pow_succ_log_self (by decide) n⟩

theorem constant (x : Keys) (n : ℕ) (l : a<b) :
    Best x a b (query x (width n) a b) ∧ probes (width n) a b ≤ 13 := by
  exact ⟨rmq x (Nat.succ_pos _) l,by unfold probes; split_ifs <;> omega⟩

open Lifting
variable {p : Row n} {d : Fin n → ℕ} {root y z u : Fin n} {v : ℕ → Fin n}

def Step (p : Row n) (y z : Fin n) := p y=z ∨ p z=y

theorem across (h : Rooted p d root) (a : ancestor p y u) (e : Step p y z)
    (l : d u ≤ d z) : ancestor p z u := by
  rcases e with rfl|rfl
  · have q := (h.ancestor_depth a).2
    by_cases j : d y=0
    · rw [(h.zero y).mp j,h.root]
      rwa [← (h.zero y).mp j]
    rw [h.step] at l
    have r : d y-d u=(d y-d u-1)+1 := by omega
    rw [r,Function.iterate_succ_apply] at q
    exact ⟨_,q⟩
  exact ancestor.trans ⟨1,rfl⟩ a

/-- A DFS Euler list as input. Successive positions traverse a tree edge.
The occurrences inside each rooted subtree form an interval. -/
structure Tour (p : Row n) (v : ℕ → Fin n) (m : ℕ) : Prop where
  edge : ∀ i, i+1<m → Step p (v i) (v (i+1))
  interval : ∀ i k j, i≤k → k≤j → j<m → ∀ u,
    ancestor p (v i) u → ancestor p (v j) u → ancestor p (v k) u

theorem range_lca (h : Rooted p d root) (t : Tour p v m) (_l : a≤b) (r : b<m)
    (q : Best (d ∘ v) a (b+1) k) : Lowest p (v a) (v b) (v k) := by
  obtain ⟨s,u,f⟩ := q
  have left (i : ℕ) (e : a≤i) (g : i≤k) : ancestor p (v i) (v k) := by
    generalize z : k-i=j
    induction j generalizing i with
    | zero => rw [show i=k by omega]; exact ⟨0,rfl⟩
    | succ j ih =>
      have d := t.edge i (by omega)
      exact across h (ih (i+1) (by omega) (by omega) (by omega)) (Or.symm d)
        (f i e (by omega))
  have right (i : ℕ) (e : k≤i) (g : i≤b) : ancestor p (v i) (v k) := by
    induction i, e using Nat.le_induction with
    | base => exact ⟨0,rfl⟩
    | succ i e ih => exact across h (ih (by omega)) (t.edge _ (by omega)) (f _ (by omega) (by omega))
  exact ⟨left _ le_rfl s,right _ (by omega) le_rfl,t.interval a k b s (by omega) r⟩

theorem lca (h : Rooted p d root) (t : Tour p v m) (l : a≤b) (r : b<m) :
    Lowest p (v a) (v b) (v (query (d ∘ v) (width m) a (b+1))) ∧
    budget m ≤ 9*m+1 ∧ probes (width m) a (b+1) ≤ 13 := by
  obtain ⟨q,z⟩ := constant (d ∘ v) m (show a<b+1 by omega)
  exact ⟨range_lca h t l r q,(linear (by omega : 0<m)).1,z⟩
end AlgorithmAnalysis.StaticMin
