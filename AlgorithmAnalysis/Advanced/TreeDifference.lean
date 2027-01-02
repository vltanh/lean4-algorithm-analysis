module
public import AlgorithmAnalysis.Advanced.Preorder

/-!
# How many paths pass through a vertex?

Each request marks its endpoints positively, its lowest common ancestor
and the parent of that ancestor negatively. A sentinel absorbs the last
mark when the common ancestor is the root. One scan converts subtree
totals of the differences into constant-read path counts.
-/
@[expose] public section
namespace AlgorithmAnalysis.TreeDifference
open Lifting RangeSums Measured Finset
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z v : Fin n} {a : Times n}

/-- The vertex is between an endpoint and the common ancestor, inclusively. -/
def On (p : Row n) (x y v : Fin n) :=
  ∃ z, Lowest p x y z ∧ (ancestor p x v ∨ ancestor p y v) ∧ ancestor p v z

open scoped Classical in
noncomputable def count (p : Row n) (q : List (Fin n × Fin n)) (v : Fin n) :=
  (q.map fun e => if On p e.1 e.2 v then (1 : ℤ) else 0).sum

private theorem on_iff (h : Rooted p d r) (l : Lowest p x y z) :
    On p x y v ↔ (ancestor p x v ∨ ancestor p y v) ∧ ¬ (ancestor p z v ∧ z ≠ v) := by
  constructor
  · rintro ⟨u,t,e,b⟩
    obtain rfl := t.unique h l
    exact ⟨e,fun ⟨u,nv⟩ => nv (h.antisymm u b)⟩
  · rintro ⟨e,f⟩
    refine ⟨z,l,e,?_⟩
    have s : ancestor p v z ∨ ancestor p z v :=
      e.elim (fun c => h.chain c l.1) (fun c => h.chain c l.2.1)
    rcases s with b|b
    · exact b
    · have := not_not.mp (fun ne => f ⟨b,ne⟩)
      subst v; exact b

def sentinel (p : Row n) (r : Fin n) (a : Times n) (z : Fin n) :=
  if z = r then n else a.enter (p z)

def mark (p : Row n) (r : Fin n) (a : Times n) (x y z : Fin n) (b : Array ℤ) :=
  (increment b (a.enter x) 1).bind fun c =>
  (increment c (a.enter y) 1).bind fun e =>
  (increment e (a.enter z) (-1)).bind fun f =>
  increment f (sentinel p r a z) (-1)

private theorem total_change {b : Array ℤ} {i l u : ℕ} (ok : i < b.size) (δ : ℤ)
    (lu : l ≤ u) :
    (∑ j ∈ Ico l u, readArray (increment b i δ).value j) =
      (∑ j ∈ Ico l u, readArray b j) + if l ≤ i ∧ i < u then δ else 0 := by
  rw [increment_spec b ok,sum_Ico_eq_sub _ lu,sum_Ico_eq_sub _ lu,sum_bump,sum_bump]
  split_ifs <;> omega

open scoped Classical in
theorem mark_spec (h : Rooted p d r) (s : Tour p a) (low : Lowest p x y z)
    (b : Array ℤ) (sz : b.size = n+1) :
    let q := mark p r a x y z b
    q.cost = 4 ∧ q.value.size = n+1 ∧ ∀ v,
      (∑ j ∈ Ico (a.enter v) (a.leave v), readArray q.value j) =
      (∑ j ∈ Ico (a.enter v) (a.leave v), readArray b j) +
        if On p x y v then 1 else 0 := by
  refine ⟨rfl,by simp [mark,Measured.bind,increment,tick,sz],fun v => ?_⟩
  have g : sentinel p r a z ≤ n := by
    unfold sentinel
    split
    · exact le_rfl
    · exact (s.lt _).le
  have eq : (a.enter v ≤ sentinel p r a z ∧ sentinel p r a z < a.leave v) ↔
      (ancestor p z v ∧ z ≠ v) := by
    rw [← h.parent_iff]
    by_cases e : z = r
    · simp [sentinel,e,not_lt.mpr (s.bound v)]
    · simp [sentinel,e,s.contains]
  simp only [mark,Measured.bind]
  have add_size (arr : Array ℤ) (i : ℕ) (δ : ℤ) :
      (increment arr i δ).value.size = arr.size := by simp [increment,tick]
  have inside := (s.inside v).le
  rw [total_change (by rw [add_size,add_size,add_size,sz]; omega) _ inside,
    total_change (by rw [add_size,add_size,sz]; exact (s.lt _).trans_le (Nat.le_succ _)) _ inside,
    total_change (by rw [add_size,sz]; exact (s.lt _).trans_le (Nat.le_succ _)) _ inside,
    total_change (by rw [sz]; exact (s.lt _).trans_le (Nat.le_succ _)) _ inside]
  simp only [eq,← s.contains,on_iff h low,low.above]
  split_ifs <;> first | omega | grind

inductive Event | table | test | write | add | read

def applyAll (p : Row n) (d : Fin n → ℕ) (r : Fin n) (a : Times n) (rows : List (Row n)) :
    List (Fin n × Fin n) → Array ℤ → Measured Event (Array ℤ)
  | [],b => .pure b
  | (x,y)::q,b =>
    ((lca p d rows x y).reprice Event 1).bind fun z =>
    ((mark p r a x y z b).reprice Event 1).bind fun c =>
    applyAll p d r a rows q c

theorem updates (h : Rooted p d r) (s : Tour p a) (q : List (Fin n × Fin n))
    (b : Array ℤ) (sz : b.size = n+1) :
    let k := Nat.clog 2 n
    let z := applyAll p d r a (Lifting.build p k).value q b
    z.cost ≤ q.length*(3*k+5) ∧ z.value.size = n+1 ∧ ∀ v,
      (∑ j ∈ Ico (a.enter v) (a.leave v), readArray z.value j) =
      (∑ j ∈ Ico (a.enter v) (a.leave v), readArray b j) + count p q v := by
  classical
  induction q generalizing b with
  | nil => simp [applyAll,Measured.pure,count,sz]
  | cons e q ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨le,l⟩ := lca_clog h x y
    obtain ⟨mc,ms,mv⟩ := mark_spec h s l b sz
    obtain ⟨uc,us,uv⟩ := ih _ ms
    simp only [applyAll,Measured.bind,Measured.reprice,one_mul,List.length_cons,Nat.succ_mul q.length,mc]
    refine ⟨by omega,us,fun v => ?_⟩
    rw [uv,mv]
    simp [count,Int.add_assoc]

def index (p : Row n) (d : Fin n → ℕ) (r : Fin n) (a : Times n)
    (q : List (Fin n × Fin n)) :=
  ((Lifting.build p (Nat.clog 2 n)).reprice Event 1).bind fun rows =>
  (applyAll p d r a rows q (empty n)).bind fun b =>
  (scan (readArray b) n).reprice Event 1

def lookup (a : Times n) (b : Array ℤ) (v : Fin n) := query b (a.enter v) (a.leave v)

theorem index_spec (h : Rooted p d r) (s : Tour p a) (q : List (Fin n × Fin n)) :
    let k := Nat.clog 2 n
    let z := index p d r a q
    z.cost ≤ k*n + q.length*(3*k+5) + n ∧
    ∀ v, lookup a z.value v = ⟨count p q v,2⟩ := by
  obtain ⟨c,_,valid⟩ := updates h s q (empty n) (empty_spec n).1
  let b := (applyAll p d r a (Lifting.build p (Nat.clog 2 n)).value q (empty n)).value
  obtain ⟨tab,cp⟩ := scan_spec (readArray b) n
  have cb := (Lifting.build_spec p (Nat.clog 2 n)).1
  simp only [index,Measured.bind,Measured.reprice,one_mul,cb]
  refine ⟨Nat.add_le_add_left (Nat.add_le_add_right c _) _ |>.trans ?_,?_⟩
  · dsimp [b] at cp; omega
  intro v
  obtain ⟨z,k⟩ := tab.query_spec (s.inside v).le (s.bound v)
  have zero : (∑ j ∈ Ico (a.enter v) (a.leave v), readArray (empty n) j) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [empty,readArray,Array.getElem?_replicate]
    split <;> rfl
  have sum := valid v
  rw [zero,zero_add] at sum
  change query (scan (readArray b) n).value (a.enter v) (a.leave v) = _
  change (∑ j ∈ Ico (a.enter v) (a.leave v), readArray b j) = _ at sum
  rw [← sum,← z,← k]

end AlgorithmAnalysis.TreeDifference
