module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

/-! Lower hulls. A support test asks whether the line of slope t
through p lies below every site. Negating heights gives upper hulls.
The stack lists processed sites in decreasing abscissa. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.PlanarHull
abbrev P := ℝ × ℝ
variable {a b c p : P} {m t : ℝ} {s l r : List P}

def value (a : P) (t : ℝ) := a.2 - t*a.1
def slope (b a : P) := (a.2-b.2)/(a.1-b.1)
def below (p : P) (t : ℝ) (s : List P) := ∀ z∈s, value p t ≤ value z t

theorem left (e : b.1 < a.1) : value b t ≤ value a t ↔ t ≤ slope b a := by
  rw [slope,le_div_iff₀ (sub_pos.mpr e)]
  unfold value
  constructor <;> intro h <;> linarith

theorem right (e : b.1 < a.1) : value a t ≤ value b t ↔ slope b a ≤ t := by
  rw [slope,div_le_iff₀ (sub_pos.mpr e)]
  unfold value
  constructor <;> intro h <;> linarith

theorem meeting (e : b.1 < a.1) : value a (slope b a) = value b (slope b a) :=
  le_antisymm ((right e).mpr le_rfl) ((left e).mpr le_rfl)

def chain : List P → Prop
  | [] => True
  | [_] => True
  | a::b::r => b.1 < a.1 ∧ (∀ c u, r=c::u → slope c b < slope b a) ∧ chain (b::r)

theorem tail (q : chain (a::r)) : chain r := by
  cases r with
  | nil => trivial
  | cons b r => exact q.2.2

theorem right_side (q : chain (a::b::r)) (e : slope b a ≤ t) :
    below a t (b::r) := by
  induction r generalizing a b with
  | nil => simpa [below] using (right q.1).mpr e
  | cons c r ih =>
    intro z h
    have g := (right q.1).mpr e
    rcases List.mem_cons.mp h with rfl|h
    · exact g
    exact g.trans (ih q.2.2 ((q.2.1 c r rfl).le.trans e) z h)

theorem suffix (l : List P) (q : chain (l++r)) : chain r := by
  induction l with
  | nil => exact q
  | cons _ _ ih => exact ih (tail q)

theorem initial (r : List P) (q : chain (l++r)) : chain l := by
  induction l with
  | nil => trivial
  | cons a s ih =>
    have g := ih (tail q)
    cases s with
    | nil => trivial
    | cons b s =>
      change chain (a::b::(s++r)) at q
      refine ⟨q.1,?_,g⟩
      rintro c u rfl
      exact q.2.1 c _ rfl

theorem left_side (l : List P) (q : chain (l++a::b::r)) (e : t ≤ slope b a) :
    below b t (l++[a]) := by
  induction l with
  | nil => simpa [below] using (left q.1).mpr e
  | cons c l ih =>
    change chain (c::(l++a::b::r)) at q
    have I := ih (tail q)
    have aux (u : List P) (d : P) (w : chain (d::(u++a::b::r))) :
        ∃ z∈u++[a], value z t ≤ value d t := by
      induction u generalizing d with
      | nil =>
        exact ⟨a,by simp,(left w.1).mpr (e.trans (w.2.1 b r rfl).le)⟩
      | cons f v j =>
        change chain (d::f::(v++a::b::r)) at w
        obtain ⟨z,hz,h⟩ := j f w.2.2
        have step : ∀ (u : List P) (d z : P), chain (d::z::(u++a::b::r)) →
            t ≤ slope z d := by
          intro u
          induction u with
          | nil =>
            intro d z v
            exact (e.trans (v.2.2.2.1 b r rfl).le).trans (v.2.1 a _ rfl).le
          | cons y u ih =>
            intro d z v
            exact (ih z y v.2.2).trans (v.2.1 y _ rfl).le
        exact ⟨z,List.mem_cons_of_mem _ hz,h.trans ((left w.1).mpr (step v d f w))⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · obtain ⟨z,hz,h⟩ := aux l _ q
      exact (I z hz).trans h
    exact I z hz

def push (c : P) : List P → List P
  | [] => [c]
  | [a] => [c,a]
  | a::b::r => if slope b a < slope a c then c::a::b::r else push c (b::r)

def sorted (s : List P) := s.Pairwise fun a b => b.1 < a.1

theorem stack (c : P) (s : List P) (q : chain s) (o : sorted (c::s)) :
    chain (push c s) ∧ sorted (push c s) ∧ (∀ p t, below p t (push c s) ↔ below p t (c::s)) ∧
    (∀ z ∈ push c s, z ∈ c::s) := by
  cases s with
  | nil => simp [push,chain,sorted]
  | cons a s =>
    cases s with
    | nil =>
      have e : a.1<c.1 := (List.pairwise_cons.mp o).1 a (by simp)
      simp [push,chain,e,o]
    | cons b r =>
      obtain ⟨g,h⟩ := List.pairwise_cons.mp o
      have e := g a (by simp)
      rw [push]
      split
      next m =>
        refine ⟨⟨e,?_,q⟩,o,fun _ _ => Iff.rfl,fun _ i => i⟩
        rintro z u w
        cases w
        exact m
      next m =>
        have o' : sorted (c::b::r) := List.pairwise_cons.mpr
          ⟨fun z i => g z (List.mem_cons_of_mem _ i),(List.pairwise_cons.mp h).2⟩
        obtain ⟨u,v,w,j⟩ := stack c (b::r) q.2.2 o'
        refine ⟨u,v,?_,fun z i => ?_⟩
        · intro p t
          rw [w]
          have k : value c t ≤ value a t ∨ value b t ≤ value a t := by
            rw [right e,left q.1]
            exact (le_total (slope a c) t).imp_right fun f => f.trans (le_of_not_gt m)
          simp only [below,List.forall_mem_cons]
          exact ⟨fun x => ⟨x.1,k.elim x.1.trans x.2.1.trans,x.2⟩,fun x => ⟨x.1,x.2.2⟩⟩
        have := j z i
        simp only [List.mem_cons] at this ⊢
        tauto
termination_by s.length
decreasing_by subst_vars; simp


def tests (c : P) : List P → ℕ
  | [] | [_] => 0
  | a::b::r => if slope b a < slope a c then 1 else 1 + tests c (b::r)

theorem popping (c : P) (s : List P) :
    tests c s + (push c s).length ≤ s.length+2 := by
  induction s using tests.induct c with
  | case1 | case2 => simp [tests,push]
  | case3 a b r h => simp [tests,push,h]; omega
  | case4 a b r h ih => simp [tests,push,h]; simp only [List.length_cons] at ih; omega

def scan : List P → List P
  | [] => []
  | c::s => push c (scan s)

def cost : List P → ℕ
  | [] => 0
  | c::s => cost s + tests c (scan s)

theorem graham (o : sorted s) : chain (scan s) ∧ sorted (scan s) ∧
    (∀ p t, below p t (scan s) ↔ below p t s) ∧ (∀ z∈scan s, z∈s) ∧
    cost s + (scan s).length ≤ 2*s.length := by
  induction s with
  | nil => simp [scan,chain,sorted,cost]
  | cons c s ih =>
    obtain ⟨g,h⟩ := List.pairwise_cons.mp o
    obtain ⟨q,u,v,j,d⟩ := ih h
    obtain ⟨a,b,e,f⟩ := stack c _ q (List.pairwise_cons.mpr ⟨fun z hz => g z (j z hz),u⟩)
    simp only [scan,cost,List.length_cons]
    refine ⟨a,b,?_,?_,by have := popping c (scan s); omega⟩
    · intro p t
      rw [e]
      simp only [below,List.forall_mem_cons]
      exact and_congr_right fun _ => v p t
    intro z hz
    exact List.mem_cons.mpr ((List.mem_cons.mp (f z hz)).imp_right (j z))

theorem interpolate {u : ℝ} (h : m ≤ t) (e : t ≤ u)
    (a : value p m ≤ value b m) (c : value p u ≤ value b u) :
    value p t ≤ value b t := by
  unfold value at *
  rcases le_total p.1 b.1 with l|l
  · linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr l)]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]

open scoped Classical
def pick (p : P) (m : ℝ) (a b : P) :=
  slope b a < m ∨ value p (slope b a) ≤ value a (slope b a)

theorem partition (q : chain ((l++[a])++b::r))
    (e : below p m ((l++[a])++b::r)) (g : m ≤ t) :
    below p t ((l++[a])++b::r) ↔
      if _ : pick p m a b then below p t (l++[a]) else below p t (b::r) := by
  have w : chain (l++a::b::r) := by simpa using q
  have z := suffix l w
  have c := meeting z.1
  have B : ∀ x∈b::r, x∈(l++[a])++b::r := fun _ h => List.mem_append_right _ h
  have A : ∀ x∈l++[a], x∈(l++[a])++b::r := fun _ h => List.mem_append_left _ h
  split
  next h =>
    refine ⟨fun d x i => d _ (A x i),?_⟩
    intro d x i
    rcases List.mem_append.mp i with i|i
    · exact d x i
    rcases le_total (slope b a) t with u|u
    · exact (d a (by simp)).trans (right_side z u x i)
    have f := h.resolve_left (not_lt_of_ge (g.trans u))
    exact interpolate g u (e x (B x i)) (f.trans (right_side z le_rfl x i))
  next h =>
    refine ⟨fun d x i => d _ (B x i),?_⟩
    intro d x i
    rcases List.mem_append.mp i with i|i
    · have v := d b (by simp)
      have k : t ≤ slope b a := by
        by_contra! y
        have r : m ≤ slope b a := le_of_not_gt (fun u => h (.inl u))
        exact h (.inr ((interpolate r y.le (e b (B _ (by simp))) v).trans_eq c.symm))
      exact v.trans (left_side l w k x i)
    exact d _ i


def half (p : P) (m : ℝ) (s : List P) :=
  let L := s.take (s.length/2)
  let R := s.drop (s.length/2)
  match L.getLast?, R.head? with
  | some a, some b => if pick p m a b then L else R
  | _,_ => s

theorem halve (q : chain s) (e : below p m s) :
    let w := half p m s
    chain w ∧ (∀ x∈w, x∈s) ∧ (∀ t, m ≤ t → (below p t s ↔ below p t w)) ∧
      2*w.length ≤ s.length+1 := by
  let L := s.take (s.length/2)
  let R := s.drop (s.length/2)
  have l : L.length = s.length/2 := by simp [L]; omega
  have r : R.length = s.length-s.length/2 := by simp [R]
  have d : L++R=s := List.take_append_drop ..
  by_cases h : s.length < 2
  · have v : L=[] := List.length_eq_zero_iff.mp (by omega)
    have w : half p m s = s := by simp [half,show s.take (s.length/2)=[] from v]
    rw [w]
    exact ⟨q,fun _ i => i,fun _ _ => Iff.rfl,by omega⟩
  have u : L ≠ [] := fun a => by rw [a,List.length_nil] at l; omega
  have v : R ≠ [] := fun a => by rw [a,List.length_nil] at r; omega
  have aux (L R : List P) (d : L++R=s) (u : L ≠ []) (v : R ≠ [])
      (l : L.length=s.length/2) (r : R.length=s.length-s.length/2) :
      let w := match L.getLast?, R.head? with
        | some a, some b => if pick p m a b then L else R
        | _,_ => s
      chain w ∧ (∀ x∈w, x∈s) ∧ (∀ t, m ≤ t → (below p t s ↔ below p t w)) ∧
        2*w.length ≤ s.length+1 := by
    induction L using List.reverseRecOn with
    | nil => contradiction
    | append_singleton L a _ =>
      cases R with
      | nil => contradiction
      | cons b R =>
        rw [← d] at q e l r ⊢
        simp only [List.getLast?_concat,List.head?_cons]
        by_cases z : pick p m a b
        · rw [ite_eq_left z]
          refine ⟨initial _ q,fun _ i => List.mem_append_left _ i,?_,by omega⟩
          intro t g
          simpa only [dite_eq_left z,ite_eq_left z] using partition q e g
        rw [ite_eq_right z]
        refine ⟨suffix _ q,fun _ i => List.mem_append_right _ i,?_,by omega⟩
        intro t g
        simpa only [dite_eq_right z,ite_eq_right z] using partition q e g
  exact aux L R d u v l r

def binary (p : P) (m : ℝ) : ℕ → List P → List P
  | 0,s => s
  | d+1,s => binary p m d (half p m s)

theorem tangent (q : chain s) (e : below p m s) (d : ℕ) (h : s.length ≤ 2^d) :
    let w := binary p m d s
    w.length ≤ 1 ∧ (∀ z∈w, z∈s) ∧ ∀ t, m ≤ t → (below p t s ↔ below p t w) := by
  induction d generalizing s with
  | zero => exact ⟨by simpa [binary] using h,fun _ i => i,fun _ _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨a,b,c,f⟩ := halve q e
    rw [pow_succ] at h
    obtain ⟨u,v,w⟩ := ih a ((c _ le_rfl).mp e) (by omega)
    exact ⟨u,fun z i => b _ (v z i),fun t g => (c t g).trans (w t g)⟩

def ahead (p : P) (s : List P) := s.toFinset.filter fun x => p.1 < x.1
def nextSlope (p : P) (s : List P) (u : (ahead p s).Nonempty) :=
  (ahead p s).inf' u (slope p)

theorem jarvis (e : below p m s) (u : (ahead p s).Nonempty) :
    m ≤ nextSlope p s u ∧
    (∀ t, m ≤ t → (below p t s ↔ t ≤ nextSlope p s u)) ∧
    ∃ a∈s, p.1 < a.1 ∧ value p (nextSlope p s u) = value a (nextSlope p s u) := by
  have first (t : ℝ) (g : below p t s) : t ≤ nextSlope p s u := by
    apply Finset.le_inf'
    intro z h
    obtain ⟨i,b⟩ := Finset.mem_filter.mp h
    exact (left b).mp (g _ (List.mem_toFinset.mp i))
  refine ⟨first m e,fun t h => ⟨first t,?_⟩,?_⟩
  · intro d z i
    rcases lt_or_ge p.1 z.1 with a|a
    · exact (left a).mpr (d.trans (Finset.inf'_le _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr i,a⟩)))
    have := e z i
    unfold value at *
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a)]
  obtain ⟨a,i,d⟩ := Finset.exists_mem_eq_inf' u (slope p)
  obtain ⟨w,b⟩ := Finset.mem_filter.mp i
  exact ⟨a,List.mem_toFinset.mp w,b,by rw [nextSlope,d]; exact (meeting b).symm⟩


def candidates (p : P) (m : ℝ) (d : ℕ) (groups : List (List P)) :=
  groups.flatMap fun s => binary p m d (scan s)

theorem compress (d : ℕ) (groups : List (List P))
    (o : ∀ s ∈ groups, sorted s ∧ s.length ≤ 2^d)
    (e : below p m groups.flatten) :
    (candidates p m d groups).length ≤ groups.length ∧
      ∀ t, m ≤ t → (below p t groups.flatten ↔ below p t (candidates p m d groups)) := by
  induction groups with
  | nil => simp [candidates]
  | cons s g ih =>
    obtain ⟨u,h⟩ := o _ (List.mem_cons_self ..)
    obtain ⟨a,_,v,_,b⟩ := graham u
    have sub (s r : List P) (t : ℝ) : below p t (s++r) ↔ below p t s ∧ below p t r := by
      exact ⟨fun h => ⟨fun z i => h z (List.mem_append_left _ i),fun z i => h z (List.mem_append_right _ i)⟩,fun h z i => (List.mem_append.mp i).elim (h.1 z) (h.2 z)⟩
    rw [List.flatten_cons,sub] at e
    obtain ⟨k,w⟩ := ih (fun x j => o x (List.mem_cons_of_mem _ j)) e.2
    have size : (scan s).length ≤ s.length := by
      clear * - s
      induction s with
      | nil => simp [scan]
      | cons a r ih =>
        have q (z : List P) : (push a z).length ≤ z.length+1 := by
          induction z using tests.induct a with
          | case1 | case2 => simp [push]
          | case3 x y z h => simp [push,h]
          | case4 x y z h ih => rw [push,ite_eq_right h]; simp only [List.length_cons] at *; omega
        rw [scan,List.length_cons]
        exact (q _).trans (Nat.succ_le_succ (ih))
    obtain ⟨c,_,j⟩ := tangent a ((v p m).mpr e.1) d (size.trans h)
    have D : candidates p m d (s::g) = binary p m d (scan s) ++ candidates p m d g := by
      simp [candidates]
    rw [D]
    refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
    intro t z
    rw [List.flatten_cons,sub,sub]
    exact and_congr ((v p t).symm.trans (j t z)) (w t z)

def trial (n h d : ℕ) :=
  n*(d+2) + min h (2^d) * (n/2^d+1) * (2*d+1)

theorem trial_cost {n h d : ℕ} (u : h ≤ n) (v : 1 ≤ d) : trial n h d ≤ 9*n*d := by
  have z : min h (2^d)*(n/2^d+1) ≤ 2*n := by
    rw [Nat.mul_add,Nat.mul_one]
    have i := (Nat.mul_le_mul_right (n/2^d) (min_le_right h _)).trans (Nat.mul_div_le _ _)
    have b := min_le_left h (2^d)
    omega
  unfold trial
  nlinarith [Nat.mul_le_mul_right (2*d+1) z]

def attempts (n h : ℕ) : ℕ → ℕ
  | 0 => trial n h 1
  | j+1 => attempts n h j + trial n h (2^(j+1))

theorem geometric {n h : ℕ} (u : h ≤ n) (j : ℕ) :
    attempts n h j + 9*n ≤ 18*n*2^j := by
  induction j with
  | zero =>
    rw [attempts,pow_zero]
    have := trial_cost u (d:=1) le_rfl
    omega
  | succ j ih =>
    rw [attempts]
    have := trial_cost u (d:=2^(j+1)) (by exact Nat.one_le_pow _ _ (by decide))
    rw [pow_succ] at this ⊢
    nlinarith

theorem chan {n h : ℕ} (u : h ≤ n) (j : ℕ) (last : ∀ i, j=i+1 → 2^(2^i)<h) :
    attempts n h j ≤ 36*n*(Nat.log 2 h+1) := by
  have a : 2^j ≤ 2*(Nat.log 2 h+1) := by
    cases j with
    | zero => simp; omega
    | succ i =>
      have := Nat.le_log_of_pow_le (b:=2) (by decide) (last i rfl).le
      rw [pow_succ]
      omega
  have q := Nat.mul_le_mul_left (18*n) a
  nlinarith [geometric u j]

end AlgorithmAnalysis.PlanarHull
