module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import Mathlib.Order.WithBot
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
/-! A recursive cut-value tree for symmetric integral networks. The tree
stores just its weighted links. The claim concerns path minima. We do not
require that deleting the minimizing edge returns a minimum cut. -/
namespace AlgorithmAnalysis.CutValues
open Flow Finset
variable {n : ℕ} {c : Mat n} {s t x y : Fin n} {a : Side n} {k : ℤ}

def Sym (c : Mat n) := ∀ i j, c i j = c j i

def flip (a : Side n) : Side n := fun i => !a i

theorem flip_cut (h : Sym c) (a : Side n) : cut c (flip a) = cut c a := by
  unfold cut
  conv => lhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases e : a i <;> cases f : a j <;> simp [flip,e,f,h j i]

theorem submod (nn : ∀ i j, 0 ≤ c i j) (a b : Side n) :
    cut c (fun i => a i && b i) + cut c (fun i => a i || b i) ≤ cut c a + cut c b := by
  unfold cut
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  cases u : a i <;> cases v : b i <;> cases w : a j <;> cases r : b j <;> simp [u,v,w,r,nn]

def High (c : Mat n) (x y : Fin n) (k : ℤ) :=
  ∀ b, b x ≠ b y → k ≤ cut c b

theorem swap : High c x y k ↔ High c y x k :=
  ⟨fun p b e => p b (Ne.symm e),fun p b e => p b (Ne.symm e)⟩

theorem chain (p : High c x s k) (q : High c s y k) : High c x y k := by
  intro b e
  by_cases h : b x = b s
  · exact q b (h ▸ e)
  exact p b h

def Minimum (c : Mat n) (s t : Fin n) (a : Side n) :=
  Flow.Sep s t a ∧ High c s t (cut c a)

theorem optimum {r : Result n} (h : Sym c) (o : Optimal c s t r) :
    Minimum c s t r.side := by
  refine ⟨o.2.1,fun b e => ?_⟩
  cases u : b s <;> cases v : b t
  · simp [u,v] at e
  · rw [← flip_cut h b]
    exact o.2.2.2.2 _ (by simp [Flow.Sep,flip,u,v])
  · exact o.2.2.2.2 _ ⟨u,v⟩
  · simp [u,v] at e

theorem complement (h : Sym c) (m : Minimum c s t a) : Minimum c t s (flip a) := by
  refine ⟨by simp [Flow.Sep,flip,m.1.1,m.1.2],?_⟩
  rw [flip_cut h,swap]
  exact m.2

theorem uncross (nn : ∀ i j, 0 ≤ c i j) (h : Sym c) (m : Minimum c s t a)
    (ax : a x = true) (ay : a y = false) (u : High c x y k) : High c x s k := by
  have ka := u a (by simp [ax,ay])
  have lemma1 (b : Side n) (bx : b x = true) (bs : b s = false) : k ≤ cut c b := by
    cases bt : b t
    · have i := u (fun i => a i && b i) (by simp [ax,ay,bx])
      have j := m.2 (fun i => a i || b i) (by simp [m.1.1,m.1.2,bt])
      have q := submod nn a b
      omega
    · exact ka.trans (m.2 b (by simp [bs,bt]))
  intro b e
  cases bx : b x <;> cases bs : b s
  · simp [bx,bs] at e
  · rw [← flip_cut h b]
    exact lemma1 _ (by simp [flip,bx]) (by simp [flip,bs])
  · exact lemma1 _ bx bs
  · simp [bx,bs] at e

theorem crossing (nn : ∀ i j, 0 ≤ c i j) (h : Sym c) (m : Minimum c s t a)
    (ax : a x = true) (ay : a y = false) :
    High c x y k ↔ High c x s k ∧ k ≤ cut c a ∧ High c y t k := by
  constructor
  · intro u
    exact ⟨uncross nn h m ax ay u,u a (by simp [ax,ay]),
      uncross nn h (complement h m) (by simp [flip,ay]) (by simp [flip,ax]) (swap.mp u)⟩
  · rintro ⟨p,q,r⟩
    exact chain p (chain (fun b e => q.trans (m.2 b e)) (swap.mp r))

inductive Links (n : ℕ)
  | vertex (x : Fin n)
  | link (l r : Links n) (weight : ℤ)

open Links

def root : Links n → Fin n
  | vertex i => i
  | link l _ _ => root l

def contains : Links n → Fin n → Bool
  | vertex i, j => i == j
  | link l r _, j => contains l j || contains r j

/-- A link joins the two subtree roots. The diagonal uses the empty minimum. -/
def query : Links n → Fin n → Fin n → WithTop ℤ
  | vertex _, _, _ => ⊤
  | link l r w, i, j =>
    if contains l i then
      if contains l j then query l i j
      else min (query l i (root l)) (min (w : WithTop ℤ) (query r j (root r)))
    else if contains l j then min (query l j (root l)) (min (w : WithTop ℤ) (query r i (root r)))
      else query r i j

def Tree : Links n → Prop
  | vertex _ => True
  | link l r _ => Tree l ∧ Tree r ∧ ∀ i, contains l i = true → contains r i = false


structure Output (n : ℕ) where
  tree : Links n
  calls : ℕ
  probes : ℕ

/-- Each split uses one verified flow and creates one link. The two list
filters deliberately charge two side reads per remaining vertex. -/
def build (c : Mat n) (s : Fin n) : List (Fin n) → Output n
  | [] => ⟨vertex s,0,0⟩
  | t::xs =>
    let o := (shortestFlow c s t).1
    let l := build c s (xs.filter o.side)
    let r := build c t (xs.filter (fun i => !o.side i))
    ⟨link l.tree r.tree (cut c o.side),l.calls+r.calls+1,l.probes+r.probes+2*xs.length⟩
termination_by xs => xs.length
decreasing_by all_goals simp_wf; apply Nat.lt_succ_of_le; apply (List.length_filter_le _ _).trans; simp

def links : Links n → ℕ
  | vertex _ => 0
  | link l r _ => links l + links r + 1

structure Spec (c : Mat n) (s : Fin n) (xs : List (Fin n)) (o : Output n) : Prop where
  tree : Tree o.tree
  top : root o.tree = s
  cover : ∀ i, contains o.tree i = true ↔ i ∈ s::xs
  answer : ∀ i j, i ∈ s::xs → j ∈ s::xs → ∀ k : ℤ, (k : WithTop ℤ) ≤ query o.tree i j ↔ High c i j k
  flows : o.calls = xs.length
  edges : links o.tree = o.calls
  tests : o.probes + xs.length ≤ xs.length^2

variable {l r : Output n} {xs : List (Fin n)}

theorem split_spec (nn : ∀ i j, 0 ≤ c i j) (h : Sym c) (m : Minimum c s t a)
    (L : Spec c s (xs.filter a) l) (R : Spec c t (xs.filter (fun i => !a i)) r) :
    Spec c s (t::xs)
      ⟨link l.tree r.tree (cut c a),l.calls+r.calls+1,l.probes+r.probes+2*xs.length⟩ := by
  have left (i) : contains l.tree i = true ↔ i ∈ s::t::xs ∧ a i = true := by
    rw [L.cover]
    simp only [List.mem_cons,List.mem_filter]
    constructor
    · rintro (rfl|⟨u,b⟩)
      · exact ⟨Or.inl rfl,m.1.1⟩
      exact ⟨Or.inr (Or.inr u),b⟩
    · rintro ⟨e,b⟩
      rcases e with rfl|rfl|e
      · exact Or.inl rfl
      · simp [m.1.2] at b
      exact Or.inr ⟨e,b⟩
  have right (i) : contains r.tree i = true ↔ i ∈ s::t::xs ∧ a i = false := by
    rw [R.cover]
    simp only [List.mem_cons,List.mem_filter,Bool.not_eq_true']
    constructor
    · rintro (rfl|⟨u,b⟩)
      · exact ⟨Or.inr (Or.inl rfl),m.1.2⟩
      exact ⟨Or.inr (Or.inr u),b⟩
    · rintro ⟨e,b⟩
      rcases e with rfl|rfl|e
      · simp [m.1.1] at b
      · exact Or.inl rfl
      exact Or.inr ⟨e,b⟩
  have len : (xs.filter a).length + (xs.filter (fun i => !a i)).length = xs.length := by
    clear left right L R
    induction xs with
    | nil => simp
    | cons i xs ih => cases b : a i <;> simp [b] <;> omega
  constructor
  · refine ⟨L.tree,R.tree,fun i hi => ?_⟩
    have b := ((left i).mp hi).2
    exact Bool.eq_false_iff.mpr fun e => by have j := ((right i).mp e).2; simp [b] at j
  · exact L.top
  · intro i
    simp only [contains,Bool.or_eq_true,left,right]
    cases a i <;> simp
  · intro i j hi hj k
    have lp (p) (hp : p ∈ s::t::xs) (b : a p = true) :=
      (L.cover p).mp ((left p).mpr ⟨hp,b⟩)
    have rp (p) (hp : p ∈ s::t::xs) (b : a p = false) :=
      (R.cover p).mp ((right p).mpr ⟨hp,b⟩)
    have g (i j) (hi : i ∈ s::t::xs) (hj : j ∈ s::t::xs)
        (u : a i = true) (v : a j = false) :
        (k : WithTop ℤ) ≤ min (query l.tree i (root l.tree))
          (min (cut c a : WithTop ℤ) (query r.tree j (root r.tree))) ↔ High c i j k := by
      rw [L.top,R.top,le_min_iff,le_min_iff,
        L.answer _ _ (lp i hi u) (by simp),R.answer _ _ (rp j hj v) (by simp),
        WithTop.coe_le_coe,crossing nn h m u v]
    dsimp only
    rw [query]
    simp only [left,hi,hj,true_and]
    cases u : a i <;> cases v : a j <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact R.answer i j (rp i hi u) (rp j hj v) k
    · rw [swap]; exact g j i hj hi v u
    · exact g i j hi hj u v
    · exact L.answer i j (lp i hi u) (lp j hj v) k
  · simp [L.flows,R.flows,len]
  · simp [links,L.edges,R.edges]
  · have l1 := L.tests
    have r1 := R.tests
    dsimp only
    rw [List.length_cons,← len]
    rw [pow_two] at l1 r1
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega


theorem construction (nn : ∀ i j, 0 ≤ c i j) (h : Sym c)
    (s : Fin n) (xs : List (Fin n)) (d : (s::xs).Nodup) : Spec c s xs (build c s xs) := by
  cases xs with
  | nil =>
    rw [build]
    refine ⟨trivial,rfl,fun i => by simp only [contains,beq_iff_eq,List.mem_singleton]; exact eq_comm,?_,rfl,rfl,by simp⟩
    intro i j p q k
    simp only [List.mem_singleton] at p q
    simp [query,High,p,q]
  | cons t xs =>
    let a := (shortestFlow c s t).1.side
    obtain ⟨sn,d⟩ := List.nodup_cons.mp d
    obtain ⟨tn,d⟩ := List.nodup_cons.mp d
    have st : s≠t := fun e => sn (by simp [e])
    have m : Minimum c s t a := optimum h (edmonds_karp nn st).1
    have L := construction nn h s (xs.filter a) (List.nodup_cons.mpr
      ⟨fun e => sn (List.mem_cons.mpr (Or.inr (List.mem_filter.mp e).1)),d.filter _⟩)
    have R := construction nn h t (xs.filter (fun i => !a i)) (List.nodup_cons.mpr
      ⟨fun e => tn (List.mem_filter.mp e).1,d.filter _⟩)
    rw [build]
    exact split_spec nn h m L R
termination_by xs.length
decreasing_by all_goals subst_vars; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def allPairs (c : Mat n) (s : Fin n) := build c s ((List.finRange n).erase s)

theorem all_pairs (nn : ∀ i j, 0 ≤ c i j) (h : Sym c) (s : Fin n) :
    let o := allPairs c s
    Tree o.tree ∧ (∀ i, contains o.tree i = true) ∧ o.calls = n-1 ∧
      links o.tree = n-1 ∧ o.probes + (n-1) ≤ (n-1)^2 ∧
      ∀ i j, i ≠ j → query o.tree i j = (cut c (shortestFlow c i j).1.side : WithTop ℤ) := by
  have d : (s::((List.finRange n).erase s)).Nodup := by
    have v := List.nodup_finRange n
    exact List.nodup_cons.mpr ⟨v.not_mem_erase,v.erase s⟩
  have p := construction nn h s _ d
  have e : ((List.finRange n).erase s).length = n-1 := by simp [List.length_erase_of_mem]
  have all (i) : i ∈ s::((List.finRange n).erase s) := by by_cases q : i=s <;> simp [q,List.mem_erase_of_ne]
  refine ⟨p.tree,fun i => (p.cover i).mpr (all i),p.flows.trans e,
    p.edges.trans (p.flows.trans e),by rw [← e]; exact p.tests,?_⟩
  intro i j ij
  let a := (shortestFlow c i j).1.side
  have m : Minimum c i j a := optimum h (edmonds_karp nn ij).1
  have u := p.answer i j (all i) (all j)
  apply le_antisymm _ ((u _).mpr m.2)
  change query (build c s _).tree i j ≤ (cut c a : WithTop ℤ)
  by_contra! b
  have q : (↑(cut c a+1) : WithTop ℤ) ≤ query (build c s ((List.finRange n).erase s)).tree i j := by
    generalize query (build c s ((List.finRange n).erase s)).tree i j = w at b ⊢
    cases w with
    | top => exact le_top
    | coe w => rw [WithTop.coe_lt_coe] at b; rw [WithTop.coe_le_coe]; omega
  have := (u _).mp q a (by simp [m.1.1,m.1.2])
  omega

end AlgorithmAnalysis.CutValues
