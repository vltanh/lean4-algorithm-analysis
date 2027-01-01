module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import Mathlib.Tactic.Linarith

/-! Tarjan's one-pass SCC search. The open stack is represented by
discovery numbers on seen but unlabelled vertices. Each pop removes
the entire suffix discovered since the call began. -/
@[expose] public section
namespace AlgorithmAnalysis.Tarjan
open Search Bucket Finset Function

structure State (n : ℕ) where
  seen : Finset (Fin n)
  done : Finset (Fin n)
  num : Fin n → ℕ
  label : Fin n → Fin n

structure Result (n : ℕ) where
  t : State n
  low : ℕ
  cost : ℕ

variable {n : ℕ} {G : Row n} {s t u : State n} {x y v : Fin n} {z : Result n}

def Live (s : State n) (x : Fin n) := x ∈ s.seen ∧ x ∉ s.done
def fresh (s t : State n) := (t.seen \ s.seen) \ t.done
def mass (G : Row n) (s : State n) :=
  s.seen.card + s.done.card + ∑ x ∈ s.seen, (G x).length

theorem pending : x ∈ fresh s t ↔ Live t x ∧ x ∉ s.seen := by
  simp only [fresh,Live,mem_sdiff]; tauto

theorem chain (a : Path G x y) (b : Path G y v) : Path G x v := by
  induction b with
  | root => exact a
  | step _ e ih => exact ih.step e

structure Valid (G : Row n) (s : State n) : Prop where
  sub : s.done ⊆ s.seen
  number : ∀ i ∈ s.seen, s.num i < s.seen.card
  closed : ∀ i ∈ s.done, ∀ j ∈ G i, j ∈ s.done
  member : ∀ i ∈ s.done, s.label i ∈ s.done
  correct : ∀ i ∈ s.done, ∀ j ∈ s.done, s.label i = s.label j ↔ Path G i j ∧ Path G j i

theorem stays (g : Valid G t) (a : x ∈ t.done) (b : Path G x y) : y ∈ t.done := by
  induction b with
  | root => exact a
  | step _ e ih => exact g.closed _ ih _ e

structure Ext (s t : State n) : Prop where
  seen : s.seen ⊆ t.seen
  done : s.done ⊆ t.done
  live : ∀ i, Live s i → Live t i
  num : ∀ i ∈ s.seen, t.num i=s.num i
  later : ∀ i ∈ t.seen, i ∉ s.seen → s.seen.card ≤ t.num i

theorem Ext.trans (a : Ext s t) (b : Ext t u) : Ext s u := by
  refine ⟨a.seen.trans b.seen,a.done.trans b.done,fun i h => b.live i (a.live i h),
    fun i h => (b.num i (a.seen h)).trans (a.num i h),?_⟩
  intro i m w
  by_cases h : i ∈ t.seen
  · rw [b.num _ h]; exact a.later i h w
  exact (card_le_card a.seen).trans (b.later i m h)

/-- Every new open vertex belongs to the component of the current
call. Edges already examined in this block satisfy the lowlink bound. -/
structure Block (G : Row n) (s : State n) (v : Fin n) (t : State n)
    (low : ℕ) (todo : List (Fin n)) : Prop where
  valid : Valid G t
  ext : Ext s t
  reached : v ∈ t.seen
  pair : ∀ x ∈ fresh s t, Path G v x ∧ Path G x v
  scans : ∀ x ∈ fresh s t, ∀ y ∈ G x, (x=v → y ∉ todo) →
    y ∈ t.seen ∧ (Live s y → low ≤ s.num y)
  witness : low < s.seen.card → ∃ y, Live s y ∧ s.num y=low ∧ Path G v y

structure Returned (G : Row n) (s : State n) (v : Fin n) (z : Result n) : Prop where
  block : Block G s v z.t z.low []
  held : ∀ x ∈ fresh s z.t, z.low < s.seen.card
  hit : Live s v → z.low ≤ s.num v
  work : mass G s + z.cost = mass G z.t

def push (v : Fin n) (s : State n) : State n :=
  {s with seen := insert v s.seen, num := update s.num v s.seen.card}

theorem start (g : Valid G s) (h : v ∉ s.seen) :
    Block G s v (push v s) s.seen.card (G v) := by
  have q : Valid G (push v s) := by
    refine ⟨g.sub.trans (subset_insert _ _),?_,g.closed,g.member,g.correct⟩
    intro i m
    simp only [push,card_insert_of_notMem h]
    rcases mem_insert.mp m with rfl|k
    · simp
    · rw [update_of_ne (show i ≠ v by grind)]
      exact (g.number i k).trans (Nat.lt_succ_self _)
  have e : Ext s (push v s) := by
    refine ⟨subset_insert _ _,Subset.refl _,fun i w => ⟨mem_insert_of_mem w.1,w.2⟩,?_,?_⟩
    · intro i m; simp [push,show i ≠ v by grind]
    intro i m w
    obtain rfl := (mem_insert.mp m).resolve_right w
    simp [push]
  have l (x) (m : x ∈ fresh s (push v s)) : x=v :=
    (mem_insert.mp (pending.mp m).1.1).resolve_right (pending.mp m).2
  exact ⟨q,e,mem_insert_self _ _,fun i m => by rw [l i m]; exact ⟨.root,.root⟩,
    fun i m j a w => (w (l i m) (by rwa [←l i m])).elim,by simp⟩

def pop (s t : State n) (v : Fin n) : State n :=
  {t with done := t.done ∪ fresh s t, label := fun i => if i ∈ fresh s t then v else t.label i}

theorem finish {l : ℕ} (g : Valid G s) (b : Block G s v t l []) (h : v ∈ fresh s t)
    (e : s.seen.card ≤ l) :
    Valid G (pop s t v) ∧ Ext s (pop s t v) ∧ fresh s (pop s t v) = ∅ ∧
      mass G (pop s t v) = mass G t + (fresh s t).card := by
  have close (i) (m : i ∈ fresh s t) (j) (a : j ∈ G i) :
      j ∈ t.done ∪ fresh s t := by
    obtain ⟨z,w⟩ := b.scans i m j a (by simp)
    by_cases q : j ∈ t.done
    · exact mem_union_left _ q
    have u : j ∉ s.seen := fun r => (g.number _ r).not_ge
      (e.trans (w ⟨r,fun o => q (b.ext.done o)⟩))
    exact mem_union_right _ (pending.mpr ⟨⟨z,q⟩,u⟩)
  have no (i) (m : i ∈ t.done) : i ∉ fresh s t := fun w => (pending.mp w).1.2 m
  have off (i) (m : i ∈ t.done) (j) (u : j ∈ fresh s t) :
      (pop s t v).label i ≠ (pop s t v).label j ∧ ¬Path G i j := by
    refine ⟨?_,fun p => no j (stays b.valid m p) u⟩
    simp only [pop,ite_eq_left u,ite_eq_right (no i m)]
    exact fun z => no v (z ▸ b.valid.member _ m) h
  have a : Valid G (pop s t v) := by
    refine ⟨?_,b.valid.number,?_,?_,?_⟩
    · intro i m
      exact (mem_union.mp m).elim (fun w => b.valid.sub w) (fun w => (pending.mp w).1.1)
    · intro i m j z
      exact (mem_union.mp m).elim (fun w => mem_union_left _ (b.valid.closed i w j z))
        (fun w => close i w j z)
    · intro i m
      rcases mem_union.mp m with p|p
      · exact mem_union_left _ (by simpa [pop,no _ p] using b.valid.member i p)
      · exact mem_union_right _ (by simpa [pop,p] using h)
    · intro i m j u
      rcases mem_union.mp m with r|r <;> rcases mem_union.mp u with z|z
      · simpa [pop,no _ r,no _ z] using b.valid.correct i r j z
      · exact iff_of_false (off i r j z).1 (fun c => (off i r j z).2 c.1)
      · exact iff_of_false (Ne.symm (off j z i r).1) (fun c => (off j z i r).2 c.2)
      have p := b.pair _ r
      have q := b.pair _ z
      exact iff_of_true (by simp [pop,r,z]) ⟨chain p.2 q.1,chain q.2 p.1⟩
  refine ⟨a,⟨b.ext.seen,b.ext.done.trans subset_union_left,?_,b.ext.num,b.ext.later⟩,?_,?_⟩
  · intro i m
    exact ⟨b.ext.seen m.1,fun w => (mem_union.mp w).elim (b.ext.live _ m).2
      (fun u => (pending.mp u).2 m.1)⟩
  · ext; simp [pop,fresh]; grind
  · have d : Disjoint t.done (fresh s t) := disjoint_left.mpr no
    simp only [mass,pop,card_union_of_disjoint d]; omega

def Context (G : Row n) (s : State n) (v : Fin n) :=
  ∀ i, Live s i → Path G i v

theorem old {i : Fin n} (b : Ext s t) (h : Live t i) (m : t.num i < s.seen.card) :
    Live s i ∧ s.num i=t.num i := by
  have z : i ∈ s.seen := by
    by_contra w
    exact m.not_ge (b.later i h.1 w)
  exact ⟨⟨z,fun d => h.2 (b.done d)⟩,(b.num i z).symm⟩

theorem context {l : ℕ} {xs : List (Fin n)} (b : Block G s v t l xs)
    (c : Context G s v) : Context G t v := by
  intro i h
  by_cases m : i ∈ s.seen
  · exact c i ⟨m,fun u => h.2 (b.ext.done u)⟩
  exact (b.pair _ (pending.mpr ⟨h,m⟩)).2

theorem combine {l : ℕ} {xs : List (Fin n)} (b : Block G s v t l (y::xs))
    (c : Context G s v) (a : y ∈ G v) (d : Returned G t y z) :
    Block G s v z.t (min l z.low) xs := by
  have e := d.block.ext
  have split (i) (m : i ∈ fresh s z.t) : i ∈ fresh s t ∨ i ∈ fresh t z.t := by
    obtain ⟨u,w⟩ := pending.mp m
    by_cases h : i ∈ t.seen
    · exact .inl (pending.mpr ⟨⟨h,fun r => u.2 (e.done r)⟩,w⟩)
    exact .inr (pending.mpr ⟨u,h⟩)
  refine ⟨d.block.valid,b.ext.trans e,e.seen b.reached,?_,?_,?_⟩
  · intro i m
    rcases split i m with w|w
    · exact b.pair i w
    have q := d.block.pair _ w
    obtain ⟨j,p,_,r⟩ := d.block.witness (d.held _ w)
    exact ⟨chain (Path.root.step a) q.1,chain q.2 (chain r (context b c j p))⟩
  · intro i m j h r
    rcases split i m with w|w
    · by_cases k : i=v ∧ j=y
      · obtain ⟨rfl,rfl⟩ := k
        refine ⟨d.block.reached,fun u => (min_le_right _ _).trans ?_⟩
        exact (d.hit (b.ext.live _ u)).trans_eq (b.ext.num _ u.1)
      obtain ⟨o,p⟩ := b.scans i w j h (by simp; grind)
      exact ⟨e.seen o,fun u => (min_le_left _ _).trans (p u)⟩
    obtain ⟨o,p⟩ := d.block.scans i w j h (by simp)
    exact ⟨o,fun u => (min_le_right _ _).trans ((p (b.ext.live _ u)).trans_eq
      (b.ext.num _ u.1))⟩
  · intro w
    rcases le_total l z.low with u|u
    · rw [min_eq_left u] at *
      exact b.witness w
    rw [min_eq_right u] at *
    obtain ⟨j,p,h,r⟩ := d.block.witness (w.trans_le (card_le_card b.ext.seen))
    obtain ⟨m,q⟩ := old b.ext p (h.trans_lt w)
    exact ⟨j,m,q.trans h,chain (Path.root.step a) r⟩

def known (s : State n) (x : Fin n) : Result n :=
  ⟨s,if x ∈ s.done then s.seen.card else s.num x,0⟩

theorem seen (g : Valid G s) (m : x ∈ s.seen) : Returned G s x (known s x) := by
  have e : fresh s s = ∅ := by simp [fresh]
  refine ⟨⟨g,⟨Subset.refl _,Subset.refl _,fun _ h => h,fun _ _ => rfl,fun _ m z => (z m).elim⟩,m,
    by simp [known,e],by simp [known,e],?_⟩,by simp [known,e],?_,by simp [known]⟩
  · by_cases h : x ∈ s.done
    · simp [known,h]
    intro _
    exact ⟨x,⟨m,h⟩,by simp [known,h],.root⟩
  · intro h; simp [known,h.2]

abbrev Call (n : ℕ) := State n → Fin n → Result n

def row (visit : Call n) : List (Fin n) → Result n → Result n
  | [],r => r
  | y::ys,r =>
    let w := visit r.t y
    row visit ys ⟨w.t,min r.low w.low,r.cost+1+w.cost⟩

def Correct (G : Row n) (k : ℕ) (visit : Call n) :=
  ∀ s v, Valid G s → Context G s v → n ≤ s.seen.card + k → Returned G s v (visit s v)

theorem scanned {visit : Call n} {k : ℕ} (a : Correct G k visit)
    (c : Context G s v) (xs : List (Fin n)) (sub : xs ⊆ G v)
    (r : Result n) (b : Block G s v r.t r.low xs)
    (o : v ∈ fresh s r.t) (f : n ≤ r.t.seen.card + k) :
    let z := row visit xs r
    Block G s v z.t z.low [] ∧ v ∈ fresh s z.t ∧
    mass G r.t + z.cost = mass G z.t + r.cost + xs.length := by
  induction xs generalizing r with
  | nil => exact ⟨b,o,rfl⟩
  | cons y xs ih =>
    have m : y ∈ G v := sub (by simp)
    have d := a r.t y b.valid (fun i h => (context b c i h).step m) f
    have e := d.block.ext
    have z := combine b c m d
    have q := pending.mp o
    have u := card_le_card e.seen
    obtain ⟨x,w,p⟩ := ih (fun _ l => sub (List.mem_cons_of_mem _ l))
      ⟨(visit r.t y).t,min r.low (visit r.t y).low,r.cost+1+(visit r.t y).cost⟩
      z (pending.mpr ⟨e.live _ q.1,q.2⟩) (by dsimp; omega)
    rw [row]
    have := d.work
    exact ⟨x,w,by dsimp only [List.length_cons] at *; omega⟩

def visit (G : Row n) : ℕ → Call n
  | 0,s,x => known s x
  | k+1,s,x =>
    if x ∈ s.seen then known s x
    else
      let a := row (visit G k) (G x) ⟨push x s,s.seen.card,1⟩
      if a.low < s.seen.card then a
      else ⟨pop s a.t x,s.seen.card,a.cost+(fresh s a.t).card⟩

theorem returned (G : Row n) (k : ℕ) : Correct G k (visit G k) := by
  induction k with
  | zero =>
    intro s v g _ l
    apply seen g
    have u := card_le_univ s.seen
    rw [Fintype.card_fin] at u
    rw [eq_univ_of_card s.seen (by rw [Fintype.card_fin]; omega)]
    exact mem_univ _
  | succ k ih =>
    intro s v g c fuel
    rw [visit]
    split
    · next h => exact seen g h
    next h =>
      have m : v ∈ fresh s (push v s) := by
        have : v ∉ s.done := fun a => h (g.sub a)
        simp [fresh,push,h,this]
      have f : n ≤ (push v s).seen.card+k := by
        simp only [push,card_insert_of_notMem h]; omega
      let a := row (visit G k) (G v) ⟨push v s,s.seen.card,1⟩
      obtain ⟨b,j,u⟩ := scanned ih c _ (List.Subset.refl (G v))
        ⟨push v s,s.seen.card,1⟩ (start g h) m f
      have w : mass G (push v s) = mass G s + 1 + (G v).length := by
        simp only [mass,push,card_insert_of_notMem h,sum_insert h]; omega
      have q : mass G s + a.cost = mass G a.t := by
        change mass G (push v s) + a.cost = mass G a.t + 1 + (G v).length at u
        omega
      dsimp only
      split
      · next low => exact ⟨b,fun _ _ => low,fun t => (h t.1).elim,q⟩
      next low =>
        obtain ⟨i,e,r,d⟩ := finish g b j (le_of_not_gt low)
        change fresh s (pop s a.t v) = ∅ at r
        change mass G (pop s a.t v) = mass G a.t + (fresh s a.t).card at d
        dsimp only [a] at r
        exact ⟨⟨i,e,b.reached,by simp [r],by simp [r],by simp⟩,
          by simp [r],fun t => (h t.1).elim,by dsimp only; rw [←Nat.add_assoc,q,d]⟩

def loop (G : Row n) : List (Fin n) → State n → State n × ℕ
  | [],s => (s,0)
  | x::xs,s =>
    let z := visit G n s x
    let u := loop G xs z.t
    (u.1,1+z.cost+u.2)

theorem all_roots (G : Row n) (xs : List (Fin n)) (s : State n) (g : Valid G s)
    (h : s.seen = s.done) :
    let z := loop G xs s
    Valid G z.1 ∧ z.1.seen=z.1.done ∧ s.seen ⊆ z.1.seen ∧
    (∀ i ∈ xs, i ∈ z.1.seen) ∧ mass G s + z.2 = mass G z.1+xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨g,h,Subset.refl _,by simp,rfl⟩
  | cons x xs ih =>
    have off (i : Fin n) (p : Live s i) : False := p.2 (h ▸ p.1)
    have a := returned G n s x g (fun i p => (off _ p).elim) (by omega)
    have d := a.block
    have r : (visit G n s x).t.seen=(visit G n s x).t.done := by
      apply Subset.antisymm _ d.valid.sub
      intro i m
      by_contra p
      have q : i ∉ s.seen := fun u => p (d.ext.done (h ▸ u))
      obtain ⟨j,l,_⟩ := d.witness (a.held i (pending.mpr ⟨⟨m,p⟩,q⟩))
      exact off j l
    obtain ⟨v,w,b,l,c⟩ := ih _ d.valid r
    rw [loop]
    refine ⟨v,w,d.ext.seen.trans b,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|p
      · exact b d.reached
      exact l i p
    have := a.work
    dsimp only [List.length_cons]; omega

def run (G : Row n) := loop G (List.finRange n) ⟨∅,∅,fun _ => 0,id⟩

theorem tarjan (G : Row n) :
    (∀ x y, (run G).1.label x = (run G).1.label y ↔ Path G x y ∧ Path G y x) ∧
    (run G).2 = 3*n + ∑ x, (G x).length := by
  have z : Valid G ⟨∅,∅,fun _ => 0,id⟩ := by constructor <;> simp
  obtain ⟨g,h,_,r,l⟩ := all_roots G (List.finRange n) _ z rfl
  have d : (run G).1.seen=univ := eq_univ_of_forall (fun i => r i (List.mem_finRange i))
  have e : (run G).1.done=univ := h.symm.trans d
  have w (x : Fin n) : x ∈ (run G).1.done := by simp [e]
  refine ⟨fun x y => g.correct x (w x) y (w y),?_⟩
  change mass G ⟨∅,∅,fun _ => 0,id⟩ + (run G).2 =
    mass G (run G).1 + (List.finRange n).length at l
  simp [mass,d,e] at l; omega

end AlgorithmAnalysis.Tarjan
