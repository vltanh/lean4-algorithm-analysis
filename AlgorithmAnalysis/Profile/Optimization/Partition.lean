module
public import AlgorithmAnalysis.Core.Assign
public import AlgorithmAnalysis.Profile.Prices.Blocks
public import AlgorithmAnalysis.Profile.Prices.Capacity

/-!
# Computing feasible families of bounded prices

Visit a finite box in decreasing rank. Each chain stores the marginal sums
above its first target. Extending a chain updates these sums and computes
its least possible ceiling without traversing its other targets. Unused
chain labels are interchangeable, so only the first empty one is opened.
The search cost counts extension attempts and terminal tests.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Partition
open Finset Blocks
variable {d k r : ℕ} {b x : V d}

def vectors : {n : ℕ} → V n → List (V n)
  | 0, _ => [0]
  | n+1, b =>
    let rest := vectors (n := n) (fun i => b i.succ)
    (List.range (b 0+1)).flatMap fun j =>
      rest.map (fun y => Fin.cons (α := fun _ : Fin (n+1) => ℕ) j y)

theorem vectors_spec (b : V d) :
    (vectors b).Nodup ∧ ∀ x, x ∈ vectors b ↔ x ≤ b := by
  induction d with
  | zero =>
    have e : ∀ x y : V 0, x = y := fun x y => funext fun i => Fin.elim0 i
    exact ⟨List.nodup_singleton _,fun x =>
      iff_of_true (List.mem_singleton.mpr (e x _)) (e x b).le⟩
  | succ d ih =>
    obtain ⟨nodup,mem⟩ := ih (fun i => b i.succ)
    rw [vectors]
    constructor
    · apply List.nodup_flatMap.mpr
      refine ⟨fun j _ => nodup.map ?_,List.nodup_range.pairwise_of_forall_ne ?_⟩
      · intro u v e
        exact funext fun i => by simpa using congrFun e i.succ
      · intro u _ v _ ne
        apply List.disjoint_iff_ne.mpr
        intro x hx y hy eq
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
        exact ne (by simpa using congrFun eq 0)
    · intro x
      simp only [List.mem_flatMap,List.mem_range,List.mem_map,mem]
      constructor
      · rintro ⟨j,hj,y,hy,rfl⟩ i
        cases i using Fin.cases with
        | zero => simpa using Nat.le_of_lt_succ hj
        | succ i => simpa using hy i
      · intro h
        exact ⟨x 0,Nat.lt_succ_of_le (h 0),Fin.tail x,fun i => h i.succ,
          Fin.cons_self_tail x⟩

def order (b : V d) := (vectors b).mergeSort (fun x y => decide (total y ≤ total x))

theorem order_spec (b : V d) :
    (order b).Nodup ∧ (∀ x, x ∈ order b ↔ x ≤ b) ∧
      (order b).Pairwise (fun x y => total y ≤ total x) ∧
      (order b).length = ∏ i, (b i + 1) := by
  have nodup : (order b).Nodup := (List.mergeSort_perm _ _).symm.nodup (vectors_spec b).1
  have mem (x) : x ∈ order b ↔ x ≤ b := List.mem_mergeSort.trans ((vectors_spec b).2 x)
  refine ⟨nodup,mem,?_,?_⟩
  · have h := List.pairwise_mergeSort (le := fun x y : V d => decide (total y ≤ total x))
      (by simp; intros; omega) (by simp; intros; omega) (vectors b)
    exact h.imp (fun e => of_decide_eq_true e)
  · have eq : (order b).toFinset = box b := by ext; simp [mem]
    rw [← List.toFinset_card_of_nodup nodup,eq,box,Fintype.card_piFinset]
    simp

structure Row (d : ℕ) where
  points : List (V d)
  above : V d

namespace Row

def empty : Row d := ⟨[],0⟩

/-- Move from the first point of the row down to a prospective target. -/
def lower (s : Row d) (p : V d) : V d :=
  match s.points with
  | [] => 0
  | t::_ =>
    let a := s.above
    let z := total a
    let v := Vector.ofFn fun i => a i + (t i - p i) * (z - a i + 1)
    fun i => v[i]

def push (s : Row d) (x : V d) : Row d := ⟨x :: s.points, s.lower x⟩

def fits (s : Row d) (x : V d) : Bool :=
  match s.points with
  | [] => true
  | t::_ => decide (x ≤ t)

def top (s : Row d) := total (s.lower 0)

def Valid (b : V d) (s : Row d) :=
  s.points.Pairwise (· ≤ ·) ∧ (∀ t ∈ s.points, t ≤ b) ∧
    ∀ p, s.lower p = (build p s.points).value.1

theorem valid_empty (b : V d) : Valid b empty := by
  simp [Valid,empty,lower,build,Measured.pure]

variable {s : Row d}

theorem fits_iff (h : Valid b s) : s.fits x = true ↔ ∀ y ∈ s.points, x ≤ y := by
  obtain ⟨order,_,_⟩ := h
  unfold fits
  cases e : s.points with
  | nil => simp
  | cons t l =>
    rw [e,List.pairwise_cons] at order
    simp only [decide_eq_true_eq,List.forall_mem_cons]
    exact ⟨fun le => ⟨le,fun y hy => le.trans (order.1 y hy)⟩,And.left⟩

theorem valid_push (h : Valid b s) (hx : x ≤ b) (ok : s.fits x = true) :
    Valid b (s.push x) := by
  refine ⟨List.pairwise_cons.mpr ⟨(fits_iff h).mp ok,h.1⟩,
    List.forall_mem_cons.mpr ⟨hx,h.2.1⟩,fun p => ?_⟩
  funext i
  rw [push,h.2.2 x]
  simp [lower,build_cons]

theorem top_eq (h : Valid b s) : s.top = fee (rates b s.points) b := by
  have eq := (build_spec (p := 0) h.1 h.2.1
    (fun _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)).2.2.1
  rw [top,h.2.2,total,fee]
  exact sum_congr rfl fun i _ => by simpa [axisRoom] using eq i

end Row
abbrev State (d k : ℕ) := Fin k → Row d

def put (s : State d k) (i : Fin k) (x : V d) :=
  Function.update s i ((s i).push x)

def Available (s : State d k) (i : Fin k) :=
  (s i).points ≠ [] ∨ ∀ j < i, (s j).points ≠ []

instance (s : State d k) (i : Fin k) : Decidable (Available s i) := by
  unfold Available
  infer_instance

def trial (r : ℕ) (x : V d) (i : Fin k) (s : State d k) : Option (State d k) :=
  if Available s i ∧ (s i).fits x = true ∧ ((s i).push x).top ≤ r then
    some (put s i x)
  else none

def rule (r : ℕ) : Assign.Rule (V d) (Fin k) (State d k) :=
  ⟨fun _ => List.finRange k,trial r,fun _ => true⟩

def solve (b : V d) (r k : ℕ) :=
  ((rule (k := k) r).run (order b) (fun _ => Row.empty)).map
    (Option.map fun s i => (s i).points)

theorem trial_iff {s u : State d k} {i : Fin k} :
    (rule r).extend x i s = some u ↔
      (Available s i ∧ (s i).fits x = true ∧ ((s i).push x).top ≤ r) ∧ put s i x = u := by
  simp [rule,trial]

theorem mem_put {s : State d k} {i j : Fin k} {x y : V d} :
    y ∈ (put s i x j).points ↔ (y = x ∧ j = i) ∨ y ∈ (s j).points := by
  by_cases e : j = i
  · subst j
    simp [put,Row.push]
  simp [put,e]

/-- The rows partition the complement of the remaining list. -/
structure Partial (b : V d) (r : ℕ) (xs : List (V d)) (s : State d k) : Prop where
  fresh : xs.Nodup
  inside : ∀ y ∈ xs, y ≤ b
  unused : ∀ y ∈ xs, ∀ i, y ∉ (s i).points
  placed : ∀ y ≤ b, y ∉ xs → ∃! i, y ∈ (s i).points
  valid : ∀ i, Row.Valid b (s i)
  bounded : ∀ i, (s i).top ≤ r

theorem initial (b : V d) (r : ℕ) : Partial b r (order b) (fun _ : Fin k => Row.empty) := by
  obtain ⟨nd,mem,_⟩ := order_spec b
  exact ⟨nd,fun y => (mem y).mp,by simp [Row.empty],
    fun y hy h => (h ((mem y).mpr hy)).elim,fun _ => Row.valid_empty b,
    by simp [Row.top,Row.empty,Row.lower,total]⟩

theorem Partial.put {xs : List (V d)} {s : State d k}
    (h : Partial b r (x::xs) s) (i : Fin k)
    (ok : (s i).fits x = true) (le : ((s i).push x).top ≤ r) :
    Partial b r xs (put s i x) := by
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h.fresh
  have box := List.forall_mem_cons.mp h.inside
  have empty := List.forall_mem_cons.mp h.unused
  refine ⟨nd,box.2,?_,?_,?_,?_⟩
  · intro y hy j e
    rcases mem_put.mp e with ⟨rfl,_⟩ | e
    · exact fresh hy
    · exact empty.2 y hy j e
  · intro y hy no
    by_cases eq : y = x
    · subst y
      exact ⟨i,mem_put.mpr (.inl ⟨rfl,rfl⟩),
        fun j hj => ((mem_put.mp hj).resolve_right (empty.1 j)).2⟩
    obtain ⟨j,hj,unique⟩ := h.placed y hy (by simp [eq,no])
    exact ⟨j,mem_put.mpr (.inr hj),fun l hl =>
      unique l ((mem_put.mp hl).resolve_left fun e => eq e.1)⟩
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [Partition.put,Function.update_self] using Row.valid_push (h.valid i) box.1 ok
    simpa [Partition.put,e] using h.valid j
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [Partition.put,Function.update_self] using le
    simpa [Partition.put,e] using h.bounded j

def Certificate (b : V d) (r : ℕ) (C : Fin k → List (V d)) :=
  (∀ i, (C i).Pairwise (· ≤ ·) ∧ (∀ x ∈ C i, x ≤ b) ∧ fee (rates b (C i)) b ≤ r) ∧
  ∀ x ≤ b, ∃! i, x ∈ C i

theorem success {C : Fin k → List (V d)} (hit : (solve b r k).value = some C) :
    Certificate b r C := by
  simp only [solve,Measured.map] at hit
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hit
  apply (rule r).sound (Partial b r)
    (fun s => Certificate b r (fun i => (s i).points)) _ _ (initial b r) hs
  · intro x xs t h i _ u e
    obtain ⟨⟨_,ok,le⟩,rfl⟩ := trial_iff.mp e
    exact h.put i ok le
  · intro t h _
    refine ⟨fun i => ⟨(h.valid i).1,(h.valid i).2.1,?_⟩,fun x hx =>
      h.placed x hx (by simp)⟩
    exact (Row.top_eq (h.valid i)).symm.le.trans (h.bounded i)

/-- A family witnesses feasibility if every occupied label already
exposes all the targets assigned to it. -/
structure Compatible (b : V d) (r : ℕ) (s : State d k) (F : Fin k → V d → ℕ) : Prop where
  limited : ∀ i, Limited b r (F i)
  assignable : ∀ t ≤ b, ∃ i, Exposes (box b) (F i) t
  exposes : ∀ i, ∀ t ∈ (s i).points, Exposes (box b) (F i) t

variable {s : State d k} {F : Fin k → V d → ℕ}

theorem Compatible.available (w : Compatible b r s F) (hx : x ≤ b) :
    ∃ G : Fin k → V d → ℕ, Compatible b r s G ∧
      ∃ i, Available s i ∧ Exposes (box b) (G i) x := by
  obtain ⟨i,ex⟩ := w.assignable x hx
  by_cases used : (s i).points ≠ []
  · exact ⟨F,w,i,Or.inl used,ex⟩
  have ei := not_ne_iff.mp used
  let free := univ.filter (fun l => (s l).points = [])
  have ne : free.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,ei⟩⟩
  let j := free.min' ne
  have ej := (mem_filter.mp (free.min'_mem ne)).2
  have av : Available s j := Or.inr (fun l lt eq =>
    lt.not_ge (free.min'_le l (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  let G := F ∘ Equiv.swap i j
  refine ⟨G,⟨fun _ => w.limited _,?_,?_⟩,j,av,?_⟩
  · intro y hy
    obtain ⟨l,h⟩ := w.assignable y hy
    exact ⟨Equiv.swap i j l,by simpa [G]⟩
  · intro l t ht
    have ni : l ≠ i := fun e => by simp [e,ei] at ht
    have nj : l ≠ j := fun e => by simp [e,show (s j).points = [] from ej] at ht
    simpa [G,Equiv.swap_apply_of_ne_of_ne ni nj] using w.exposes l t ht
  · simpa [G] using ex

structure Viable (b : V d) (r : ℕ) (xs : List (V d)) (s : State d k) : Prop where
  partialState : Partial b r xs s
  sorted : xs.Pairwise (fun u v => total v ≤ total u)
  earlier : ∀ x ∈ xs, ∀ i, ∀ y ∈ (s i).points, total x ≤ total y
  witness : ∃ F, Compatible b r s F

theorem Viable.step {xs : List (V d)} (h : Viable b r (x::xs) s) :
    ∃ i ∈ (rule r).domain x, ∃ u, (rule r).extend x i s = some u ∧ Viable b r xs u := by
  have p := h.partialState
  have xb := p.inside x List.mem_cons_self
  obtain ⟨F,w⟩ := h.witness
  obtain ⟨G,v,i,av,ex⟩ := w.available xb
  have fits : (s i).fits x = true := by
    apply (Row.fits_iff (p.valid i)).mpr
    intro y hy
    rcases le_total (G i x) (G i y) with e | e
    · exact ex y (mem_box.mpr ((p.valid i).2.1 y hy)) e
    have le := v.exposes i y hy x (mem_box.mpr xb) e
    exact (eq_of_total_eq le (le_antisymm (total_mono le)
      (h.earlier x List.mem_cons_self i y hy))).symm.le
  have next := Row.valid_push (p.valid i) xb fits
  have bound : ((s i).push x).top ≤ r := by
    obtain ⟨m,dim,le⟩ := v.limited i
    have e := fee_minimum next.1 next.2.1 m dim
      (List.forall_mem_cons.mpr ⟨ex,v.exposes i⟩) b le_rfl
    rw [Row.top_eq next]
    exact (Nat.le_add_left _ _).trans (e.trans le)
  have sorted := List.pairwise_cons.mp h.sorted
  refine ⟨i,List.mem_finRange _,put s i x,trial_iff.mpr ⟨⟨av,fits,bound⟩,rfl⟩,
    p.put i fits bound,sorted.2,?_,G,v.limited,v.assignable,?_⟩
  · intro z hz j y hy
    rcases mem_put.mp hy with ⟨rfl,_⟩ | prev
    · exact sorted.1 _ hz
    · exact h.earlier z (List.mem_cons_of_mem _ hz) j y prev
  · intro j y hy
    rcases mem_put.mp hy with ⟨rfl,rfl⟩ | prev
    · exact ex
    · exact v.exposes _ _ prev

theorem complete (h : Supports (box b) (Limited b r) k) :
    ∃ C, (solve b r k).value = some C := by
  obtain ⟨F,m,ok⟩ := h
  have w : Compatible b r (fun _ => Row.empty) F :=
    ⟨m,fun x hx => (adequate_iff (fun i => (m i).1)).mp ok x (mem_box.mpr hx),
      by simp [Row.empty]⟩
  have start : Viable b r (order b) (fun _ : Fin k => Row.empty) :=
    ⟨initial _ _,(order_spec b).2.2.1,by simp [Row.empty],F,w⟩
  obtain ⟨u,hit⟩ := (rule r).complete (Viable b r) (fun _ _ _ h => h.step)
    (fun _ _ => rfl) start
  exact ⟨fun i => (u i).points, by simp [solve,Measured.map,hit]⟩

theorem solve_spec (b : V d) (r k : ℕ) :
    (solve b r k).Ensures (Assign.budget k (∏ i, (b i + 1))) fun o =>
    (∀ C, o = some C → Certificate b r C) ∧
      (o = none ↔ ¬Supports (box b) (Limited b r) k) := by
  refine ⟨?_,fun _ => success,?_,?_⟩
  · rw [← (order_spec b).2.2.2]
    exact ((rule (k := k) r).run_spec (order b) (fun _ => Row.empty)).1.trans
      ((rule r).limit_bound _ _ (fun _ _ => List.length_finRange.le))
  · intro no h
    obtain ⟨_,yes⟩ := complete h
    rw [no] at yes
    contradiction
  · intro bad
    cases e : (solve b r k).value with
    | none => rfl
    | some C => exact (bad ((limited_iff _ _ _).mpr ⟨C,success e⟩)).elim

end AlgorithmAnalysis.Profile.Partition
