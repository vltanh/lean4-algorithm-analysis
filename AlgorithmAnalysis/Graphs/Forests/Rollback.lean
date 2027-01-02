module
public import AlgorithmAnalysis.Graphs.Forests.IntervalSchedule

/-!
# Offline dynamic connectivity by rollback

Both children start at the same saved disjoint-set state. Restoring
that state discards the local unions, including the decrements of the
component counter. There is no path compression.
-/
@[expose] public section
namespace AlgorithmAnalysis.Disjoint.Rollback
open Finset Measured
variable {V : Type} {f g : V → V} {xs ys : List (V × V)}

theorem transport (a : ClosureOf f g xs) (e : ∀ p, p ∈ xs ↔ p ∈ ys) :
    ClosureOf f g ys :=
  ⟨a.1,fun p h => a.2.1 p ((e p).mpr h),fun R b base h =>
    a.2.2 R b base (fun p m => h p ((e p).mp m))⟩

structure State (V : Type) where
  table : Table V
  count : ℕ

variable [Fintype V] [DecidableEq V] {s : State V}

def roots (f : V → V) := univ.filter fun x => f x = x

def Ready (s : State V) (f : V → V) := Valid s.table f ∧ s.count = (roots f).card

def initial (V : Type) [Fintype V] : State V := ⟨empty V,Fintype.card V⟩

theorem initial_spec (V : Type) [Fintype V] [DecidableEq V] : Ready (initial V) id :=
  ⟨valid_empty V,by simp [initial,roots]⟩

def add (s : State V) (x y : V) :=
  (unite s.table x y).map fun (t,merged) => State.mk t (if merged then s.count-1 else s.count)

theorem Ready.link_spec (a : Ready s f) {u v : V} (hu : f u = u) (hv : f v = v)
    (ne : u ≠ v) (le : s.table.size u ≤ s.table.size v) :
    Ready ⟨link s.table u v,s.count-1⟩ (relabel f u v) := by
  have e : roots (relabel f u v) = (roots f).erase u := by
    ext i
    simp [roots,relabel_fixed ne hv,and_comm]
  refine ⟨a.1.link_valid hu hv ne le,?_⟩
  rw [e,card_erase_of_mem (by simp [roots,hu]),← a.2]

def unitCost (V : Type) [Fintype V] := 2*(1+Nat.log 2 (Fintype.card V))

theorem Ready.add_spec (a : Ready s f) (x y : V) :
    (add s x y).Ensures (unitCost V) fun u =>
      ∃ g, Ready u g ∧ ∀ i j, g i = g j ↔ Joined f x y i j := by
  refine ⟨(a.1.unite_spec x y).1,?_⟩
  simp only [add,unite,Measured.map,Measured.bind,a.1.find_eq]
  split
  next eq => exact ⟨f,a,by intros; unfold Joined; grind⟩
  next ne =>
    split
    next le => exact ⟨_,a.link_spec (a.1.fixed _) (a.1.fixed _) ne le,relabel_eq f x y⟩
    next gt =>
      exact ⟨_,a.link_spec (a.1.fixed _) (a.1.fixed _) (Ne.symm ne) (le_of_not_ge gt),
        fun i j => (relabel_eq f y x i j).trans (joined_swap f y x i j)⟩

def install : List (V × V) → State V → Measured Read (State V)
  | [],s => .pure s
  | (x,y)::es,s => (add s x y).bind (install es)

theorem Ready.install_spec (a : Ready s f) (xs : List (V × V)) :
    (install xs s).Ensures (xs.length*unitCost V)
      fun u => ∃ g, Ready u g ∧ ClosureOf f g xs := by
  induction xs generalizing s f with
  | nil => exact ⟨Nat.zero_le _,f,a,fun _ _ e => e,by simp,fun _ _ c _ => c⟩
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    rw [install,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (a.add_spec x y).bind
    rintro t ⟨g,r,h⟩
    apply (ih r).weaken le_rfl
    rintro z ⟨k,ok,b⟩
    exact ⟨k,ok,b.cons h⟩

def run : ℕ → ℕ → List (Lifetime V) → State V → Measured Read (List (State V))
  | 0,l,es,s => (install (here 0 l es) s).map (·::[])
  | h+1,l,es,s => (install (here (h+1) l es) s).bind fun saved =>
    let remain := pending (h+1) l es
    (run h l remain saved).bind fun left =>
      (run h (l+2^h) remain saved).map (left ++ ·)

def Output (f : V → V) (h l : ℕ) (es : List (Lifetime V)) (xs : List (State V)) :=
  xs.length = 2^h ∧ ∀ i, i < 2^h → ∃ u g,
    xs[i]? = some u ∧ Ready u g ∧ ClosureOf f g (active (l+i) es)

theorem Ready.run_spec (a : Ready s f) (h l : ℕ) (es : List (Lifetime V)) :
    (run h l es s).Ensures (load h l es * unitCost V) (Output f h l es) := by
  induction h generalizing l s f es with
  | zero =>
    obtain ⟨c,g,r,e⟩ := a.install_spec (here 0 l es)
    rw [run,load_zero]
    refine ⟨c,rfl,fun i hi => ?_⟩
    have z : i=0 := by simpa using hi
    subst i
    exact ⟨_,g,rfl,r,by rwa [← leaf]⟩
  | succ h ih =>
    let xs := pending (h+1) l es
    let save := install (here (h+1) l es) s
    obtain ⟨c,g,r,e⟩ := a.install_spec (here (h+1) l es)
    obtain ⟨d,ll,left⟩ := ih r l xs
    obtain ⟨b,lr,right⟩ := ih r (l+2^h) xs
    rw [run,load_step,Nat.add_mul,Nat.add_mul,Nat.add_assoc]
    refine ⟨Nat.add_le_add c (Nat.add_le_add d b),?_,fun i hi => ?_⟩
    · simp only [Measured.bind,Measured.map,List.length_append]
      change (run h l xs save.value).value.length + (run h (l+2^h) xs save.value).value.length = _
      rw [ll,lr,Nat.pow_succ,Nat.mul_two]
    have glue {k : V → V} (p : ClosureOf g k (active (l+i) xs)) :
        ClosureOf f k (active (l+i) es) :=
      transport (e.chain p) (edges (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _) es)
    change ∃ u k, ((run h l xs save.value).value ++
      (run h (l+2^h) xs save.value).value)[i]? = some u ∧ _
    by_cases side : i < 2^h
    · obtain ⟨u,k,z,t,w⟩ := left i side
      exact ⟨u,k,by rw [List.getElem?_append_left (by rw [ll]; exact side),z],t,glue w⟩
    · rw [Nat.pow_succ] at hi
      obtain ⟨u,k,z,t,w⟩ := right (i-2^h) (by omega)
      rw [show l+2^h+(i-2^h) = l+i by omega] at w
      exact ⟨u,k,by rw [List.getElem?_append_right (by rw [ll]; omega),ll,z],t,glue w⟩

def solve (h : ℕ) (es : List (Lifetime V)) := run h 0 es (initial V)

/-- States in chronological order. Each count is the cardinality of a
set of representatives, with exactly one per connected component. -/
theorem solve_spec (h : ℕ) (es : List (Lifetime V)) :
    let z := solve h es
    z.cost ≤ es.length * (2*h+1) * unitCost V ∧ z.value.length = 2^h ∧
    ∀ i, i < 2^h → ∃ u f, z.value[i]? = some u ∧ Ready u f ∧
      ∀ x y, f x = f y ↔ Connected (active i es) x y := by
  obtain ⟨c,l,r⟩ := (initial_spec V).run_spec h 0 es
  refine ⟨c.trans (Nat.mul_le_mul_right _ (load_bound _ _ _)),l,fun i hi => ?_⟩
  obtain ⟨u,f,a,b,d⟩ := r i hi
  rw [Nat.zero_add] at d
  exact ⟨u,f,a,b,d.connected_iff⟩

def connected (s : State V) (x y : V) :=
  (find s.table x).bind fun a => (find s.table y).map fun b => decide (a=b)

theorem connected_spec (a : Ready s f) (x y : V) :
    (connected s x y).Ensures (unitCost V) (fun b => b = true ↔ f x = f y) := by
  simp only [connected,Measured.bind,Measured.map,Ensures,unitCost,a.1.find_eq,decide_eq_true_eq]
  have := (a.1.find_spec x).1
  have := (a.1.find_spec y).1
  exact ⟨by omega,trivial⟩

end AlgorithmAnalysis.Disjoint.Rollback
