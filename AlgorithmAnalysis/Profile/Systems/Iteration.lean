module
public import AlgorithmAnalysis.Profile.Systems.Certificates
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Profile.Tests.Box

/-!
# Computing exact frontiers

The horizon `k` admits successful runs of length strictly less than `k`.
Each round enumerates one candidate per acceptable stop and one per edge
occurrence and successor label. Pruning and equality tests are separate work.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset

namespace System
variable {S I : Type} {M : System S I} {F : Table S I} {b : I → ℕ} {k : ℕ}

def Bounded (M : System S I) (b : I → ℕ) :=
  ∀ s n v, M.Run s n v → v ≤ b

structure Through (M : System S I) (k : ℕ) (F : Table S I) : Prop where
  thin : ∀ s, Thin (F s)
  upper : ∀ {s : S} {n : ℕ} {v : I → ℕ}, M.Run s n v → n < k → ∃ w ∈ F s, v ≤ w
  attained : ∀ s, ∀ v ∈ F s, ∃ n < k, M.Run s n v

theorem Through.zero (M : System S I) : M.Through 0 (fun _ => ∅) :=
  ⟨by simp [Thin],by intros; omega,by simp⟩

theorem Through.exact (h : M.Through k F) (c : M.Closed F) : M.Exact F :=
  ⟨h.thin,c.upper,fun s v hv => by
    obtain ⟨n,_,p⟩ := h.attained s v hv
    exact ⟨n,p⟩⟩

theorem Through.unique {G : Table S I} (h : M.Through k F) (g : M.Through k G) :
    F = G := by
  have le {A B : Table S I} (a : M.Through k A) (b : M.Through k B) (s : S) :
      Covered (A s) (B s) := by
    intro v hv
    obtain ⟨n,lt,p⟩ := a.attained s v hv
    exact b.upper p lt
  funext s
  exact (h.thin s).unique (g.thin s) (le h g s) (le g h s)

theorem Exact.through [Fintype S] (h : M.Exact F) (le : Fintype.card S ≤ k) :
    M.Through k F := by
  obtain ⟨r,c,short⟩ := (exact_bounded_iff _ _).mp h
  refine ⟨h.thin,fun p _ => h.upper p,?_⟩
  intro s v hv
  obtain ⟨n,l,p⟩ := c.realize hv
  exact ⟨n,l.trans_lt ((short _ _ hv).trans_le le),p⟩

theorem Exact.bounded [Fintype S] (h : M.Exact F) : ∃ b, M.Bounded b := by
  refine ⟨univ.sup (fun s => (F s).sup id),?_⟩
  intro s n v p
  obtain ⟨w,hw,le⟩ := h.upper p
  exact (le.trans (le_sup (f := id) hw)).trans
    (le_sup (f := fun t => (F t).sup id) (mem_univ s))

theorem Bounded.exact [Fintype I] [DecidableEq I] (h : M.Bounded b) : ∃ F, M.Exact F := by
  classical
  let A s := (box b).filter (fun v => ∃ n, M.Run s n v)
  refine ⟨fun s => prune (A s), fun s => prune_thin _,?_,?_⟩
  · intro s n v p
    exact prune_covers _ _ (mem_filter.mpr ⟨mem_box.mpr (h s n v p),n,p⟩)
  · intro s v hv
    exact (mem_filter.mp (prune_sub _ hv)).2

theorem Through.size [Fintype I] [DecidableEq I] (h : M.Through k F) (ok : M.Bounded b) (s : S) :
    (F s).card ≤ (middle b).card := by
  refine (box_width b _).mpr le_rfl _ ?_ (h.thin s)
  intro v hv
  obtain ⟨n,_,p⟩ := h.attained _ _ hv
  exact mem_box.mpr (ok _ _ _ p)

end System

/-- States are numbered so each layer can use a vector for memoization.
Each row may include multiple copies of the same transition. -/
structure Network (n : ℕ) (I : Type) where
  exit : Fin n → Bool
  row : Fin n → List ((I → ℕ) × Fin n)

namespace Network
open AlgorithmAnalysis.Profile.System
variable {I : Type} {n : ℕ} (N : Network n I)

def system : System (Fin n) I where
  accepts s := N.exit s = true
  edge s a t := (a,t) ∈ N.row s

inductive Candidate | emit

abbrev Frontier (I : Type) := Finset (I → ℕ)

def initial (s : Fin n) : Measured Candidate (Frontier I) :=
  if N.exit s then ⟨{0},1⟩ else .pure ∅

variable [Fintype I]

def extend (F : Table (Fin n) I) : List ((I → ℕ) × Fin n) → Measured Candidate (Frontier I)
  | [] => .pure ∅
  | (a,t)::l =>
    (Measured.mk ((F t).image (a + ·)) (F t).card).bind fun W =>
      (extend F l).map fun Z => W ∪ Z

theorem mem_extend (F : Table (Fin n) I) (l : List ((I → ℕ) × Fin n)) (v : I → ℕ) :
    v ∈ (extend F l).value ↔ ∃ a t, (a,t) ∈ l ∧ ∃ w ∈ F t, a + w = v := by
  induction l with
  | nil => simp [extend,Measured.pure]
  | cons e l ih =>
    obtain ⟨a,t⟩ := e
    simp only [extend,Measured.bind,Measured.map,mem_union,mem_image,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨w,hw,eq⟩|⟨c,u,m,p⟩)
      · exact ⟨a,t,.inl ⟨rfl,rfl⟩,w,hw,eq⟩
      · exact ⟨c,u,.inr m,p⟩
    · rintro ⟨c,u,(⟨rfl,rfl⟩|m),p⟩
      · exact .inl p
      · exact .inr ⟨c,u,m,p⟩

def proposals (F : Table (Fin n) I) (s : Fin n) : Measured Candidate (Frontier I) :=
  (N.initial s).bind fun A => (extend F (N.row s)).map fun B => A ∪ B

theorem mem_proposals (F : Table (Fin n) I) (s : Fin n) (v : I → ℕ) :
    v ∈ (N.proposals F s).value ↔ (N.system.accepts s ∧ v = 0) ∨
      ∃ a t, N.system.edge s a t ∧ ∃ w ∈ F t, a + w = v := by
  cases e : N.exit s <;>
    simp [proposals,Measured.bind,Measured.map,Measured.pure,initial,system,e,mem_extend]

def step (F : Table (Fin n) I) (s : Fin n) := (N.proposals F s).map prune

def run (k : ℕ) := Measured.layers (fun _ => ∅) (fun _ => N.step) k

theorem run_succ (k : ℕ) (s : Fin n) :
    (N.run (k+1)).value s = prune (N.proposals (N.run k).value s).value := by
  rw [run,Measured.layer_succ]; rfl

theorem through (k : ℕ) : N.system.Through k (N.run k).value := by
  induction k with
  | zero => exact Through.zero _
  | succ k ih =>
    constructor
    · intro s
      rw [run_succ]
      exact prune_thin _
    · intro s n v p lt
      rw [run_succ]
      apply Covered.trans _ (prune_covers _) v (mem_singleton_self v)
      intro u hu
      rw [mem_singleton.mp hu]
      cases p with
      | stop e => exact ⟨_,(N.mem_proposals ..).mpr (.inl ⟨e,rfl⟩),le_rfl⟩
      | @step _ t a b m e q =>
        obtain ⟨w,hw,le⟩ := ih.upper q (by omega)
        exact ⟨_,(N.mem_proposals ..).mpr (.inr ⟨a,t,e,w,hw,rfl⟩),
          fun i => Nat.add_le_add_left (le i) _⟩
    · intro s v hv
      rw [run_succ] at hv
      rcases (N.mem_proposals ..).mp (prune_sub _ hv) with ⟨ok,rfl⟩|⟨a,t,e,w,hw,rfl⟩
      · exact ⟨0,by omega,.stop ok⟩
      · obtain ⟨m,lt,p⟩ := ih.attained _ _ hw
        exact ⟨m+1,by omega,.step e p⟩

theorem exact_of_eq {k : ℕ} (eq : (N.run k).value = (N.run (k+1)).value) :
    N.system.Exact (N.run k).value := by
  apply (N.through k).exact
  have covers (s) : Covered (N.proposals (N.run k).value s).value ((N.run k).value s) := by
    conv_rhs => rw [eq, N.run_succ]
    exact prune_covers _
  constructor
  · exact fun s h => covers s 0 ((N.mem_proposals ..).mpr (.inl ⟨h,rfl⟩))
  · exact fun s a t e w hw => covers s (a+w) ((N.mem_proposals ..).mpr (.inr ⟨a,t,e,w,hw,rfl⟩))

theorem stable_iff [DecidableEq I] :
    (N.run n).value = (N.run (n+1)).value ↔ ∃ b, N.system.Bounded b := by
  refine ⟨fun eq => (N.exact_of_eq eq).bounded,?_⟩
  rintro ⟨b,h⟩
  obtain ⟨F,exactF⟩ := h.exact
  exact ((N.through n).unique (exactF.through (by simp))).trans
    ((exactF.through (by simp)).unique (N.through (n+1)))

/-- `none` detects unbounded cost over all successful runs across all states. -/
def solve : Measured Candidate (Option (Table (Fin n) I)) :=
  (N.run n).bind fun F => (Measured.tabulate (N.step F)).map fun G =>
    if ∀ s, F s = G s then some F else none

theorem solve_value :
    N.solve.value = if (N.run n).value = (N.run (n+1)).value
      then some (N.run n).value else none := by
  simp only [solve,run,Measured.layers,Measured.bind,Measured.map,Measured.tabulate_value]
  simp [funext_iff]

theorem solve_some [DecidableEq I] (F : Table (Fin n) I) :
    N.solve.value = some F ↔ N.system.Exact F := by
  rw [solve_value]
  split
  · next e =>
    have h := N.exact_of_eq e
    exact ⟨fun a => Option.some.inj a ▸ h,fun g => congrArg some (h.unique g)⟩
  · next e =>
    exact ⟨by simp,fun h => False.elim (e (N.stable_iff.mpr h.bounded))⟩

theorem solve_none [DecidableEq I] :
    N.solve.value = none ↔ ¬ ∃ b, N.system.Bounded b := by
  rw [solve_value,← N.stable_iff]
  split <;> simp_all

def exits := ∑ s, if N.exit s then 1 else 0
def arcs := ∑ s, (N.row s).length

theorem step_cost (F : Table (Fin n) I) (s : Fin n) :
    (N.step F s).cost = (if N.exit s then 1 else 0) +
      ((N.row s).map fun e => (F e.2).card).sum := by
  have aux (l : List ((I → ℕ) × Fin n)) :
      (extend F l).cost = (l.map fun e => (F e.2).card).sum := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [extend,Measured.bind,Measured.map,ih]
  cases h : N.exit s <;> simp [step,proposals,initial,h,Measured.bind,Measured.map,Measured.pure,aux]

theorem run_cost (k : ℕ) :
    (N.run k).cost = ∑ j ∈ range k, ∑ s, ((if N.exit s then 1 else 0) +
      ((N.row s).map fun e => ((N.run j).value e.2).card).sum) := by
  simp only [run,Measured.layers_cost,step_cost]

theorem solve_cost : N.solve.cost = (N.run (n+1)).cost := rfl

theorem round_bound (w : ℕ) (F : Table (Fin n) I) (bound : ∀ s, (F s).card ≤ w) :
    (Measured.tabulate (N.step F)).cost ≤ N.exits + N.arcs * w := by
  simp only [Measured.tabulate_cost,step_cost,sum_add_distrib,arcs,sum_mul]
  refine Nat.add_le_add_left (sum_le_sum fun s _ => ?_) _
  generalize N.row s = l
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ w]
    exact Nat.add_le_add (bound _) ih

theorem rounds_bound (w k : ℕ) (bound : ∀ j, j ≤ k → ∀ s, ((N.run j).value s).card ≤ w) :
    (N.run (k+1)).cost ≤ (k+1) * N.exits + k * (N.arcs * w) := by
  induction k with
  | zero =>
    have h := N.round_bound 0 (fun _ => ∅) (by simp)
    simpa only [run,Measured.layers,Measured.bind,Measured.pure,Nat.zero_add,mul_zero,zero_mul,
      one_mul,add_zero] using h
  | succ k ih =>
    have le := ih (fun j hj => bound j (by omega))
    have step := N.round_bound _ _ (bound (k+1) le_rfl)
    change (N.run (k+1)).cost + (Measured.tabulate (N.step (N.run (k+1)).value)).cost ≤ _
    rw [Nat.succ_mul (k+1),Nat.succ_mul k (N.arcs * w)]
    omega

theorem solve_bound [DecidableEq I] {b : I → ℕ} (h : N.system.Bounded b) :
    N.solve.cost ≤ (n+1) * N.exits + n * (N.arcs * (middle b).card) := by
  rw [N.solve_cost]
  exact N.rounds_bound _ _ (fun j _ => (N.through j).size h)

/-- Uniform upper bound for a single edge, including edges without an exit path. -/
def heaviest : I → ℕ :=
  univ.sup fun s => (N.row s).toFinset.sup Prod.fst

theorem run_weight {s : Fin n} {k : ℕ} {v : I → ℕ} (p : N.system.Run s k v) :
    ∀ i, v i ≤ k * N.heaviest i := by
  induction p with
  | stop => simp
  | @step s t a b k edge _ ih =>
    intro i
    have high : a ≤ N.heaviest :=
      (le_sup (f := Prod.fst) (List.mem_toFinset.mpr (show (a,t) ∈ N.row s from edge))).trans
        (le_sup (f := fun u => (N.row u).toFinset.sup Prod.fst) (mem_univ s))
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (high i) (ih i)

theorem solve_worst [DecidableEq I] :
    N.solve.cost ≤ (n+1) * N.exits +
      n * (N.arcs * (middle (fun i => (n-1) * N.heaviest i)).card) := by
  rw [N.solve_cost]
  apply N.rounds_bound
  intro j le s
  refine (box_width _ _).mpr le_rfl _ ?_ ((N.through j).thin _)
  intro v hv
  obtain ⟨k,lt,p⟩ := (N.through j).attained _ _ hv
  exact mem_box.mpr (fun i => (N.run_weight p i).trans (Nat.mul_le_mul_right _ (by omega)))

end Network
end AlgorithmAnalysis.Profile
