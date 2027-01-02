module
public import AlgorithmAnalysis.Advanced.Reopening

/-! # Reopening with nearly unit edge costs

Replace each expensive edge by a two-step path through a fresh vertex.
Both branches descend one level at each step. Subtracting this baseline
and dividing by a common positive scale recovers integer excess labels.
Each fresh vertex takes its parent's priority and must run immediately.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reopening.Diamond
open Node

inductive Vertex
  | core (x : Node)
  | via (i : ℕ)
  deriving DecidableEq
open Vertex

/-- An arc carrying b costs 1 + a b. -/
def arcs : Vertex → List (Vertex × ℕ)
  | core (main 0) => [(core goal,0)]
  | core (main (i+1)) => [(via i,2^i),(core (gate i),0)]
  | core (gate i) | via i => [(core (main i),0)]
  | core goal => []

def level : Vertex → ℕ
  | core (main i) => 2*i+1
  | core (gate i) | via i => 2*i+2
  | core goal => 0

def sites : ℕ → List Vertex
  | 0 => [core (main 0),core goal]
  | n+1 => core (main (n+1))::via n::core (gate n)::sites n

theorem size (n : ℕ) :
    (sites n).length = 3*n+2 ∧ (sites n).Nodup ∧
    (∀ x, x ∈ sites n ↔ level x ≤ 2*n+1) ∧
    ((sites n).map (fun x => (arcs x).length)).sum = 4*n+1 := by
  induction n with
  | zero =>
    refine ⟨rfl,by simp [sites],?_,rfl⟩
    rintro (x|i)
    · cases x <;> simp [sites,level]
    · simp [sites,level]
  | succ n ih =>
    obtain ⟨l,nd,m,c⟩ := ih
    refine ⟨by simp [sites,l]; omega,by simp [sites,nd,m,level],?_,?_⟩
    · rintro (x|i)
      · cases x <;> simp [sites,m,level] <;> omega
      · simp [sites,m,level]; omega
    · simp only [sites,List.map_cons,List.sum_cons,c]
      simp [arcs]; omega

theorem down {x y : Vertex} {b : ℕ} (e : (y,b) ∈ arcs x) :
    level x = level y + 1 ∧ b ≤ delay (level x / 2) := by
  rcases x with x|i
  · rcases x with (_|i)|i|_ <;> simp [arcs] at e
    · obtain ⟨rfl,rfl⟩ := e
      simp [level]
    · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [level]
      · rw [show (2*(i+1)+1)/2=i+1 by omega,delay]; omega
      · omega
    · obtain ⟨rfl,rfl⟩ := e
      simp [level]
  · simp [arcs] at e
    obtain ⟨rfl,rfl⟩ := e
    simp [level]

def price (a : ℚ) (b : ℕ) := 1+a*b
inductive Route (a : ℚ) : Vertex → ℚ → Prop
  | stop : Route a (core goal) 0
  | edge {x y b w} (e : (y,b) ∈ arcs x) (p : Route a y w) : Route a x (price a b + w)

theorem optimal (a : ℚ) (pos : 0 < a) (x : Vertex) :
    Route a x (level x) ∧ ∀ w, Route a x w → (level x:ℚ) ≤ w := by
  constructor
  · have walk (i : ℕ) : Route a (core (main i)) (level (core (main i))) := by
      induction i with
      | zero =>
        simpa [level,price] using
          (Route.edge (x := core (main 0)) (b := 0) (by simp [arcs]) (Route.stop (a := a)))
      | succ i ih =>
        convert Route.edge (x := core (main (i+1))) (b := 0) (y := core (gate i)) (by simp [arcs])
          (Route.edge (b := 0) (by simp [arcs]) ih) using 1
        simp [level,price]; ring
    rcases x with (i|i|_)|i
    · exact walk i
    · convert Route.edge (x := core (gate i)) (b := 0) (by simp [arcs]) (walk i) using 1
      simp [level,price]; ring
    · simpa [level] using (Route.stop (a := a))
    · convert Route.edge (x := via i) (b := 0) (by simp [arcs]) (walk i) using 1
      simp [level,price]; ring
  · intro w p
    induction p with
    | stop => simp [level]
    | @edge x y b w e p ih =>
      rw [(down e).1,Nat.cast_add,Nat.cast_one]
      unfold price
      linarith [show 0 ≤ a*b by positivity]

def credit (n : ℕ) : Vertex → ℤ
  | core x => bonus n x
  | via i => -↑(2^i:ℕ)

/-- The unscaled excess over the cost of descending one unit per level. -/
abbrev Labels := Vertex → ℕ
def priority (n : ℕ) (d : Labels) (x : Vertex) := (d x:ℤ) + credit n x
def heuristic (n : ℕ) (a : ℚ) (x : Vertex) := (level x:ℚ) + a*((credit n x:ℚ)-terminal n)
def distance (n : ℕ) (a : ℚ) (d : Labels) (x : Vertex) :=
  (2*n+1:ℚ) - level x + a*d x

theorem normalize (n : ℕ) (a : ℚ) (d : Labels) (x : Vertex) :
    distance n a d x + heuristic n a x =
      2*n+1 - a*terminal n + a*priority n d x := by
  simp [distance,heuristic,priority]
  ring

theorem earlier {n : ℕ} {a : ℚ} (pos : 0 < a) (d : Labels) (x y : Vertex) :
    distance n a d x + heuristic n a x < distance n a d y + heuristic n a y ↔
      priority n d x < priority n d y := by
  rw [normalize, normalize, add_lt_add_iff_left, mul_lt_mul_iff_right₀ pos]
  exact_mod_cast Iff.rfl

theorem improves {n : ℕ} {a : ℚ} (pos : 0 < a) (d e : Labels) (x : Vertex) :
    distance n a e x < distance n a d x ↔ e x < d x := by
  unfold distance
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ pos]
  exact_mod_cast Iff.rfl

theorem inconsistent (n i : ℕ) {a : ℚ} (pos : 0 < a) :
    (core (main i),0) ∈ arcs (core (gate i)) ∧
      price a 0 + heuristic n a (core (main i)) < heuristic n a (core (gate i)) := by
  refine ⟨by simp [arcs],?_⟩
  have p : (0:ℚ) < delay (i+1) := by rw [delay]; positivity
  simp only [price,heuristic,level,credit,bonus,Int.cast_natCast]
  push_cast
  linarith [mul_pos pos p]

theorem cost {x y : Vertex} {b : ℕ} {d e : Labels} (n : ℕ) (a : ℚ)
    (edge : (y,b) ∈ arcs x) (step : e y = d x + b) :
    distance n a e y = distance n a d x + price a b := by
  simp [distance,price,step,(down edge).1]
  ring

/-- Every relaxed edge strictly improves its destination, which is absent
from the remaining queue. The pending goal competes with every chosen key. -/
def Step (n : ℕ) (d : Labels) (x : Vertex) (q : List Vertex) (e : Labels) (u : List Vertex) :=
  (priority n d x < priority n d (core goal) ∧ ∀ y ∈ q, priority n d x < priority n d y) ∧
  u = ((arcs x).map Prod.fst).filter (· != core goal) ++ q ∧
  (∀ y b, (y,b) ∈ arcs x → y ∉ q ∧ e y < d y ∧ e y = d x + b) ∧
  ∀ y, y ∉ (arcs x).map Prod.fst → e y = d y

inductive Run (n : ℕ) : Labels → List Vertex → Labels → List Vertex → ℕ → Prop
  | one {d x q e u} (r : Step n d x q e u) : Run n d (x::q) e u 1
  | append {d q a t b u i j} (p : Run n d q a t i) (s : Run n a t b u j) :
      Run n d q b u (i+j)

/-- Between forks, the excess at the intermediate vertex exceeds the
label of the parallel gate by the surcharge of the expensive branch. -/
def lift (d : D) : Labels
  | core x => d x
  | via i => d (gate i)+2^i

private theorem first {n d q x} (h : Best n d x q) :
    priority n (lift d) (core x) < priority n (lift d) (core goal) ∧
      ∀ y ∈ q.map core, priority n (lift d) (core x) < priority n (lift d) y := by
  simp only [priority,lift,credit,List.forall_mem_map]
  unfold Best key at h
  exact_mod_cast h

/-- Queue potential accounts for the extra expansion at each fork. -/
private def potential (q : List Node) : ℕ :=
  (q.map fun x => match x with | gate _ => 2 | _ => 1).sum

private theorem simulate_one {n d x q e u} (h : Relax n d x q e u) :
    ∃ k, Run n (lift d) ((x::q).map core) (lift e) (u.map core) k ∧
      3*k + potential (x::q) = 4 + potential u := by
  obtain ⟨win,rfl,change,same⟩ := h
  have pick := first win
  cases x with
  | goal =>
    exact absurd win.1 (lt_irrefl _)
  | gate i =>
    obtain ⟨miss,lt,eq⟩ := change (main i) 1 (by simp [graph])
    simp only [dist] at eq
    have label : e (main i) = d (gate i) := by omega
    simp [graph] at same ⊢
    refine ⟨1,.one ⟨pick,by simp [arcs],?_,?_⟩,by simp [potential]; omega⟩
    · simp [arcs,lift,label,show d (gate i) < d (main i) by omega]
      exact fun _ h e => miss (e ▸ h)
    · rintro (y|j) <;> simp [arcs,lift,same]
      exact same y
  | main i =>
    cases i with
    | zero =>
      obtain ⟨miss,lt,eq⟩ := change goal (terminal n) (by simp [graph])
      simp only [dist] at eq
      have label : e goal = d (main 0) := by omega
      simp [graph] at same ⊢
      refine ⟨1,.one ⟨pick,by simp [arcs],?_,?_⟩,by simp [potential]; omega⟩
      · simp [arcs,lift,label,show d (main 0) < d goal by omega]
        exact fun _ h e => miss (e ▸ h)
      · rintro (y|j) <;> simp [arcs,lift,same]
        exact same y
    | succ i =>
      obtain ⟨m,ml,me⟩ := change (main i) (2+2^i) (by simp [graph])
      obtain ⟨g,gl,ge⟩ := change (gate i) 1 (by simp [graph])
      simp only [dist] at me ge
      have direct : e (main i) = d (main (i+1)) + 2^i := by omega
      have cheap : e (gate i) = d (main (i+1)) := by omega
      let middle := lift (write d (gate i) (d (main (i+1))))
      have fork : Run n (lift d) (core (main (i+1))::q.map core)
          middle (via i::core (gate i)::q.map core) 1 := by
        refine .one ⟨pick,by simp [arcs],?_,?_⟩
        · intro y b h
          simp [arcs] at h
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            simp [middle,lift,write,show d (main (i+1)) < d (gate i) by omega]
          grind
        · rintro (y|j) <;> simp [arcs,middle,lift,write] <;> grind
      have via_key : priority n middle (via i) = priority n (lift d) (core (main (i+1))) := by
        simp [priority,middle,lift,write,credit,bonus]
      have onward : Run n middle (via i::core (gate i)::q.map core)
          (lift e) (core (main i)::core (gate i)::q.map core) 1 := by
        refine .one ⟨?_,by simp [arcs],?_,?_⟩
        · rw [via_key]
          refine ⟨pick.1,?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl|w
          · simp [priority,middle,credit,lift,bonus,write,delay]
            positivity
          · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp w
            have ne : z ≠ gate i := by rintro rfl; contradiction
            simpa [middle,priority,lift,write,ne] using pick.2 (core z) (List.mem_map_of_mem hz)
        · simp [arcs,middle,lift,write,direct]
          exact ⟨fun _ h e => m (e ▸ h),by omega⟩
        · simp [graph] at same
          rintro (y|j) <;> simp [arcs,middle,lift,write]
          · intro ne
            by_cases eq : y = gate i
            · simp [eq,cheap]
            · simp [eq,same y ne eq]
          · by_cases eq : j = i
            · simp [eq,cheap]
            · simp [eq,same (gate j) (by simp) (by simp [eq])]
      simp [graph]
      refine ⟨2,fork.append onward,by simp [potential]; omega⟩

private theorem simulate {n d q e u t} (r : Trace n d q e u t) :
    ∃ k, Run n (lift d) (q.map core) (lift e) (u.map core) k ∧
      3*k + potential q = 4*t + potential u := by
  induction r with
  | one h => exact simulate_one h
  | append _ _ ih jh =>
    obtain ⟨i,ri,ei⟩ := ih
    obtain ⟨j,rj,ej⟩ := jh
    exact ⟨i+j,ri.append rj,by omega⟩

theorem start_zero (n : ℕ) (a : ℚ) :
    distance n a (lift (initial n)) (core (main n)) = 0 := by
  simp [distance,level,lift,initial,write]

theorem exact_run (n : ℕ) :
    ∃ e, Run n (lift (initial n)) [core (main n)] e [] (4*2^n-3) ∧ e (core goal) = 0 := by
  obtain ⟨d,r,b,_⟩ := exponential n
  obtain ⟨i,p,e⟩ := simulate r
  simp [potential] at e
  have h : 4*2^n-3=i := by have := Nat.two_pow_pos n; omega
  rw [h]
  exact ⟨_,p,b⟩

private theorem mono_delay : Monotone delay := monotone_nat_of_le_succ fun i => by
  rw [delay]; have := Nat.two_pow_pos i; omega

private theorem gap {n : ℕ} {x : Vertex} (v : level x ≤ 2*n+1) :
    -(terminal n:ℤ) ≤ credit n x ∧ credit n x ≤ terminal n := by
  rcases x with (i|i|_)|i
  · simp [credit,bonus]
  · have h := mono_delay (show i+1 ≤ n by simp [level] at v; omega)
    simp [credit,bonus,terminal]
    omega
  · simp [credit,bonus]
  · have h := mono_delay (show i+1 ≤ n by simp [level] at v; omega)
    rw [delay] at h
    simp only [credit,terminal]
    have := Nat.two_pow_pos i; omega

/-- All edge weights lie in [1,1+ε). Both absolute and relative heuristic
errors are below ε away from the goal, yet every diamond forces reopening. -/
theorem near_unit (n : ℕ) (ε : ℚ) (pos : 0 < ε) :
    ∃ a : ℚ, 0 < a ∧
      (∀ x ∈ sites n, ∀ y b, (y,b) ∈ arcs x →
        y ∈ sites n ∧ 1 ≤ price a b ∧ price a b < 1+ε) ∧
      (∀ x ∈ sites n, 0 ≤ heuristic n a x ∧ heuristic n a x ≤ level x ∧
        (level x:ℚ) < heuristic n a x + ε ∧
        (x ≠ core goal → (level x:ℚ) < heuristic n a x + ε*level x)) ∧
      ∃ e, Run n (lift (initial n)) [core (main n)] e [] (4*2^n-3) ∧
        distance n a e (core goal) = 2*n+1 := by
  let a := min 1 ε / (2*(terminal n:ℚ)+1)
  have p : 0 < a := by unfold a; positivity
  have eq : a*(2*(terminal n:ℚ)+1) = min 1 ε := by unfold a; field_simp
  have small := (le_of_eq eq).trans (min_le_left _ _)
  have tiny := (le_of_eq eq).trans (min_le_right _ _)
  obtain ⟨_,_,mem,_⟩ := size n
  refine ⟨a,p,?_,?_,?_⟩
  · intro x hx y b hy
    obtain ⟨l,e⟩ := down hy
    have v := (mem x).mp hx
    have bound : (b:ℚ) ≤ terminal n := by
      have a := e.trans (mono_delay (show level x / 2 ≤ n by omega))
      exact_mod_cast (show b ≤ terminal n by unfold terminal; omega)
    refine ⟨(mem y).mpr (by omega),?_,?_⟩
    · unfold price
      exact le_add_of_nonneg_right (by positivity)
    · unfold price
      linarith [mul_le_mul_of_nonneg_left bound p.le,show 0 ≤ a*terminal n by positivity]
  · intro x hx
    by_cases h : x = core goal
    · simp [h,heuristic,level,credit,bonus,pos]
    obtain ⟨l,u⟩ := gap ((mem x).mp hx)
    have low : -(terminal n:ℚ) ≤ credit n x := by exact_mod_cast l
    have high : (credit n x:ℚ) ≤ terminal n := by exact_mod_cast u
    have above : (1:ℚ) ≤ level x := by
      exact_mod_cast (show 1 ≤ level x by rcases x with (i|i|_)|i <;> simp_all [level])
    have left := mul_le_mul_of_nonneg_left low p.le
    have right := mul_le_mul_of_nonneg_left high p.le
    unfold heuristic
    refine ⟨by linarith,by linarith,by linarith,fun _ => ?_⟩
    linarith [mul_le_mul_of_nonneg_left above pos.le]
  · obtain ⟨e,r,h⟩ := exact_run n
    exact ⟨e,r,by simp [distance,level,h]⟩

end AlgorithmAnalysis.Reopening.Diamond
