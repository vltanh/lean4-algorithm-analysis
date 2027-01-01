module
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! A* with strict improvements and reopening. A more expensive direct
arc wins the queue race against a two-edge alternative at each level.
The terminal is held separately as a pending goal. Labels subtract
the common distance baseline for the vertex. -/
@[expose] public section
namespace AlgorithmAnalysis.Reopening

inductive Node
  | main (i : ℕ)
  | gate (i : ℕ)
  | goal
  deriving DecidableEq
open Node
abbrev D := Node → ℕ
def delay : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k+delay k+1

def terminal (n : ℕ) := delay n + 1

def graph (n : ℕ) : Node → List (Node × ℕ)
  | main 0 => [(goal,terminal n)]
  | main (k+1) => [(main k,2+2^k),(gate k,1)]
  | gate k => [(main k,1)]
  | goal => []

def h (_n : ℕ) : Node → ℕ
  | main i => 2*i
  | gate i => 2*i+1+delay (i+1)
  | goal => 0

def dist (n : ℕ) : Node → ℕ
  | main i => 2*i + terminal n
  | gate i => 2*i+1 + terminal n
  | goal => 0

inductive Path (n : ℕ) : Node → ℕ → Prop
  | stop : Path n goal 0
  | arc {x y c w} (a : (y,c) ∈ graph n x) (p : Path n y w) : Path n x (c+w)

theorem optimal (n : ℕ) (x : Node) :
    Path n x (dist n x) ∧ ∀ w, Path n x w → dist n x ≤ w := by
  constructor
  · have a (i : ℕ) : Path n (main i) (2*i+terminal n) := by
      induction i with
      | zero =>
        simpa using Path.arc (x := main 0) (c := terminal n) (by simp [graph]) (Path.stop (n := n))
      | succ k ih =>
        rw [show 2*(k+1)+terminal n = 1+(1+(2*k+terminal n)) by omega]
        exact .arc (y := gate k) (by simp [graph]) (.arc (by simp [graph]) ih)
    cases x with
    | goal => exact .stop
    | main i => exact a i
    | gate i =>
      rw [dist,show 2*i+1+terminal n = 1+(2*i+terminal n) by omega]
      exact .arc (by simp [graph]) (a i)
  · intro w p
    induction p with
    | stop => exact le_rfl
    | @arc x y c w e p ih =>
      cases x with
      | goal => simp [graph] at e
      | gate i =>
        simp [graph] at e
        obtain ⟨rfl,rfl⟩ := e
        simp only [dist] at *
        omega
      | main i =>
        cases i with
        | zero =>
          simp [graph] at e
          obtain ⟨rfl,rfl⟩ := e
          simp [dist]
        | succ i =>
          simp [graph] at e
          have := Nat.two_pow_pos i
          rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [dist] at * <;> omega

def valid (n : ℕ) : Node → Prop
  | main i => i ≤ n
  | gate i => i < n
  | goal => True

theorem admissible (n : ℕ) (x : Node) (v : valid n x) :
    h n x ≤ dist n x ∧ dist n x ≤ h n x + terminal n := by
  have mono : Monotone delay := monotone_nat_of_le_succ fun i => by
    rw [delay]; have := Nat.two_pow_pos i; omega
  cases x with
  | goal => simp [h,dist]
  | main i => simp [h,dist]
  | gate i =>
    have m := mono (show i+1 ≤ n from v)
    simp only [h,dist,terminal]
    omega

def bonus (n : ℕ) : Node → ℕ
  | main _ => 0
  | gate i => delay (i+1)
  | goal => terminal n

def key (n : ℕ) (d : D) (x : Node) := d x + bonus n x

/-- A label b at x represents distance 2n+b+T−dist(x) in the
unscaled network. The queue priorities differ from normalized keys
by the same additive start constant 2n. -/
theorem normalize (n : ℕ) (d : D) (x : Node) :
    (2*n:ℤ) + d x + terminal n - dist n x + h n x = 2*n + (key n d x:ℤ) := by
  cases x <;> simp [key,h,dist,bonus] <;> omega

def write (d : D) (x : Node) (b : ℕ) : D := fun y => if y=x then b else d y

def Fresh (d : D) (k b : ℕ) :=
  b ≤ d goal ∧ ∀ i < k, b ≤ d (main i) ∧ b ≤ d (gate i)

def Waiting (n : ℕ) (d : D) (q : List Node) (k m : ℕ) :=
  m < terminal n ∧ ∀ x ∈ q, (∃ i ≥ k, x = gate i) ∧ m < key n d x

def Best (n : ℕ) (d : D) (x : Node) (q : List Node) :=
  key n d x < key n d goal ∧ ∀ y ∈ q, key n d x < key n d y


/-- The same transition condition for all popped vertices, using
the original graph and a label update expressed in original costs.
There is no stale copy of the improved key in the remaining queue. -/
def Relax (n : ℕ) (d : D) (x : Node) (q : List Node) (e : D) (u : List Node) :=
  Best n d x q ∧
  u = ((graph n x).map Prod.fst).filter (· != goal) ++ q ∧
  (∀ y c, (y,c) ∈ graph n x → y ∉ q ∧ e y < d y ∧
      e y + dist n x = d x + c + dist n y) ∧
  ∀ y, y ∉ (graph n x).map Prod.fst → e y = d y

inductive Trace (n : ℕ) : D → List Node → D → List Node → ℕ → Prop
  | one {d x q e u} (r : Relax n d x q e u) : Trace n d (x::q) e u 1
  | append {d q a t b u i j} (p : Trace n d q a t i) (s : Trace n a t b u j) :
      Trace n d q b u (i+j)


def Keep (d e : D) (k : ℕ) := ∀ i ≥ k, e (main i) = d (main i) ∧ e (gate i) = d (gate i)

theorem shift {n d q k m e j u} (w : Waiting n d q k m) (a : Keep d e k)
    (b : j ≤ k) (c : u ≤ m) : Waiting n e q j u := by
  refine ⟨c.trans_lt w.1,?_⟩
  intro x hx
  obtain ⟨⟨i,r,rfl⟩,h⟩ := w.2 x hx
  refine ⟨⟨i,b.trans r,rfl⟩,?_⟩
  rw [key,(a i r).2]
  exact c.trans_lt h

theorem best {n d q k m x} (w : Waiting n d q k m) (a : key n d x ≤ m) :
    Best n d x q :=
  ⟨(a.trans_lt w.1).trans_le (Nat.le_add_left _ _), fun y hy => a.trans_lt (w.2 y hy).2⟩

theorem clear_main {n d q k m} (w : Waiting n d q k m) (i : ℕ) : main i ∉ q := by
  intro h
  obtain ⟨_,_,z⟩ := (w.2 _ h).1
  contradiction

def work : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + work k + 1 + work k

theorem expand (n k b : ℕ) (d : D) (q : List Node) (start : d (main k)=b)
    (f : Fresh d k (b+2^k)) (w : Waiting n d q k (b+delay k)) :
    ∃ e, Trace n d (main k::q) e q (work k) ∧ Keep d e k ∧ Fresh e k b ∧ e goal=b := by
  induction k generalizing b d q with
  | zero =>
    have u : Best n d (main 0) q := best w (by simp [key,bonus,start,delay])
    have v : d (main 0) < d goal := by have := f.1; simp at this; omega
    have miss : goal ∉ q := by
      intro z
      obtain ⟨_,_,h⟩ := (w.2 _ z).1
      contradiction
    refine ⟨write d goal b,.one ⟨u,by simp [graph],?_,?_⟩,
      by simp [Keep,write],by simp [Fresh,write],by simp [write]⟩
    · simp [graph,write,miss,dist,start]; omega
    · intro y h
      simp [graph] at h
      simp [write,h]
  | succ k ih =>
    have p := Nat.two_pow_pos k
    have u : Best n d (main (k+1)) q := best w (by simp [key,bonus,start])
    rw [pow_succ] at f
    have z := f.2 k (Nat.lt_succ_self k)
    let e := write (write d (main k) (b+2^k)) (gate k) b
    have fork : Trace n d (main (k+1)::q) e (main k::gate k::q) 1 := by
      have miss : gate k ∉ q := by
        intro m
        obtain ⟨i,t,eq⟩ := (w.2 _ m).1
        simp at eq
        omega
      refine .one ⟨u,by simp [graph],?_,?_⟩
      · intro y c j
        simp [graph] at j
        rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp [e,write,clear_main w,miss,dist,start] <;> omega
      · intro y h
        simp [graph] at h
        simp [e,write,h.1,h.2]
    have a : Keep d e (k+1) := by
      intro i hi
      have ne : i ≠ k := by omega
      simp [e,write,ne]
    have first : Fresh e k (b+2^k+2^k) := by
      refine ⟨by have := f.1; simp [e,write]; omega,?_⟩
      intro i hi
      have ne : i ≠ k := by omega
      have := f.2 i (by omega)
      simp [e,write,ne]; omega
    have dly : b+2^k+delay k < b+delay (k+1) := by rw [delay]; omega
    have small := shift w a (Nat.le_succ k) dly.le
    have pending : Waiting n e (gate k::q) k (b+2^k+delay k) := by
      refine ⟨small.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact ⟨⟨k,le_rfl,rfl⟩,by simpa [key,e,write,bonus] using dly⟩
      · exact small.2 x m
    obtain ⟨g,r,eg,fg,_⟩ := ih (b+2^k) e (gate k::q) (by simp [e,write]) first pending
    have dg : Keep d g (k+1) := by
      intro i hi
      have eq := eg i (by omega)
      rw [eq.1,eq.2]
      exact a i hi
    have b1 : g (gate k)=b := by rw [(eg k le_rfl).2]; simp [e,write]
    have b2 : g (main k)=b+2^k := by rw [(eg k le_rfl).1]; simp [e,write]
    have pick : Best n g (gate k) q :=
      best (shift w dg le_rfl le_rfl) (by simp [key,b1,bonus])
    let l := write g (main k) b
    have pop : Trace n g (gate k::q) l (main k::q) 1 := by
      refine .one ⟨pick,by simp [graph],?_,?_⟩
      · simp [graph,clear_main w,l,write,b2,b1,dist]; omega
      · intro y h
        simp [graph] at h
        simp [l,write,h]
    have dl : Keep d l (k+1) := by
      intro i hi
      have ne : i ≠ k := by omega
      simpa [l,write,ne] using dg i hi
    have second : Fresh l k (b+2^k) := by
      refine ⟨by simpa [l,write] using fg.1,?_⟩
      intro i hi
      have ne : i ≠ k := by omega
      simpa [l,write,ne] using fg.2 i hi
    obtain ⟨o,t,lo,fo,v⟩ := ih b l q (by simp [l,write]) second
      (shift w dl (Nat.le_succ k) (by omega))
    refine ⟨o,((fork.append r).append pop).append t,?_,⟨v.ge,?_⟩,v⟩
    · intro i hi
      have := lo i (by omega)
      rw [this.1,this.2]
      exact dl i hi
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
      · rw [(lo i le_rfl).1,(lo i le_rfl).2]
        simp [l,write,b1]
      · exact fo.2 i lt


def initial (n : ℕ) : D := write (fun _ => 2^n) (main n) 0

theorem count (n : ℕ) : work n + 2 = 3*2^n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [work,pow_succ]; omega

def vertices : ℕ → List Node
  | 0 => [main 0,goal]
  | k+1 => main (k+1)::gate k::vertices k

theorem size (n : ℕ) :
    (vertices n).length = 2*n+2 ∧ (vertices n).Nodup ∧
      (∀ x, x ∈ vertices n ↔ valid n x) ∧
      ∀ t, ((vertices n).map (fun x => (graph t x).length)).sum = 3*n+1 := by
  induction n with
  | zero =>
    refine ⟨rfl,by simp [vertices],?_,fun _ => rfl⟩
    intro x; cases x <;> simp [vertices,valid]
  | succ k ih =>
    obtain ⟨l,a,b,c⟩ := ih
    refine ⟨by simp [vertices,l]; omega,by simp [vertices,a,b,valid],?_,?_⟩
    · intro x; cases x <;> simp [vertices,b,valid] <;> omega
    · intro t
      rw [vertices,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,c]
      simp [graph]; omega

theorem exponential (n : ℕ) :
    ∃ e, Trace n (initial n) [main n] e [] (3*2^n-2) ∧
      e goal = 0 ∧ dist n (main n) = 2*n+terminal n := by
  have f : Fresh (initial n) n (0+2^n) := by
    refine ⟨by simp [initial,write],?_⟩
    intro i hi
    simp [initial,write,show i ≠ n by omega]
  have w : Waiting n (initial n) [] n (0+delay n) := by simp [Waiting,terminal]
  obtain ⟨e,r,_,_,b⟩ := expand n n 0 _ [] (by simp [initial,write]) f w
  have a : 3*2^n-2 = work n := by have := count n; omega
  rw [a]
  exact ⟨e,r,b,rfl⟩

theorem inconsistent (n i : ℕ) :
    (main i,1) ∈ graph n (gate i) ∧ 1+h n (main i) < h n (gate i) := by
  have := Nat.two_pow_pos i
  refine ⟨by simp [graph],?_⟩
  simp only [h,delay]; omega

/-- For any positive error tolerance, scale every arc and the
heuristic by the same positive rational. This preserves all strict
queue comparisons as well as all distance improvements. -/
theorem scale (n : ℕ) (ε : ℚ) (pos : 0 < ε) :
    ∃ a : ℚ, 0 < a ∧
      (∀ x, valid n x → a*h n x ≤ a*dist n x ∧ a*dist n x < a*h n x + ε) ∧
      (∀ u v : ℕ, a*u < a*v ↔ u < v) ∧
      ∃ e, Trace n (initial n) [main n] e [] (3*2^n-2) ∧ e goal = 0 := by
  let a := ε/((terminal n:ℚ)+1)
  have p : 0 < a := by unfold a; positivity
  have eq : a*((terminal n:ℚ)+1) = ε := by unfold a; field_simp
  refine ⟨a,p,?_,?_,?_⟩
  · intro x v
    obtain ⟨l,u⟩ := admissible n x v
    have b : (dist n x:ℚ) ≤ h n x + (terminal n:ℚ) := by exact_mod_cast u
    refine ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast l) p.le,?_⟩
    linarith [mul_le_mul_of_nonneg_left b p.le]
  · intro u v
    rw [mul_lt_mul_iff_right₀ p]
    exact_mod_cast Iff.rfl
  · obtain ⟨e,r,b,_⟩ := exponential n
    exact ⟨e,r,b⟩

end AlgorithmAnalysis.Reopening
