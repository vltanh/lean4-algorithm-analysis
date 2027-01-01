module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-! An eight-vertex example of nonconvergence to maximum flow.
There are three pairs L_i,R_i between s and t, with indices modulo 3.
The critical arcs are L_i to R_i, of capacities 1,r,1. All other
arcs have capacity 10. The first augmenting path uses pair 2.
Then rotate the roles of the three pairs at every augmentation. -/

@[expose] public section
namespace AlgorithmAnalysis.InfiniteFlow
open Filter Topology Real
noncomputable section
abbrev I := Fin 3

def r : ℝ := -goldenConj
theorem irr : Irrational r := goldenConj_irrational.neg
theorem pos : 0 < r := neg_pos.mpr goldenConj_neg
theorem small : r < 1 := by unfold r; linarith [neg_one_lt_goldenConj]
theorem golden : r^2 = 1-r := by unfold r; linarith [goldenConj_sq]
theorem third : r < 2/3 := by nlinarith [golden,pos]
def cap (i : I) : ℝ := if i = 1 then r else 1
theorem floorCap (i : I) : r ≤ cap i := by unfold cap; split; exact le_rfl; exact small.le

def cycle (x y z : I) :=
  (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 1 ∧ y = 2 ∧ z = 0)

theorem distinct : ∀ x y z, cycle x y z → x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  unfold cycle; decide

theorem rotations : ∀ x y z i j k, cycle x y z → cycle i j k →
    (i = x ∧ j = y ∧ k = z) ∨ (i = z ∧ j = x ∧ k = y) ∨
    (i = y ∧ j = z ∧ k = x) := by
  intro x y z i j k h g
  unfold cycle at *
  grind

structure Flow where
  enter : I → ℝ  -- s to L_i
  core : I → ℝ   -- L_i to R_i
  cross : I → ℝ  -- R_i to L_(i+1)
  turn : I → ℝ   -- R_i to R_(i+1)
  leave : I → ℝ  -- L_i to t
  direct : ℝ     -- R_2 to t

def value (f : Flow) := f.enter 0 + f.enter 1 + f.enter 2

def balanced (f : Flow) (i k : I) :=
  f.enter i + f.cross k = f.core i + f.leave i ∧
  f.core i + f.turn k = f.cross i + f.turn i + (if i = 2 then f.direct else 0)

def conserve (f : Flow) := ∀ i j k, cycle i j k → balanced f i k
def range (b : ℝ) (g : I → ℝ) := ∀ i, 0 ≤ g i ∧ g i ≤ b
def bounded (b : ℝ) (f : Flow) := range b f.enter ∧ range b f.cross ∧
  range b f.turn ∧ range b f.leave ∧ 0 ≤ f.direct ∧ f.direct ≤ b
def feasible (f : Flow) := conserve f ∧ bounded 10 f ∧ ∀ i, 0 ≤ f.core i ∧ f.core i ≤ cap i

def add (g : I → ℝ) (j : I) (a : ℝ) (i : I) := g i + if i = j then a else 0

/-- Path s, L_x, R_x, L_y, R_y, R_z, L_z, t. Only the final
critical edge is traversed in reverse. -/
def send (f : Flow) (x y z : I) (a : ℝ) : Flow :=
  ⟨add f.enter x a,add (add (add f.core x a) y a) z (-a),
   add f.cross x a,add f.turn y a,add f.leave z a,f.direct⟩

def residual (f : Flow) (i : I) := cap i-f.core i

def bottle (f : Flow) (x y z : I) :=
  min (10-f.enter x) (min (residual f x) (min (10-f.cross x) (min (residual f y)
    (min (10-f.turn y) (min (f.core z) (10-f.leave z))))))

theorem balance {f : Flow} (ok : conserve f) {x y z : I}
    (c : cycle x y z) (a : ℝ) : conserve (send f x y z a) := by
  intro i j k e
  obtain ⟨h,g⟩ := ok _ _ _ e
  obtain ⟨xy,yz,zx⟩ := distinct x y z c
  rcases rotations _ _ _ _ _ _ c e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [balanced,send,add,xy,yz,zx,Ne.symm xy,Ne.symm yz,Ne.symm zx] <;>
    constructor <;> linarith

theorem increment (f : Flow) (x y z : I) (a : ℝ) :
    value (send f x y z a) = value f+a := by
  fin_cases x <;> norm_num [value,send,add] <;> ring

theorem up {b a : ℝ} {f : Flow} (h : bounded b f) (p : 0 ≤ a)
    (x y z : I) : bounded (b+a) (send f x y z a) := by
  have w (g : I → ℝ) (e : range b g) (j : I) : range (b+a) (add g j a) := by
    intro i
    have := e i
    unfold add; split <;> constructor <;> linarith
  obtain ⟨u,v,q,l,t,r⟩ := h
  exact ⟨w _ u _,w _ v _,w _ q _,w _ l _,t,by dsimp [send]; linarith⟩

def start : Flow :=
  ⟨fun i => if i = 2 then 1 else 0,fun i => if i = 2 then 1 else 0,
    fun _ => 0,fun _ => 0,fun _ => 0,1⟩

def witness : Flow :=
  ⟨fun _ => 10,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 10,0⟩

theorem optimum_witness : feasible witness ∧ value witness = 30 := by
  have cp (i : I) : 0 ≤ cap i := pos.le.trans (floorCap i)
  norm_num [feasible,witness,conserve,balanced,bounded,range,value,cp]


theorem optimum : ∀ f, feasible f → value f ≤ value witness := by
  intro f h
  have e := h.2.1.1
  rw [optimum_witness.2,value]
  linarith [(e 0).2,(e 1).2,(e 2).2]

/-- The initial path s,L₂,R₂,t starts with zero flow and
saturates its unique unit-capacity arc. -/
theorem initial : min 10 (min (cap 2) 10) = 1 ∧ feasible start ∧ value start = 1 := by
  refine ⟨by norm_num [cap],⟨?_,?_,?_⟩,by norm_num [start,value]⟩
  · intro i j k _
    unfold balanced
    dsimp only [start]
    split <;> constructor <;> norm_num
  · norm_num [bounded,range,start]
    intro i; split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [start,cap,pos.le]

structure Stage where
  f : Flow
  x : I
  y : I
  z : I

def next (s : Stage) : Stage :=
  ⟨send s.f s.x s.y s.z (bottle s.f s.x s.y s.z),s.z,s.x,s.y⟩

def run : ℕ → Stage
  | 0 => ⟨start,0,1,2⟩
  | n+1 => next (run n)

structure Valid (s : Stage) (n : ℕ) : Prop where
  order : cycle s.x s.y s.z
  conservation : conserve s.f
  limit : bounded (value s.f) s.f
  amount : (1-r)*value s.f = 1-r^(n+1)
  a : residual s.f s.x = r^n
  b : residual s.f s.y = r^(n+1)
  c : residual s.f s.z = 0

theorem below {s : Stage} {n : ℕ} (v : Valid s n) : value s.f < 3 := by
  have a := v.amount
  have p := pow_pos pos (n+1)
  apply lt_of_mul_lt_mul_left _ (by linarith [small] : 0 ≤ 1-r)
  linarith [third]

theorem power (n : ℕ) : r^(n+1) ≤ r := by
  simpa using pow_le_pow_of_le_one pos.le small.le (show 1 ≤ n+1 by omega)

theorem bottleneck {s : Stage} {n : ℕ} (v : Valid s n) :
    bottle s.f s.x s.y s.z = r^(n+1) := by
  obtain ⟨a,b,c,d,_⟩ := v.limit
  have g := below v
  have h := (power n).trans small.le
  have rev : r^(n+1) ≤ s.f.core s.z := by
    have eq := v.c
    unfold residual at eq
    linarith [floorCap s.z,power n]
  have le : r^(n+1) ≤ r^n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_pos pos _).le small.le
  unfold bottle
  rw [v.a,v.b,min_eq_left (show r^(n+1) ≤ min (10-s.f.turn s.y)
      (min (s.f.core s.z) (10-s.f.leave s.z)) from
      le_min (by linarith [(c s.y).2]) (le_min rev (by linarith [(d s.z).2]))),
    min_eq_right (by linarith [(b s.x).2] : r^(n+1) ≤ 10-s.f.cross s.x),
    min_eq_right le,min_eq_right (by linarith [(a s.x).2])]

theorem invariant (n : ℕ) : Valid (run n) n := by
  induction n with
  | zero =>
    refine ⟨by unfold cycle; simp [run],initial.2.1.1,?_,?_,?_,?_,?_⟩
    · simp only [run,initial.2.2]
      norm_num [bounded,range,start]
      intro i; split <;> norm_num
    · simp [run,initial.2.2]
    all_goals norm_num [run,start,residual,cap]
  | succ n ih =>
    have h := ih.order
    obtain ⟨a,b,c⟩ := distinct _ _ _ h
    have p := bottleneck ih
    rw [run,next,p]
    constructor
    · dsimp; unfold cycle at *; grind
    · exact balance ih.conservation h _
    · dsimp only
      rw [increment]
      exact up ih.limit (pow_pos pos _).le _ _ _
    · dsimp only
      rw [increment,pow_succ r (n+1)]
      linarith [ih.amount]
    · have e := ih.c
      unfold residual at e
      simp [residual,send,add,c,Ne.symm b]
      linarith
    · have e := ih.a
      unfold residual at e
      simp [residual,send,add,a,Ne.symm c]
      rw [pow_succ r (n+1),pow_succ]
      nlinarith [congrArg (fun z => r^n*z) golden]
    · have e := ih.b
      unfold residual at e
      simp [residual,send,add,b,Ne.symm a]
      linarith

theorem legal (n : ℕ) : feasible (run n).f ∧
    0 < bottle (run n).f (run n).x (run n).y (run n).z := by
  have v := invariant n
  rw [bottleneck v]
  refine ⟨⟨v.conservation,?_,?_⟩,pow_pos pos _⟩
  · have h := below v
    obtain ⟨a,b,c,d,e,f⟩ := v.limit
    have q {g : I → ℝ} (w : range (value (run n).f) g) : range 10 g :=
      fun i => ⟨(w i).1,by linarith [(w i).2]⟩
    exact ⟨q a,q b,q c,q d,e,by linarith⟩
  · intro i
    have xy := v.order
    have cases : i = (run n).x ∨ i = (run n).y ∨ i = (run n).z := by
      unfold cycle at xy
      fin_cases i <;> simp <;> grind
    have bound (j : I) (m : ℕ) (e : residual (run n).f j = r^(m+1)) :
        0 ≤ (run n).f.core j ∧ (run n).f.core j ≤ cap j := by
      unfold residual at e
      constructor <;> linarith [power m,floorCap j,pow_pos pos (m+1)]
    rcases cases with rfl|rfl|rfl
    · cases n with
      | zero => norm_num [run,start,cap]
      | succ m => exact bound _ m v.a
    · exact bound _ n v.b
    · have e := v.c
      unfold residual at e
      constructor <;> linarith [floorCap (run n).z,pos]

theorem suboptimal :
    Tendsto (fun n => value (run n).f) atTop (𝓝 (1/(1-r))) ∧
    1/(1-r) < 3 ∧ value witness = 30 := by
  have q : 0 < 1-r := by linarith [small]
  refine ⟨?_,(div_lt_iff₀ q).mpr (by linarith [third]),optimum_witness.2⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small
  have e : (fun n => value (run n).f) = fun n => (1-r^n*r)/(1-r) := by
    funext n
    rw [eq_div_iff q.ne',mul_comm,← pow_succ]
    exact (invariant n).amount
  rw [e]
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (h.mul_const r)
  simpa using t.div_const (1-r)


theorem core_limit (i : I) :
    Tendsto (fun n => (run n).f.core i) atTop (𝓝 (cap i)) := by
  have low (n : ℕ) : cap i-r^n ≤ (run n).f.core i := by
    have v := invariant n
    have xy := v.order
    have cases : i = (run n).x ∨ i = (run n).y ∨ i = (run n).z := by
      unfold cycle at xy
      fin_cases i <;> simp <;> grind
    have a := v.a
    have b := v.b
    have c := v.c
    unfold residual at a b c
    have le := mul_le_of_le_one_right (pow_pos pos n).le small.le
    rw [← pow_succ] at le
    rcases cases with rfl|rfl|rfl <;> linarith [pow_pos pos n]
  have t := (tendsto_const_nhds (x := cap i)).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t)
    tendsto_const_nhds low (fun n => ((legal n).1.2.2 i).2)

def Approaches (f : Flow) :=
  ∀ i, Tendsto (fun n => (run n).f.enter i) atTop (𝓝 (f.enter i)) ∧
       Tendsto (fun n => (run n).f.core i) atTop (𝓝 (f.core i)) ∧
       Tendsto (fun n => (run n).f.cross i) atTop (𝓝 (f.cross i)) ∧
       Tendsto (fun n => (run n).f.turn i) atTop (𝓝 (f.turn i)) ∧
       Tendsto (fun n => (run n).f.leave i) atTop (𝓝 (f.leave i)) ∧
       Tendsto (fun n => (run n).f.direct) atTop (𝓝 f.direct)

theorem converge : ∃ f, Approaches f ∧ feasible f ∧ value f = 1/(1-r) ∧ value f < 3 := by
  have monotoneLimit (g : Flow → I → ℝ) (i : I)
      (step : ∀ f x y z a, 0 ≤ a → g f i ≤ g (send f x y z a) i)
      (bound : ∀ n, 0 ≤ g (run n).f i ∧ g (run n).f i ≤ 10) :
      ∃ t, Tendsto (fun n => g (run n).f i) atTop (𝓝 t) ∧ 0 ≤ t ∧ t ≤ 10 := by
    have m : Monotone (fun n => g (run n).f i) := by
      apply monotone_nat_of_le_succ
      intro n
      exact step _ _ _ _ _ (legal n).2.le
    have t := tendsto_atTop_ciSup m (show BddAbove _ from
      ⟨10,fun _ ⟨n,e⟩ => e ▸ (bound n).2⟩)
    exact ⟨_,t,ge_of_tendsto t (Eventually.of_forall fun n => (bound n).1),
      le_of_tendsto t (Eventually.of_forall fun n => (bound n).2)⟩
  have inc (g : I → ℝ) (i j : I) (a : ℝ) (h : 0 ≤ a) : g i ≤ add g j a i := by
    unfold add; split <;> linarith
  choose en hEn loEn hiEn using fun i => monotoneLimit Flow.enter i
    (fun f x _ _ a ha => inc _ _ x a ha) (fun n => (legal n).1.2.1.1 i)
  choose cr hCr loCr hiCr using fun i => monotoneLimit Flow.cross i
    (fun f x _ _ a ha => inc _ _ x a ha) (fun n => (legal n).1.2.1.2.1 i)
  choose tr hTr loTr hiTr using fun i => monotoneLimit Flow.turn i
    (fun f _ y _ a ha => inc _ _ y a ha) (fun n => (legal n).1.2.1.2.2.1 i)
  choose ex hEx loEx hiEx using fun i => monotoneLimit Flow.leave i
    (fun f _ _ z a ha => inc _ _ z a ha) (fun n => (legal n).1.2.1.2.2.2.1 i)
  have direct (n : ℕ) : (run n).f.direct = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  let f : Flow := ⟨en,cap,cr,tr,ex,1⟩
  have tends : Approaches f := fun i => ⟨hEn i,core_limit i,hCr i,hTr i,hEx i,
    by simp only [direct]; exact tendsto_const_nhds⟩
  have val : value f = 1/(1-r) :=
    tendsto_nhds_unique (((hEn 0).add (hEn 1)).add (hEn 2)) suboptimal.1
  refine ⟨f,tends,⟨?_,?_,?_⟩,val,val.trans_lt suboptimal.2.1⟩
  · intro i j k c
    constructor
    · have e (n : ℕ) := ((legal n).1.1 i j k c).1
      have t := (hEn i).add (hCr k)
      simp only [e] at t
      exact tendsto_nhds_unique t ((core_limit i).add (hEx i))
    · have e (n : ℕ) := ((legal n).1.1 i j k c).2
      have t := (core_limit i).add (hTr k)
      simp only [e,direct] at t
      exact tendsto_nhds_unique t (((hCr i).add (hTr i)).add tendsto_const_nhds)
  · exact ⟨fun i => ⟨loEn i,hiEn i⟩,fun i => ⟨loCr i,hiCr i⟩,fun i => ⟨loTr i,hiTr i⟩,
      fun i => ⟨loEx i,hiEx i⟩,by norm_num [f],by norm_num [f]⟩
  · exact fun i => ⟨pos.le.trans (floorCap i),le_rfl⟩

end
end AlgorithmAnalysis.InfiniteFlow
