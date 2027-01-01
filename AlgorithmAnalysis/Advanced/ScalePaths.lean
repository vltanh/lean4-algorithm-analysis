module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Integer negative-weight scaling, following the ScaleDown reduction
of Bernstein, Nanongkai and Wulff-Nilsen (arXiv:2203.03456).
The weak-diameter separator is an external randomized primitive.
Distances use a zero-edge source to every vertex in the scaling
subroutine. The final shortest-path query has a specified source. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.ScalePaths
open Finset
open scoped Classical
abbrev E (n : ℕ) := Fin n × Fin n
abbrev G (n : ℕ) := E n → Prop
abbrev W (n : ℕ) := E n → ℤ
abbrev Price (n : ℕ) := Fin n → ℤ
variable {n : ℕ} {g : G n} {w : W n} {x y z : Fin n} {l r : List (E n)}
variable {B : ℤ}

inductive Walk (g : G n) : Fin n → Fin n → List (E n) → Prop
  | stop (x : Fin n) : Walk g x x []
  | step {x y z : Fin n} {l : List (E n)} : g (x,y) → Walk g y z l → Walk g x z ((x,y)::l)

def cost (w : W n) (l : List (E n)) := (l.map w).sum
def nonneg (g : G n) (w : W n) := ∀ {x p}, Walk g x x p → 0 ≤ cost w p
def add (w : W n) (B : ℤ) : W n := fun e => w e+B
def shift (w : W n) (p : Price n) : W n := fun e => w e+p e.1-p e.2
def visits (A : G n) (l : List (E n)) := (l.filter fun e => decide (A e)).length

theorem join (h : Walk g x y l) (k : Walk g y z r) : Walk g x z (l++r) := by
  induction h with
  | stop => exact k
  | step e _ ih => exact .step e (ih k)

theorem edges (h : Walk g x y l) : ∀ e∈l, g e := by
  induction h with
  | stop => simp
  | step e _ ih => simp [e]; exact fun _ _ => ih _

theorem slice (h : Walk g x y l) (m : z ∈ l.map Prod.fst) :
    ∃ a b, l=a++b ∧ Walk g x z a ∧ Walk g z y b := by
  induction h with
  | stop => simp at m
  | @step x u y l e t ih =>
    simp only [List.map_cons,List.mem_cons] at m
    rcases m with m|m
    · subst z
      exact ⟨[],_,rfl,.stop _,.step e t⟩
    obtain ⟨a,b,rfl,v,q⟩ := ih m
    exact ⟨(x,u)::a,b,rfl,.step e v,q⟩

theorem plus (w : W n) (l r : List (E n)) : cost w (l++r) = cost w l+cost w r := by
  simp [cost]
theorem split (A : G n) (l r : List (E n)) :
    visits A (l++r) = visits A l + visits A r := by simp [visits]

theorem erase_cycle (ok : nonneg g w) (A : G n) (h : Walk g x y l) :
    (l.map Prod.fst).Nodup ∨ ∃ r, Walk g x y r ∧ r.length < l.length ∧
      cost w r ≤ cost w l ∧ visits A r ≤ visits A l := by
  induction h with
  | stop => exact .inl (by simp)
  | @step x u y l e t ih =>
    by_cases a : x ∈ l.map Prod.fst
    · obtain ⟨b,c,rfl,hb,hc⟩ := slice t a
      have q := ok (.step e hb)
      refine .inr ⟨c,hc,by simp; omega,?_,?_⟩
      · rw [← List.cons_append,plus]; omega
      rw [← List.cons_append,split]; omega
    rcases ih with j|⟨r,h,m,k,v⟩
    · exact .inl (by simp [a,j])
    refine .inr ⟨_,.step e h,by simp [m],?_,?_⟩
    · simp only [cost,List.map_cons,List.sum_cons] at k ⊢; omega
    simp only [visits,List.filter_cons] at v ⊢
    split <;> simp [v]

theorem simple {l : List (E n)} (ok : nonneg g w) (A : G n) (h : Walk g x y l) :
    ∃ r, Walk g x y r ∧ r.length ≤ n ∧ cost w r ≤ cost w l ∧ visits A r ≤ visits A l := by
  rcases erase_cycle ok A h with j|⟨r,t,m,k,v⟩
  · have u := (l.map Prod.fst).toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup j,List.length_map,Fintype.card_fin] at u
    exact ⟨l,h,u,le_rfl,le_rfl⟩
  obtain ⟨b,q,f,g,d⟩ := simple ok A t
  exact ⟨b,q,f,g.trans k,d.trans v⟩
termination_by l.length

theorem offset (w : W n) (B : ℤ) (l : List (E n)) :
    cost (add w B) l = cost w l + l.length*B := by
  induction l <;> simp [cost,add] at *; linarith

theorem telescope (h : Walk g x y l) (p : Price n) (w : W n) :
    cost (shift w p) l = cost w l + p x - p y := by
  induction h with
  | stop => simp [cost]
  | step _ _ ih => simp only [cost,shift,List.map_cons,List.sum_cons] at *; linarith

theorem raised (ok : nonneg g w) (p : 0 ≤ B) : nonneg g (add w B) := by
  intro x l h
  rw [offset]
  exact add_nonneg (ok h) (by positivity)

theorem safe (ok : nonneg g w) (p : Price n) : nonneg g (shift w p) := by
  intro x l h; rw [telescope h]; linarith [ok h]


def floorAt (g : G n) (w : W n) (B : ℤ) := ∀ e, g e → -B ≤ w e

theorem lower (f : floorAt g w B) (h : Walk g x y l) : -(l.length:ℤ)*B ≤ cost w l := by
  induction h with
  | stop => simp [cost]
  | step e _ ih =>
    simp only [cost,List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons] at *
    linarith [f _ e]

/-- A source of zero-length arcs to all vertices. At phase k we
allow k marked arcs and arbitrary unmarked arcs. -/
def options (g : G n) (w : W n) (B : ℤ) (A : G n) (k : ℕ) (y : Fin n) :=
  (Icc (-(n:ℤ)*B) 0).filter fun v => ∃ x l, Walk g x y l ∧ visits A l ≤ k ∧ cost w l=v
def label (g : G n) (w : W n) (B : ℤ) (A : G n) (k : ℕ) (y : Fin n) : ℤ :=
  if h : (options g w B A k y).Nonempty then (options g w B A k y).min' h else 0

variable {A : G n} {k : ℕ}
theorem phase (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B) (A : G n) (k : ℕ) (y : Fin n) :
    let v := label g w B A k y
    (-(n:ℤ)*B ≤ v ∧ v ≤ 0) ∧
    (∃ x l, Walk g x y l ∧ visits A l ≤ k ∧ cost w l=v) ∧
    ∀ {x l}, Walk g x y l → visits A l ≤ k → v ≤ cost w l := by
  have h : (options g w B A k y).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨by rw [neg_mul]; exact neg_nonpos.mpr (by positivity),le_rfl⟩,
      y,[],.stop _,by simp [visits],rfl⟩⟩
  have u := mem_filter.mp (min'_mem _ h)
  have b := mem_Icc.mp u.1
  rw [label,dite_eq_left h]
  refine ⟨b,u.2,?_⟩
  intro x l t z
  obtain ⟨r,m,g',e,d⟩ := simple ok A t
  by_cases a : cost w r ≤ 0
  · have s : -(n:ℤ)*B ≤ cost w r :=
      (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast g')) p).trans (lower f m)
    exact (min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨s,a⟩,x,r,m,d.trans z,rfl⟩)).trans e
  exact b.2.trans ((le_of_not_ge a).trans e)

def price (g : G n) (w : W n) (B : ℤ) := label g w B (fun _ => True) n
def best (g : G n) (w : W n) (B : ℤ) (y : Fin n) (l : List (E n)) :=
  (∃ x, Walk g x y l) ∧ l.length ≤ n ∧ cost w l = price g w B y

theorem optimum (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B) (y : Fin n) :
    (∃ l, best g w B y l) ∧ ∀ {x l}, Walk g x y l → price g w B y ≤ cost w l := by
  obtain ⟨_,⟨x,l,t,_,a⟩,q⟩ := phase ok f p (fun _ => True) n y
  have v {u r} (m : Walk g u y r) : price g w B y ≤ cost w r := by
    obtain ⟨j,z,l,g,_⟩ := simple ok (fun _ => True) m
    exact (q z (by simpa [visits] using l)).trans g
  obtain ⟨j,z,b,d,_⟩ := simple ok (fun _ => True) t
  exact ⟨⟨j,⟨x,z⟩,b,le_antisymm (d.trans_eq a) (v z)⟩,v⟩

theorem settle (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B)
    (h : best g w B y l) (k' : visits A l ≤ k) :
    label g w B A k y = price g w B y := by
  obtain ⟨_,⟨_,_,t,_,a⟩,q⟩ := phase ok f p A k y
  obtain ⟨⟨_,z⟩,_,v⟩ := h
  exact le_antisymm ((q z k').trans_eq v) (((optimum ok f p y).2 t).trans_eq a)

theorem feasible (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B) (e : g (x,y)) :
    price g w B y ≤ price g w B x + w (x,y) := by
  obtain ⟨l,⟨s,t⟩,_,a⟩ := (optimum ok f p x).1
  have u := (optimum ok f p y).2 (join t (.step e (.stop _)))
  rw [plus,a] at u
  simpa [cost] using u

theorem scale (ok : nonneg g w) (f : floorAt g w (2*B)) (p : 0≤B) :
    let q := price g (add w B) B
    floorAt g (shift w q) B ∧ nonneg g (shift w q) ∧
    ∀ y, -(n:ℤ)*B ≤ q y ∧ q y ≤ 0 := by
  have l : floorAt g (add w B) B := by
    intro e t
    rw [add]; linarith [f e t]
  refine ⟨?_,safe ok _,fun y => (phase (raised ok p) l p (fun _ => True) n y).1⟩
  rintro ⟨x,y⟩ e
  have a := feasible (raised ok p) l p e
  simp only [add,shift] at a ⊢
  linarith


/-- Bellman step on marked arcs followed by a maximal unmarked
closure. Reweighting by a feasible price on unmarked arcs permits
one nonnegative shortest-path closure. -/
def relax (g : G n) (w : W n) (A : G n) (prev next : Price n) :=
  (∀ y, next y ≤ 0) ∧ ∀ x y, g (x,y) →
    next y ≤ (if A (x,y) then prev x else next x) + w (x,y)

theorem bellman (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B) (A : G n) (k : ℕ) :
    let prev := label g w B A k
    let next := label g w B A (k+1)
    relax g w A prev next ∧ ∀ q, relax g w A prev q → ∀ y, q y ≤ next y := by
  have H {i x y} (e : g (x,y)) (d : i + (if A (x,y) then 1 else 0) ≤ k+1) :
      label g w B A (k+1) y ≤ label g w B A i x + w (x,y) := by
    obtain ⟨_,⟨s,l,t,v,z⟩,_⟩ := phase ok f p A i x
    have a := (phase ok f p A (k+1) y).2.2 (join t (.step e (.stop _))) (by
      rw [split]
      by_cases b : A (x,y) <;> simp [visits,b] at v d ⊢ <;> omega)
    rw [plus,z] at a
    simpa [cost] using a
  refine ⟨⟨fun y => (phase ok f p A _ y).1.2,?_⟩,?_⟩
  · intro x y h
    split <;> apply H h <;> split <;> first | contradiction | omega
  intro q a y
  obtain ⟨_,⟨x,l,t,v,z⟩,_⟩ := phase ok f p A (k+1) y
  rw [← z]
  have aux {x y l} (t : Walk g x y l) : ∀ {u b}, Walk g u x b →
      visits A (b++l) ≤ k+1 → q x ≤ cost w b → q y ≤ cost w (b++l) := by
    induction t with
    | stop => intro u b _ _ h; simpa
    | @step x y z r e h ih =>
      intro u b P L C
      have v := a.2 _ _ e
      rw [show b++(x,y)::r = (b++[(x,y)])++r by simp] at L ⊢
      apply ih (join P (.step e (.stop _))) L
      rw [plus,show cost w [(x,y)] = w (x,y) by simp [cost]]
      split at v
      next d =>
        have m : visits A [(x,y)] = 1 := by simp [visits,d]
        rw [split,split,m] at L
        have i := (phase ok f p A k x).2.2 P (by omega)
        exact v.trans (add_le_add i le_rfl)
      exact v.trans (add_le_add C le_rfl)
  exact aux t (.stop _) v (by simpa [cost] using a.1 x)

def internal (g : G n) (part : Fin n → Fin n) : G n :=
  fun e => g e ∧ part e.1=part e.2
def clipped (w : W n) : W n := fun e => max 0 (w e)
def diameter (g : G n) (w : W n) (part : Fin n → Fin n) (D : ℤ) :=
  ∀ x y, part x=part y → ∃ r, Walk g y x r ∧ cost w r ≤ D

theorem block {part : Fin n → Fin n} (h : Walk (internal g part) x y l) :
    Walk g x y l ∧ part x=part y := by
  induction h with
  | stop => exact ⟨.stop _,rfl⟩
  | step e _ ih => exact ⟨.step e.1 ih.1,e.2.trans ih.2⟩

theorem clipped_sum (B : ℤ) (p : 0≤B) (f : floorAt g w B) (h : Walk g x y l) :
    cost (clipped w) l ≤ cost w l + l.length*B := by
  induction h with
  | stop => simp [cost]
  | step e _ ih =>
    have m := f _ e
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,clipped,Nat.cast_add,Nat.cast_one] at *
    rw [max_def]; split <;> linarith

theorem shorter (ok : nonneg g w) (p : 0<B) {part : Fin n → Fin n} {d : ℕ}
    (q : diameter g (clipped (add w B)) part (d*B))
    (h : Walk (internal g part) x y l) (a : cost (add w B) l ≤ 0) : l.length ≤ d := by
  obtain ⟨u,v⟩ := block h
  obtain ⟨r,t,e⟩ := q x y v
  have z := ok (join u t)
  have b : cost w r ≤ cost (clipped (add w B)) r := by
    clear z t e
    induction r with
    | nil => exact le_rfl
    | cons i r ih =>
      simp only [cost,List.map_cons,List.sum_cons] at ih ⊢
      exact add_le_add ((show w i ≤ add w B i by rw [add];omega).trans (le_max_right ..)) ih
  rw [plus] at z
  rw [offset] at a
  have : (l.length:ℤ) ≤ d := le_of_mul_le_mul_right (by linarith) p
  exact_mod_cast this

def patch (part : Fin n → Fin n) (q : Price n) (B : ℤ) : Price n :=
  fun x => q x - (part x).val*((n:ℤ)+1)*B

theorem fix (f : floorAt g w B) (p : 0≤B) {part : Fin n → Fin n} {q : Price n}
    (inside : ∀ e, internal g part e → 0≤shift w q e)
    (bounds : ∀ x, -(n:ℤ)*B ≤ q x ∧ q x ≤ 0)
    (dag : ∀ x y, g (x,y) → ¬A (x,y) → (part x).val ≤ (part y).val)
    (e : g (x,y)) (h : ¬A (x,y)) : 0≤shift w (patch part q B) (x,y) := by
  rcases (dag x y e h).eq_or_lt with j|j
  · have t := inside _ ⟨e,Fin.ext j⟩
    simp only [shift,patch,j] at *
    linarith
  have a : ((part x).val:ℤ)+1 ≤ (part y).val := by exact_mod_cast j
  have b := mul_le_mul_of_nonneg_right a (show 0≤((n:ℤ)+1)*B by positivity)
  simp only [shift,patch]
  linarith [f _ e,(bounds x).1,(bounds y).2]


def expected {Ω : Type} [Fintype Ω] (μ : Ω → ℚ) (X : Ω → ℚ) := ∑ a, μ a * X a
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℚ} {cut : Ω → G n} {K : ℚ} {d : ℕ}

def rate (μ : Ω → ℚ) (cut : Ω → G n) (w : W n) (e : E n) (B : ℤ) (d : ℕ) (K : ℚ) :=
  (n:ℚ)*d*B * expected μ (fun a => if cut a e then 1 else 0) ≤
    n*K*(clipped w e:ℚ)+d*B

theorem crossings (h : Walk g x y l)
    (law : ∀ e, g e → rate μ cut w e B d K) :
    (n:ℚ)*d*B * expected μ (fun a => visits (cut a) l) ≤
      n*K*(cost (clipped w) l:ℚ)+l.length*d*B := by
  induction l generalizing x with
  | nil => simp [visits,expected,cost]
  | cons e r ih =>
    have v := edges h
    have t : (n:ℚ)*d*B * expected μ (fun a => visits (cut a) r) ≤
        n*K*(cost (clipped w) r:ℚ)+r.length*d*B := by
      cases h with
      | step e k => exact ih k
    have f (a : Ω) : (visits (cut a) (e::r):ℚ) =
        (if cut a e then 1 else 0) + (visits (cut a) r:ℚ) := by
      by_cases b : cut a e <;> simp [visits,b,add_comm]
    have b := law e (v _ (by simp))
    unfold rate expected at b
    unfold expected at t ⊢
    simp only [f,mul_add,sum_add_distrib,cost,List.map_cons,List.sum_cons,List.length_cons] at *
    push_cast at *
    linarith

theorem few (p : 0<B) (D : 0<d) (k : 0≤K)
    (f : floorAt g w B) (h : Walk g x y l) (a : cost w l ≤ 0)
    (length : l.length ≤ n) (short : l.length ≤ 2*d)
    (law : ∀ e, g e → rate μ cut w e B d K) :
    expected μ (fun a => visits (cut a) l) ≤ 2*K+1 := by
  have v := crossings h law
  have u : 0 < (n:ℚ) := by exact_mod_cast (Fin.pos x)
  have L : (cost (clipped w) l:ℚ) ≤ 2*d*(B:ℚ) := by
    have e := mul_le_mul_of_nonneg_right (show (l.length:ℤ)≤2*d by exact_mod_cast short) p.le
    exact_mod_cast (show cost (clipped w) l ≤ 2*d*B by linarith [clipped_sum B p.le f h])
  apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℚ)*d*B)
  have z : (l.length:ℚ) ≤ n := by exact_mod_cast length
  linarith [mul_le_mul_of_nonneg_left L (show 0≤(n:ℚ)*K by positivity),
    mul_le_mul_of_nonneg_right z (show 0≤(d:ℚ)*B by positivity)]

/-- Settle each vertex after the number of cut arcs on one fixed
shortest path. No independence among the cut indicators is used. -/
def batches (mu : Ω → ℚ) (cut : Ω → G n) (paths : Fin n → List (E n)) :=
  (n:ℚ) + ∑ v, expected mu (fun a => visits (cut a) (paths v))

theorem layer (p : 0<B) (D : 0<d) (k : 0≤K) (ok : nonneg g w)
    (f : floorAt g w B) (paths : Fin n → List (E n))
    (h : ∀ y, best g w B y (paths y) ∧ (paths y).length≤2*d)
    (law : ∀ e, g e → rate μ cut w e B d K) :
    batches μ cut paths ≤ n*(2*K+2) ∧
    ∀ y a t, visits (cut a) (paths y) ≤ t → label g w B (cut a) t y = price g w B y := by
  refine ⟨?_,fun y _ _ t => settle ok f p.le (h y).1 t⟩
  have u (y : Fin n) : expected μ (fun a => visits (cut a) (paths y)) ≤ 2*K+1 := by
    obtain ⟨⟨⟨x,u⟩,l,e⟩,t⟩ := h y
    exact few p D k f u (e.trans_le (phase ok f p.le (fun _ => True) n y).1.2) l t law
  have t := sum_le_sum (s:=univ) (fun i _ => u i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  unfold batches
  linarith

def scales : ℕ → G n → W n → Price n
  | 0,_,_ => fun _ => 0
  | r+1,g,w =>
    let q := price g (add w (2^r)) (2^r)
    fun x => q x + scales r g (shift w q) x

theorem repeated (ok : nonneg g w) (r : ℕ) (f : floorAt g w (2^r)) :
    let q := scales r g w
    floorAt g (shift w q) 1 ∧ nonneg g (shift w q) ∧
      ∀ y, -(n:ℤ)*(2^r-1) ≤ q y ∧ q y ≤ 0 := by
  dsimp only
  induction r generalizing w with
  | zero =>
    have e : shift w (scales 0 g w) = w := by ext; simp [shift,scales]
    rw [e]; exact ⟨by simpa using f,ok,by simp [scales]⟩
  | succ r ih =>
    rw [pow_succ'] at f
    let q := price g (add w (2^r)) (2^r)
    obtain ⟨u,v,t⟩ := scale ok f (by positivity)
    obtain ⟨a,b,c⟩ := ih v u
    have z : shift w (scales (r+1) g w) = shift (shift w q) (scales r g (shift w q)) := by
      ext; simp only [shift,scales,q]; ring
    rw [z]
    refine ⟨a,b,fun y => ?_⟩
    specialize t y; specialize c y
    simp only [scales,pow_succ] at *
    constructor <;> linarith


/-- An outcome of the low-diameter decomposition supplies a topological
number for every component of the graph after deleting the cut. -/
structure Separator (Ω : Type) [Fintype Ω] (n : ℕ) where
  law : Ω → ℚ
  positive : ∀ a, 0 ≤ law a
  unit : ∑ a, law a = 1
  mark : G n → ℕ → Ω → G n
  part : G n → ℕ → Ω → Fin n → Fin n

variable (D : Separator Ω n)

def contract (g : G n) (h : ℕ) (a : Ω) := internal g (D.part g h a)

def admissible (w : W n) (B : ℤ) (K : ℚ) :=
  ∀ (g : G n) (h : ℕ) (a : Ω),
    diameter g (clipped (add w B)) (D.part g h a) ((2:ℕ)^h * B) ∧
    (∀ x y, g (x,y) → ¬ D.mark g h a (x,y) →
      (D.part g h a x).val ≤ (D.part g h a y).val) ∧
    ∀ e, g e → rate D.law (D.mark g h) (add w B) e B (2^h) K

def selected (g : G n) (w : W n) (B : ℤ) (y : Fin n) :=
  if t : ∃ l, best g w B y l then t.choose else []

theorem consistent (ok : nonneg g w) (p : 0≤B) (f : floorAt g w B) (y : Fin n) :
    best g w B y (selected g w B y) := by
  have e := (optimum ok f p y).1
  rw [selected,dite_eq_left e]
  exact e.choose_spec

/-- H charges one vertex batch, including incident scans on bounded
outdegree graphs. C charges decomposition, component order and
offset construction. At depth zero a minimizing path uses ≤1 edge. -/
def work (w : W n) (B : ℤ) (C H : ℚ) : ℕ → G n → ℚ
  | 0,_ => 2*n*H
  | h+1,g => C + batches D.law (D.mark g h) (selected g (add w B) B)*H +
      expected D.law (fun a => work w B C H h (contract D g h a))

def short (g : G n) (w : W n) (B : ℤ) (h : ℕ) :=
  ∀ y l, best g (add w B) B y l → l.length ≤ 2^h

theorem smaller (ok : nonneg g w) (p : 0<B) (h : ℕ) (a : Ω)
    (t : admissible D w B K) :
    nonneg (contract D g h a) w ∧ short (contract D g h a) w B h := by
  refine ⟨fun l => ok (block l).1,?_⟩
  rintro y l ⟨⟨x,m⟩,_,e⟩
  apply shorter ok p (t g h a).1 m
  rw [e,price,label]
  split
  next q => exact (mem_Icc.mp (mem_filter.mp (min'_mem _ q)).1).2
  exact le_rfl

theorem reduction (ok : nonneg g w) (p : 0<B) (h : ℕ) (a : Ω)
    (t : admissible D w B K) (f : floorAt g w (2*B)) :
    let q := price (contract D g h a) (add w B) B
    let z := patch (D.part g h a) q B
    ∀ x y, g (x,y) → ¬D.mark g h a (x,y) → 0 ≤ shift (add w B) z (x,y) := by
  have F : floorAt g (add w B) B := by intro e u; rw [add];linarith [f _ u]
  have u : nonneg (contract D g h a) w := (smaller D ok p h a t).1
  have r : floorAt (contract D g h a) (add w B) B := fun e b => F _ b.1
  intro q z x y e b
  refine fix F p.le (q:=q) ?_ ?_ (t g h a).2.1 e b
  · rintro ⟨i,j⟩ w'
    have l := feasible (raised u p.le) r p.le (x:=i) (y:=j) w'
    change 0 ≤ add w B (i,j)+q i-q j
    unfold q; linarith
  intro i
  exact (phase (raised u p.le) r p.le (fun _ => True) n i).1

theorem cost_bound {C H : ℚ} (ok : nonneg g w) (p : 0<B) (f : floorAt g w (2*B))
    (t : admissible D w B K) (v : 0≤K) (u : 0≤H)
    (h : ℕ) (s : short g w B h) :
    work D w B C H h g ≤ 2*n*H + h*(C + n*(2*K+2)*H) := by
  induction h generalizing g with
  | zero => simp [work]
  | succ h ih =>
    have F : floorAt g (add w B) B := by intro e u; rw [add];linarith [f _ u]
    have j := consistent (raised ok p.le) p.le F
    have choices (y) : best g (add w B) B y (selected g (add w B) B y) ∧
        (selected g (add w B) B y).length ≤ 2*2^h :=
      ⟨j y,by rw [← pow_succ']; exact s _ _ (j y)⟩
    have ne : Nonempty Ω := by
      by_contra! e
      have := D.unit
      simp at this
    have a := (layer p (d:=2^h) (by positivity) v (raised ok p.le) F _
      choices (t g h (Classical.choice ne)).2.2).1
    have z : expected D.law (fun a => work D w B C H h (contract D g h a)) ≤
        2*n*H + h*(C+n*(2*K+2)*H) := by
      unfold expected
      conv_rhs => rw [← one_mul (2*(n:ℚ)*H + _),← D.unit,sum_mul]
      apply sum_le_sum
      intro a _
      obtain ⟨b,c⟩ := smaller D ok p h a t
      exact mul_le_mul_of_nonneg_left (ih b (fun e u => f e u.1) c) (D.positive a)
    rw [work,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right a u]


def inflate (w : W n) : W n := fun e => ((n:ℤ)+1)*w e

def finish (g : G n) (w : W n) (r : ℕ) :=
  add (shift (inflate w) (scales r g (inflate w))) 1

theorem inflated (w : W n) (l : List (E n)) :
    cost (inflate w) l = ((n:ℤ)+1)*cost w l := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    simp only [cost,inflate,List.map_cons,List.sum_cons] at *
    rw [ih,mul_add]

theorem prepared (ok : nonneg g w) (r : ℕ) (f : floorAt g (inflate w) (2^r)) :
    ∀ e, g e → 0 ≤ finish g w r e := by
  have u : nonneg g (inflate w) := by
    intro x p t
    rw [inflated]
    exact mul_nonneg (by positivity) (ok t)
  intro e t
  unfold finish add
  linarith [(repeated u r f).1 _ t]

theorem shortest (ok : nonneg g w) (h : Walk g x y l) (s : ℕ)
    (minimal : ∀ p, Walk g x y p → cost (finish g w s) l ≤ cost (finish g w s) p)
    (t : Walk g x y r) : cost w l ≤ cost w r := by
  obtain ⟨a,b,c,u,_⟩ := simple ok (fun _ => True) t
  apply le_trans _ u
  have z := minimal a b
  rw [finish,offset,offset,telescope h,telescope b,inflated,inflated] at z
  by_contra! v
  have f : cost w a + 1 ≤ cost w l := by omega
  linarith [mul_le_mul_of_nonneg_left f (by positivity : 0≤(n:ℤ)+1),
    show (a.length:ℤ) ≤ n by exact_mod_cast c,show (0:ℤ) ≤ l.length by omega]

def depth (n : ℕ) := Nat.log 2 n+1

def expense (oracle : W n → ℤ → Separator Ω n) (C H : ℚ) (g : G n) : ℕ → W n → ℚ
  | 0,_ => 0
  | r+1,w =>
    work (oracle w (2^r)) w (2^r) C H (depth n) g +
      expense oracle C H g r (shift w (price g (add w (2^r)) (2^r)))

theorem all_scales (oracle : W n → ℤ → Separator Ω n) {C H : ℚ}
    (t : ∀ w B, 0<B → admissible (oracle w B) w B K)
    (v : 0≤K) (u : 0≤H)
    (ok : nonneg g w) (r : ℕ) (f : floorAt g w (2^r)) :
    expense oracle C H g r w ≤ r*(2*n*H + (depth n:ℚ)*(C+n*(2*K+2)*H)) := by
  induction r generalizing w with
  | zero => simp [expense]
  | succ r ih =>
    rw [pow_succ'] at f
    obtain ⟨a,b,_⟩ := scale ok f (by positivity)
    have d : n ≤ 2^depth n := (Nat.lt_pow_succ_log_self (by decide) n).le
    have y := cost_bound (oracle w (2^r)) (C:=C) ok (by positivity) f
      (t w _ (by positivity)) v u (depth n) (fun _ _ e => e.2.1.trans d)
    rw [expense,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (ih b a) y

theorem width {p : Price n} (u : ∀ i, -(n:ℤ)*B ≤ p i ∧ p i ≤ 0)
    (z : 0≤B) (part : Fin n → Fin n) (i : Fin n) :
    -((n:ℤ)+1)^2*B ≤ patch part p B i ∧ patch part p B i ≤ 0 := by
  have t : ((part i).val:ℤ) ≤ n := by exact_mod_cast (part i).isLt.le
  have b := mul_le_mul_of_nonneg_right t (show 0 ≤ ((n:ℤ)+1)*B by positivity)
  unfold patch
  constructor
  · linarith [(u i).1]
  exact sub_nonpos.mpr ((u i).2.trans (by positivity))

theorem bit_range {p : Price n} {a b j : ℕ} (e : E n)
    (h : -(2:ℤ)^b ≤ w e ∧ w e ≤ 2^b)
    (u : ∀ i, -(2:ℤ)^a ≤ p i ∧ p i ≤ 0)
    (v : a≤j) (z : b≤j) :
    -(2:ℤ)^(j+1) ≤ shift w p e ∧ shift w p e ≤ 2^(j+1) := by
  have A := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) v
  have B := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) z
  rw [shift,pow_succ]
  constructor <;> linarith [(u e.1).1,(u e.1).2,(u e.2).1,(u e.2).2]

def changes (g : G n) (w : W n) (B : ℤ) (A : G n) (y : Fin n) :=
  (range n).filter fun i => label g w B A (i+1) y ≠ label g w B A i y

theorem improvements (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B)
    (A : G n) (h : best g w B y l) : (changes g w B A y).card ≤ visits A l := by
  have t : changes g w B A y ⊆ range (visits A l) := by
    intro i u
    apply mem_range.mpr
    by_contra! b
    exact (mem_filter.mp u).2 ((settle ok f p h (k:=i+1) (A:=A) (by omega)).trans
      (settle ok f p h b).symm)
  exact (card_le_card t).trans_eq (card_range _)

theorem base_phase (ok : nonneg g w) (f : floorAt g w B) (p : 0≤B)
    (A : G n) (y : Fin n) : label g w B A 0 y ≤ 0 ∧
      (∀ q : Price n, (∀ i, q i ≤ 0) →
        (∀ i j, g (i,j) → ¬A (i,j) → q j ≤ q i+w (i,j)) → q y ≤ label g w B A 0 y) := by
  obtain ⟨v,⟨x,l,h,d,e⟩,_⟩ := phase ok f p A 0 y
  refine ⟨v.2,?_⟩
  intro q z a
  have u {x y l} (h : Walk g x y l) (d : visits A l ≤ 0) : q y ≤ q x + cost w l := by
    induction h with
    | stop => simp [cost]
    | @step x j y r g' t ih =>
      by_cases b : A (x,j)
      · simp [visits,b] at d
      have k : visits A r ≤ 0 := by simpa [visits,b] using d
      rw [show cost w ((x,j)::r)=w (x,j)+cost w r by rfl]
      linarith [ih k,a _ _ g' b]
  linarith [u h d,z x]

end AlgorithmAnalysis.ScalePaths
