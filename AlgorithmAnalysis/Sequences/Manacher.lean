module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Log

/-! Manacher's algorithm without a separator alphabet. Parity p is 0 for
a gap before i and 1 for a center at i. Count symbol equality tests. -/
@[expose] public section
namespace AlgorithmAnalysis.Manacher
open Measured
variable {α : Type} {x : Array α} {p i k : ℕ}
inductive Test | pair

def Pal (x : Array α) (p i k : ℕ) :=
  k ≤ i ∧ i+p+k ≤ x.size ∧ ∀ j < k, x[i-1-j]? = x[i+p+j]?

def Best (x : Array α) (p i k : ℕ) :=
  Pal x p i k ∧ (k < i → i+p+k < x.size → x[i-1-k]? ≠ x[i+p+k]?)

theorem Best.iff (h : Best x p i k) (r : ℕ) : Pal x p i r ↔ r ≤ k := by
  obtain ⟨⟨a,b,c⟩,d⟩ := h
  constructor
  · rintro ⟨e,f,g⟩
    by_contra bad
    have bad := Nat.lt_of_not_ge bad
    exact d (by omega) (by omega) (g k bad)
  · intro le
    exact ⟨by omega,by omega,fun j hj => c j (by omega)⟩

def expand [DecidableEq α] (x : Array α) (p i k : ℕ) : Measured Test ℕ :=
  if k < i ∧ i+p+k < x.size then
    if x[i-1-k]? = x[i+p+k]? then
      let z := expand x p i (k+1)
      ⟨z.value,1+z.cost⟩
    else tick Test k
  else .pure k
termination_by i-k
decreasing_by omega

theorem expand_spec [DecidableEq α] {k : ℕ} (ok : Pal x p i k) :
    let z := expand x p i k
    Best x p i z.value ∧ k ≤ z.value ∧
      k+z.cost = z.value + if z.value < i ∧ i+p+z.value < x.size then 1 else 0 := by
  rw [expand]
  split
  next can =>
    split
    next same =>
      have next : Pal x p i (k+1) := by
        refine ⟨by omega,by omega,?_⟩
        intro j hj
        by_cases e : j=k
        · rwa [e]
        exact ok.2.2 j (by omega)
      obtain ⟨a,b,c⟩ := expand_spec next
      dsimp only
      exact ⟨a,by omega,by omega⟩
    next diff => exact ⟨⟨ok,fun _ _ => diff⟩,le_rfl,by simp [tick,can]⟩
  next stop =>
    exact ⟨⟨ok,fun a b => (stop ⟨a,b⟩).elim⟩,le_rfl,by simp [Measured.pure,stop]⟩
termination_by i-k
decreasing_by omega

structure State where
  radii : Array ℕ
  center : ℕ
  right : ℕ
  deriving Repr

def get (s : State) (i : ℕ) := s.radii[i]?.getD 0
def seed (s : State) (p i : ℕ) := min (get s (2*s.center-i)) (s.right-(i+p))

structure Valid (x : Array α) (p i : ℕ) (s : State) : Prop where
  size : s.radii.size = i
  entries : ∀ j < i, Best x p j (get s j)
  before : s.center ≤ i
  active : i+p < s.right → s.center < i
  limit : s.right ≤ x.size
  left : s.right ≤ 2*s.center+p
  mirror : ∀ u v, u < s.right → v < s.right →
    u+v+1=2*s.center+p → x[u]? = x[v]?

variable {s : State}

theorem Valid.pair (v : Valid x p i s) {j : ℕ} (h : i+p+j < s.right) :
    let m := 2*s.center-i
    x[i-1-j]? = x[m+p+j]? ∧ x[i+p+j]? = x[m-1-j]? := by
  have := v.active (by omega)
  have := v.left
  dsimp only
  constructor <;> apply v.mirror <;> omega

theorem Valid.seed_spec (v : Valid x p i s) (hi : i+p ≤ x.size) :
    Pal x p i (seed s p i) ∧ (i+p+seed s p i < s.right → Best x p i (seed s p i)) := by
  have left := v.left
  have lim := v.limit
  have before := v.before
  have b : seed s p i ≤ s.right-(i+p) := Nat.min_le_right _ _
  have small : seed s p i ≤ get s (2*s.center-i) := Nat.min_le_left _ _
  have start : Pal x p i (seed s p i) := by
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    have := v.active (by omega)
    have m := v.entries (2*s.center-i) (by omega)
    obtain ⟨a,c⟩ := v.pair (j:=j) (by omega)
    exact a.trans ((m.1.2.2 j (by omega)).symm.trans c.symm)
  refine ⟨start,fun short => ⟨start,?_⟩⟩
  have := v.active (by omega)
  have m := v.entries (2*s.center-i) (by omega)
  have e : get s (2*s.center-i) = seed s p i := by unfold seed at *; omega
  rw [e] at m
  obtain ⟨a,c⟩ := v.pair short
  exact fun _ _ hit => m.2 (by omega) (by omega) (c.symm.trans (hit.symm.trans a))

def save (p i k : ℕ) (s : State) : State :=
  if s.right < i+p+k then ⟨s.radii.push k,i,i+p+k⟩
  else ⟨s.radii.push k,s.center,s.right⟩

theorem right_eq (p i k : ℕ) (s : State) : (save p i k s).right = max s.right (i+p+k) := by
  unfold save
  split <;> dsimp only <;> omega

theorem Valid.save (v : Valid x p i s) (best : Best x p i k) (par : p ≤ 1) :
    Valid x p (i+1) (save p i k s) := by
  obtain ⟨a,b,c⟩ := best.1
  have := v.before
  have := v.limit
  have := v.left
  have arr : (Manacher.save p i k s).radii = s.radii.push k := by unfold Manacher.save; split <;> rfl
  constructor
  · rw [arr,Array.size_push,v.size]
  · intro j hj
    rw [get,arr,Array.getElem?_push,v.size]
    split
    next e => subst j; exact best
    next => exact v.entries _ (by omega)
  · unfold Manacher.save; split <;> dsimp only <;> omega
  · unfold Manacher.save; split <;> dsimp only <;> omega
  · rw [right_eq]; omega
  · unfold Manacher.save; split <;> dsimp only <;> omega
  · unfold Manacher.save
    split
    · dsimp only
      intro u w hu hw eq
      rcases lt_trichotomy u w with lt|e|gt
      · have h := c (i-1-u) (by omega)
        rwa [show i-1-(i-1-u)=u by omega,show i+p+(i-1-u)=w by omega] at h
      · rw [e]
      · have h := c (i-1-w) (by omega)
        rw [show i-1-(i-1-w)=w by omega,show i+p+(i-1-w)=u by omega] at h
        exact h.symm
    · exact v.mirror

section
variable [DecidableEq α]

def step (x : Array α) (p i : ℕ) (s : State) : Measured Test State :=
  let k := seed s p i
  if i+p+k < s.right then .pure (save p i k s)
  else (expand x p i k).map (fun r => save p i r s)

/-- At center 1 a successful comparison precludes a failure. Reaching the
right array boundary saves the final failed test. -/
def credit (n p right : ℕ) := min (n-1) (max (p+2) right)

theorem step_spec (v : Valid x p i s) (hi : i < x.size) (par : p ≤ 1) :
    let z := step x p i s
    Valid x p (i+1) z.value ∧
      z.cost + credit x.size p s.right ≤
        (if 0 < i ∧ i+p < x.size then 1 else 0) + credit x.size p z.value.right := by
  obtain ⟨ok,copy⟩ := v.seed_spec (by omega)
  simp only [step]
  split
  next h =>
    refine ⟨v.save (copy h) par,?_⟩
    simp only [Measured.pure,right_eq,credit]
    split <;> omega
  next h =>
    obtain ⟨best,le,e⟩ := expand_spec ok
    refine ⟨v.save best par,?_⟩
    have a := best.1.1
    have b := best.1.2.1
    simp only [Measured.map,right_eq,credit]
    split at e <;> split <;> omega

def scan (x : Array α) (p : ℕ) : ℕ → Measured Test State
  | 0 => .pure ⟨#[],0,0⟩
  | i+1 => (scan x p i).bind (step x p i)

theorem scan_spec (x : Array α) (p : ℕ) (par : p ≤ 1) (i : ℕ) (hi : i ≤ x.size) :
    let z := scan x p i
    Valid x p i z.value ∧
      z.cost + credit x.size p 0 ≤ (min i (x.size-p)-1) + credit x.size p z.value.right := by
  induction i with
  | zero =>
    simp only [scan,Measured.pure]
    constructor
    · constructor <;> simp
    · simp
  | succ i ih =>
    obtain ⟨v,b⟩ := ih (by omega)
    obtain ⟨a,c⟩ := step_spec v hi par
    simp only [scan,Measured.bind]
    exact ⟨a,by split at c <;> omega⟩

def budget (n p : ℕ) := (n-p-1)+(n-p-3)

def radii (x : Array α) (p : ℕ) := (scan x p x.size).map State.radii

theorem radii_spec (x : Array α) (p : ℕ) (par : p ≤ 1) :
    let z := radii x p
    z.value.size = x.size ∧ z.cost ≤ budget x.size p ∧
    ∀ i < x.size, ∀ r, Pal x p i r ↔ r ≤ z.value[i]?.getD 0 := by
  obtain ⟨v,b⟩ := scan_spec x p par x.size le_rfl
  refine ⟨v.size,?_,fun i hi => (v.entries i hi).iff⟩
  simp only [radii,Measured.map,budget]
  unfold credit at b
  omega

def both (x : Array α) :=
  (radii x 0).bind fun e => (radii x 1).map (e,·)

theorem both_spec (x : Array α) :
    let z := both x
    z.cost ≤ budget x.size 0 + budget x.size 1 ∧
      ∀ i < x.size, ∀ r, (Pal x 0 i r ↔ r ≤ z.value.1[i]?.getD 0) ∧
        (Pal x 1 i r ↔ r ≤ z.value.2[i]?.getD 0) := by
  obtain ⟨_,e,even⟩ := radii_spec x 0 (by decide)
  obtain ⟨_,o,odd⟩ := radii_spec x 1 (by decide)
  exact ⟨Nat.add_le_add e o,fun i hi r => ⟨even i hi r,odd i hi r⟩⟩

end

def IsPalindrome (x : Array α) (l u : ℕ) :=
  l ≤ u ∧ u ≤ x.size ∧ ∀ j < (u-l)/2, x[l+j]? = x[u-1-j]?

structure Hit where
  center : ℕ
  parity : ℕ
  radius : ℕ
  deriving Repr

def Hit.start (a : Hit) := a.center-a.radius
def Hit.length (a : Hit) := a.parity+2*a.radius
def Hit.Ok (a : Hit) (x : Array α) := a.parity ≤ 1 ∧ Pal x a.parity a.center a.radius

theorem Hit.Ok.pal {a : Hit} (h : a.Ok x) :
    IsPalindrome x a.start (a.start+a.length) := by
  obtain ⟨hp,hk,hn,e⟩ := h
  unfold Hit.start Hit.length
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have g := e (a.radius-1-j) (by omega)
  rwa [show a.center-1-(a.radius-1-j) = a.center-a.radius+j by omega,
    show a.center+a.parity+(a.radius-1-j) =
      a.center-a.radius+(a.parity+2*a.radius)-1-j by omega] at g

theorem IsPalindrome.center {l u : ℕ} (h : IsPalindrome x l u) :
    (Hit.mk (l+(u-l)/2) ((u-l)%2) ((u-l)/2)).Ok x := by
  obtain ⟨h,hn,e⟩ := h
  simp only [Hit.Ok,Pal]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j hj
  have g := e ((u-l)/2-1-j) (by omega)
  rwa [show l+((u-l)/2-1-j) = l+(u-l)/2-1-j by omega,
    show u-1-((u-l)/2-1-j) = l+(u-l)/2+(u-l)%2+j by omega] at g

/-- Keep the first maximum. For equal lengths the earlier center is leftmost. -/
def choose (a b : Hit) := if a.length < b.length then b else a

def pick (e o : Array ℕ) : ℕ → Hit
  | 0 => ⟨0,0,0⟩
  | i+1 => choose (pick e o i) (choose ⟨i,0,e[i]?.getD 0⟩ ⟨i,1,o[i]?.getD 0⟩)

def Hit.Beats (a b : Hit) := b.length < a.length ∨
  b.length = a.length ∧ a.center ≤ b.center

theorem Hit.Beats.trans {a b c : Hit} (f : a.Beats b) (g : b.Beats c) : a.Beats c := by
  unfold Beats at *
  omega

theorem Hit.Beats.start_le {a b : Hit} (f : a.Beats b) (ha : a.Ok x) (hb : b.Ok x)
    (e : b.length = a.length) : a.start ≤ b.start := by
  have := ha.1
  have := hb.1
  unfold Beats at f
  unfold Hit.start
  unfold Hit.length at *
  omega

theorem choose_spec {a b : Hit} (ha : a.Ok x) (hb : b.Ok x) (le : a.center ≤ b.center) :
    (choose a b).Ok x ∧ (choose a b).Beats a ∧ (choose a b).Beats b ∧
      (choose a b).center ≤ b.center := by
  unfold choose Hit.Beats
  split
  · exact ⟨hb,by omega,by omega,le_rfl⟩
  · exact ⟨ha,by omega,by omega,le⟩

variable [DecidableEq α]

theorem pick_spec (x : Array α) (n : ℕ) (hn : n ≤ x.size) :
    let a := pick (both x).value.1 (both x).value.2 n
    a.Ok x ∧ a.center ≤ n ∧ ∀ b : Hit, b.Ok x → b.center < n → a.Beats b := by
  induction n with
  | zero =>
    simp [pick,Hit.Ok,Pal]
  | succ n ih =>
    let t := (both x).value
    let e : Hit := ⟨n,0,t.1[n]?.getD 0⟩
    let o : Hit := ⟨n,1,t.2[n]?.getD 0⟩
    have r := (both_spec x).2 n hn
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨d,f,g,j⟩ := choose_spec (a:=e) (b:=o)
      (x:=x) ⟨Nat.zero_le 1,(r _).1.mpr le_rfl⟩ ⟨le_rfl,(r _).2.mpr le_rfl⟩ le_rfl
    have eq : (choose e o).center = n := by unfold choose; split <;> rfl
    obtain ⟨h,l,u,v⟩ := choose_spec a d (by rwa [eq])
    refine ⟨h,v.trans (eq.le.trans (Nat.le_succ n)),?_⟩
    intro y ok hy
    by_cases lt : y.center < n
    · exact l.trans (c _ ok lt)
    have yn : y.center = n := by omega
    obtain ⟨par,pal⟩ := ok
    rw [yn] at pal
    rcases Nat.eq_zero_or_pos y.parity with z|z
    · rw [z] at pal
      have le : y.radius ≤ e.radius := (r _).1.mp pal
      apply (u.trans f).trans
      simp only [Hit.Beats,Hit.length,yn,z,e]
      change y.radius ≤ t.1[n]?.getD 0 at le
      omega
    · have one : y.parity = 1 := by omega
      rw [one] at pal
      have le : y.radius ≤ o.radius := (r _).2.mp pal
      apply (u.trans g).trans
      simp only [Hit.Beats,Hit.length,yn,one,o]
      change y.radius ≤ t.2[n]?.getD 0 at le
      omega

def longest (x : Array α) := (both x).map fun t => pick t.1 t.2 x.size

theorem longest_spec (x : Array α) :
    let z := longest x
    let a := z.value
    z.cost ≤ budget x.size 0 + budget x.size 1 ∧
      IsPalindrome x a.start (a.start+a.length) ∧
      ∀ l u, IsPalindrome x l u → u-l ≤ a.length ∧ (u-l = a.length → a.start ≤ l) := by
  obtain ⟨h,b,c⟩ := pick_spec x x.size le_rfl
  let a := (longest x).value
  change a.Ok x at h
  change a.center ≤ x.size at b
  refine ⟨(both_spec x).1,h.pal,?_⟩
  intro l u ok
  let y : Hit := ⟨l+(u-l)/2,(u-l)%2,(u-l)/2⟩
  have hy : y.Ok x := ok.center
  have h₁ := ok.1
  have h₂ := ok.2.1
  have len : y.length = u-l := by simp only [Hit.length,y]; omega
  have st : y.start = l := by simp [Hit.start,y]
  have win : a.Beats y := by
    by_cases lt : y.center < x.size
    · exact c y hy lt
    unfold Hit.Beats
    have lim := hy.2.2.1
    unfold Hit.length
    omega
  change u-l ≤ a.length ∧ (u-l = a.length → a.start ≤ l)
  rw [← len,← st]
  exact ⟨by unfold Hit.Beats at win; omega,win.start_le h hy⟩

/-- A constant interior, with both end symbols distinct from every other symbol. -/
def Bookends (x : Array α) := ∀ l u, l < u → u < x.size →
  (x[l]? = x[u]? ↔ 0 < l ∧ u+1 < x.size)

def witness (n : ℕ) := Array.ofFn fun j : Fin n =>
    if j.val = 0 then 0 else if j.val+1 = n then 2 else 1

theorem witness_spec (n : ℕ) : (witness n).size = n ∧ Bookends (witness n) := by
  simp only [witness,Array.size_ofFn,Bookends,true_and]
  intro l u lt hu
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (by simp; omega)]
  simp only [Array.getElem_ofFn,Option.some.injEq]
  split_ifs <;> simp <;> omega

omit [DecidableEq α] in
theorem Bookends.pal (w : Bookends x) (hi : i+p ≤ x.size)
    (hl : k ≤ i-1) (hu : k ≤ x.size-(i+p)-1) : Pal x p i k := by
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  exact (w _ _ (by omega) (by omega)).mpr ⟨by omega,by omega⟩

omit [DecidableEq α] in
theorem Bookends.best (w : Bookends x) (b : Best x p i k) :
    k = min (i-1) (x.size-(i+p)-1) := by
  obtain ⟨l,u,e⟩ := b.1
  have ge := (b.iff _).mp (w.pal (by omega) (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  by_cases z : k = 0
  · omega
  have hit := (w (i-1-(k-1)) (i+p+(k-1)) (by omega) (by omega)).mp (e (k-1) (by omega))
  omega

omit [DecidableEq α] in
theorem Bookends.seed (w : Bookends x) (v : Valid x p i s) :
    Manacher.seed s p i = s.right-(i+p) := by
  unfold Manacher.seed
  by_cases inside : i+p < s.right
  · have a := v.active inside
    have l := v.left
    have r := v.limit
    have e := v.mirror (2*s.center+p-s.right) (s.right-1) (by omega) (by omega) (by omega)
    have h := (w _ _ (by omega) (by omega)).mp e
    have b := w.best (v.entries (2*s.center-i) (by omega))
    omega
  · omega

private theorem balance_arith (n p i r k t : ℕ) (hi : i < n) (hp : p ≤ 1)
    (enough : min (n-1) (i+p) ≤ credit n p r)
    (best : k = min (i-1) (n-(i+p)-1))
    (seed_le : r-(i+p) ≤ k) (count : r-(i+p)+t = k + if k < i ∧ i+p+k < n then 1 else 0) :
    min (n-1) (i+1+p) ≤ credit n p (max r (i+p+k)) ∧
    t + credit n p r =
      (if 0 < i ∧ i+p < n then 1 else 0) + credit n p (max r (i+p+k)) := by
  unfold credit at *
  by_cases h : 0 < i ∧ i+p < n
  · rw [ite_eq_left h]
    rw [ite_eq_left (show k < i ∧ i+p+k < n by omega)] at count
    by_cases low : i ≤ 1
    · omega
    have big : i+p ≤ r ∨ i = 2 := by omega
    have : i+p+k ≤ n-1 := by omega
    have : p+2 ≤ i+p+k := by omega
    have : r ≤ i+p+k := by omega
    omega
  · rw [ite_eq_right h]
    rw [ite_eq_right (show ¬ (k < i ∧ i+p+k < n) by omega)] at count
    omega

theorem Bookends.balance (w : Bookends x) (v : Valid x p i s) (hi : i < x.size) (par : p ≤ 1)
    (enough : min (x.size-1) (i+p) ≤ credit x.size p s.right) :
    let z := step x p i s
    min (x.size-1) (i+1+p) ≤ credit x.size p z.value.right ∧
    z.cost + credit x.size p s.right =
      (if 0 < i ∧ i+p < x.size then 1 else 0) + credit x.size p z.value.right := by
  obtain ⟨b,le,c⟩ := expand_spec (v.seed_spec (by omega)).1
  have e := w.best b
  have a := w.seed v
  simp only [step,ite_eq_right (show ¬ i+p+Manacher.seed s p i < s.right by omega),
    Measured.map,right_eq,credit]
  rw [a] at c le e ⊢
  exact balance_arith _ _ _ _ _ _ hi par enough e le c

theorem Bookends.total (w : Bookends x) (par : p ≤ 1) (i : ℕ) (hi : i ≤ x.size) :
    let z := scan x p i
    min (x.size-1) (i+p) ≤ credit x.size p z.value.right ∧
    z.cost + credit x.size p 0 = (min i (x.size-p)-1) + credit x.size p z.value.right := by
  induction i with
  | zero => simp only [scan,Measured.pure,credit]; omega
  | succ i ih =>
    obtain ⟨l,h⟩ := ih (by omega)
    obtain ⟨a,c⟩ := w.balance (scan_spec x p par i (by omega)).1 hi par l
    simp only [scan,Measured.bind]
    exact ⟨a,by split at c <;> omega⟩

theorem Bookends.exact (w : Bookends x) (par : p ≤ 1) :
    (radii x p).cost = budget x.size p := by
  obtain ⟨l,e⟩ := w.total par x.size le_rfl
  simp only [radii,Measured.map,budget]
  unfold credit at l e
  omega

def worst (n : ℕ) := budget n 0 + budget n 1

theorem worst_eq (n : ℕ) : worst n = if n < 4 then n*(n-1)/2 else 4*n-10 := by
  unfold worst budget
  split
  · have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases cases with h|h|h|h <;> subst n <;> decide
  · omega

theorem sharp (n : ℕ) :
    (∀ x : Array α, x.size = n → (longest x).cost ≤ worst n) ∧
    (witness n).size = n ∧ (longest (witness n)).cost = worst n := by
  obtain ⟨len,b⟩ := witness_spec n
  refine ⟨fun x h => h ▸ (show (longest x).cost ≤ worst x.size from (longest_spec x).1),len,?_⟩
  simp only [longest,Measured.map,both,Measured.bind,worst,b.exact (show 0 ≤ 1 by decide),
    b.exact (show 1 ≤ 1 by decide),len]

end AlgorithmAnalysis.Manacher
