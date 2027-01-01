module
public import AlgorithmAnalysis.Advanced.Karatsuba

/-! A bit-cell implementation of difference-form Karatsuba.
Wires, shifts by a known amount and slicing cost no gates. One cell
is a fixed finite truth table, independent of the operand width.
The signed carry of the five-input ripple takes only six values. -/
@[expose] public section
namespace AlgorithmAnalysis.BinaryProduct

def digit (a b c d e s r : ℤ) :=
  a%2 + b%2 + c%2 + d%2 + s*(e%2) + r

theorem carry (a b c d e s r : ℤ) (sign : s = 1 ∨ s = -1) (lo : -1 ≤ r) (hi : r ≤ 4) :
    -1 ≤ digit a b c d e s r / 2 ∧ digit a b c d e s r / 2 ≤ 4 := by
  unfold digit
  rcases sign with rfl|rfl <;> omega

structure Word where
  low : ℕ
  high : ℤ
  cells : ℕ

def ripple : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Word
  | 0,_,_,_,_,_,_,r => ⟨0,r,0⟩
  | w+1,a,b,c,d,e,s,r =>
    let z := digit a b c d e s r
    let t := ripple w (a/2) (b/2) (c/2) (d/2) (e/2) s (z/2)
    ⟨(z%2).toNat + 2*t.low, t.high, t.cells+1⟩

def Fit (w : ℕ) (x : ℤ) := 0 ≤ x ∧ x < 2^w

theorem scan (w : ℕ) (a b c d e s r : ℤ) (ha : Fit w a) (hb : Fit w b)
    (hc : Fit w c) (hd : Fit w d) (he : Fit w e) (hs : s = 1 ∨ s = -1)
    (hr : -1 ≤ r ∧ r ≤ 4) :
    let t := ripple w a b c d e s r
    t.cells = w ∧ -1 ≤ t.high ∧ t.high ≤ 4 ∧ (t.low : ℤ) < 2^w ∧
      (t.low : ℤ) + 2^w*t.high = a+b+c+d+s*e+r := by
  induction w generalizing a b c d e r with
  | zero =>
    simp only [Fit,pow_zero] at *
    simp [ripple]
    rcases hs with rfl|rfl <;> omega
  | succ w ih =>
    have half (x : ℤ) (h : Fit (w+1) x) : Fit w (x/2) := by
      unfold Fit at *
      rw [pow_succ] at h
      omega
    have z := ih _ _ _ _ _ _ (half _ ha) (half _ hb) (half _ hc) (half _ hd)
      (half _ he) (carry a b c d e s r hs hr.1 hr.2)
    dsimp only [ripple] at *
    obtain ⟨u,p,q,f,g⟩ := z
    rw [pow_succ]
    refine ⟨by omega,p,q,by omega,?_⟩
    rw [mul_comm ((2:ℤ)^w) 2, mul_assoc]
    unfold digit at *
    rcases hs with rfl|rfl <;> omega

theorem decode {w l : ℕ} {h x : ℤ} (p : (l : ℤ) < 2^w)
    (q : (l : ℤ) + 2^w*h = x) (b : Fit w x) : h = 0 ∧ (l : ℤ) = x := by
  have k : h = 0 := by
    have t := b.1
    have u := b.2
    by_contra nz
    rcases lt_or_gt_of_ne nz with m|m
    · have := Int.mul_le_mul_of_nonneg_left (show h ≤ -1 by omega) (show (0:ℤ) ≤ 2^w by omega)
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (show (0:ℤ) ≤ 2^w by omega)
      omega
  exact ⟨k,by simpa [k] using q⟩


structure Diff where
  mag : ℕ
  sign : ℤ
  cells : ℕ

def gap (w a b : ℕ) : Diff :=
  let x := ripple w a 0 0 0 b (-1) 0
  let y := ripple w b 0 0 0 a (-1) 0
  let neg := x.high < 0
  ⟨if neg then y.low else x.low, if neg then -1 else 1, x.cells+y.cells+w⟩

theorem difference (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    let z := gap w a b
    z.mag < 2^w ∧ (z.sign = 1 ∨ z.sign = -1) ∧
    z.sign * z.mag = (a : ℤ)-b ∧ z.cells = 3*w := by
  have u : Fit w a := ⟨by omega,by exact_mod_cast ha⟩
  have v : Fit w b := ⟨by omega,by exact_mod_cast hb⟩
  have o : Fit w 0 := ⟨le_rfl,by have := u.2; omega⟩
  obtain ⟨cx,_,_,lx,ex⟩ := scan w a 0 0 0 b (-1) 0 u o o o v (by simp) (by decide)
  obtain ⟨cy,_,_,ly,ey⟩ := scan w b 0 0 0 a (-1) 0 v o o o u (by simp) (by decide)
  dsimp only [gap]
  by_cases h : a < b
  · have lt : (ripple w a 0 0 0 b (-1) 0).high < 0 := by
      by_contra! bad
      have := Int.mul_nonneg o.2.le bad
      omega
    have d := (decode ly ey ⟨by omega,by have := v.2; omega⟩).2
    rw [ite_eq_left lt, ite_eq_left lt]
    exact ⟨by exact_mod_cast ly,Or.inr rfl,by omega,by omega⟩
  · obtain ⟨e,d⟩ := decode lx ex ⟨by omega,by have := u.2; omega⟩
    rw [e,ite_eq_right (by decide : ¬(0:ℤ)<0),ite_eq_right (by decide : ¬(0:ℤ)<0)]
    exact ⟨by exact_mod_cast lx,Or.inl rfl,by omega,by omega⟩

structure Product where
  value : ℕ
  cells : ℕ

/-- The fifth input is added or subtracted according to the sign bit.
The four shifts of length w or 2w are wiring. -/
def join (w hi lo dif : ℕ) (s : ℤ) : Word :=
  let B : ℤ := 2^w
  ripple (4*w) lo (lo*B) (hi*B) (hi*B*B) (dif*B) s 0

def product : ℕ → ℕ → ℕ → Product
  | 0,x,y => ⟨x*y,1⟩
  | k+1,x,y =>
    let w := 2^k
    let B := 2^w
    let u := gap w (x/B) (x%B)
    let v := gap w (y/B) (y%B)
    let h := product k (x/B) (y/B)
    let l := product k (x%B) (y%B)
    let d := product k u.mag v.mag
    let t := join w h.value l.value d.value (-(u.sign*v.sign))
    ⟨t.low,h.cells+l.cells+d.cells+u.cells+v.cells+t.cells+1⟩

theorem fit_products {a b : ℕ} (w : ℕ) (x : a < 2^w) (y : b < 2^w) :
    let B : ℤ := 2^w
    let m : ℤ := ↑(a*b)
    Fit (4*w) m ∧ Fit (4*w) (m*B) ∧ Fit (4*w) (m*B*B) := by
  let B : ℤ := 2^w
  have p : 1 ≤ B := by have : 0 < B := Int.pow_pos (by decide); omega
  have q : (↑(a*b) : ℤ) < B*B := by
    unfold B
    exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt x y
  have z : (0:ℤ) ≤ ↑(a*b) := by omega
  have r := Int.mul_lt_mul_of_pos_right q (show 0 < B by omega)
  have t := Int.mul_lt_mul_of_pos_right r (show 0 < B by omega)
  have j := Int.mul_nonneg z (show 0 ≤ B by omega)
  have k := Int.mul_nonneg j (show 0 ≤ B by omega)
  have f := Int.mul_le_mul_of_nonneg_left p z
  have g := Int.mul_le_mul_of_nonneg_left p j
  have id : (2:ℤ)^(4*w) = B*B*B*B := by
    rw [mul_comm 4 w,pow_mul]; unfold B; ring
  dsimp only [Fit]
  rw [id]
  unfold B at *
  omega

theorem combine {w x y a b i j u v : ℕ} {s t : ℤ}
    (hx : x = a * 2^w + b) (hy : y = i * 2^w + j)
    (fa : a < 2^w) (fb : b < 2^w) (fi : i < 2^w) (fj : j < 2^w)
    (fu : u < 2^w) (fv : v < 2^w)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (eu : s*u = (a:ℤ)-b) (ev : t*v = (i:ℤ)-j) :
    let z := join w (a*i) (b*j) (u*v) (-(s*t))
    z.cells = 4*w ∧ z.low = x*y := by
  have c := fit_products w fa fi
  have d := fit_products w fb fj
  have f := fit_products w fu fv
  have sign : -(s*t) = 1 ∨ -(s*t) = -1 := by
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
  have g := scan (4*w) _ _ _ _ _ _ 0 d.1 d.2.1 c.2.1 c.2.2 f.2.1 sign (by decide)
  obtain ⟨cost,_,_,lo,e⟩ := g
  have ex : (x:ℤ) = a * 2^w + b := by exact_mod_cast hx
  have ey : (y:ℤ) = i * 2^w + j := by exact_mod_cast hy
  have id : (↑(b*j) : ℤ) + ↑(b*j)*2^w + ↑(a*i)*2^w + ↑(a*i)*2^w*2^w +
      -(s*t)*(↑(u*v)*2^w) + 0 = ↑(x*y) := by
    push_cast
    rw [ex,ey]
    rw [show -(s*t)*(↑u*↑v*2^w) = -((s*↑u)*(t*↑v)*2^w) by ring,eu,ev]
    ring
  have fit (a b x : ℕ) (p : a < 2^w) (q : b < 2^w) (r : x = a*2^w + b) :
      x < 2^(2*w) := by
    rw [two_mul,pow_add,r]
    have z := Nat.mul_le_mul_right (2^w) p
    rw [Nat.succ_mul] at z
    omega
  have cap : Fit (4*w) ↑(x*y) := by
    refine ⟨by omega,?_⟩
    rw [show 4*w=2*w+2*w by omega,pow_add]
    exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt (fit _ _ _ fa fb hx) (fit _ _ _ fi fj hy)
  have val := (decode lo (e.trans id) cap).2
  exact ⟨cost,Int.ofNat_inj.mp val⟩

theorem verified (k x y : ℕ) (hx : x < 2^(2^k)) (hy : y < 2^(2^k)) :
    (product k x y).value = x*y ∧
      2*(product k x y).cells + 20*2^k + 1 = 23*3^k := by
  induction k generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let w := 2^k
    let B := 2^w
    obtain ⟨a,b,_⟩ := Karatsuba.halves k x hx
    obtain ⟨i,j,_⟩ := Karatsuba.halves k y hy
    obtain ⟨u,s,p,g⟩ := difference w (x/B) (x%B) a b
    obtain ⟨v,t,q,h⟩ := difference w (y/B) (y%B) i j
    obtain ⟨A,C⟩ := ih (x/B) (y/B) a i
    obtain ⟨D,E⟩ := ih (x%B) (y%B) b j
    obtain ⟨F,G⟩ := ih _ _ u v
    have eq (z : ℕ) : z = z/B * B + z%B := by
      rw [mul_comm,add_comm,Nat.mod_add_div]
    obtain ⟨m,n⟩ := combine (eq x) (eq y) a b i j u v s t p q
    rw [product]
    dsimp only
    change (product k (x/B) (y/B)).value = _ at A
    unfold B w at *
    rw [A,D,F,n,m,g,h,pow_succ 2 k,pow_succ 3 k]
    exact ⟨rfl,by omega⟩

end AlgorithmAnalysis.BinaryProduct
