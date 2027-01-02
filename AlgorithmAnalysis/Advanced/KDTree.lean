module
public import AlgorithmAnalysis.Advanced.QuickMean

/-! A planar worst case for exact nearest-neighbor search. Rational
points on an arc of the unit circle or its affine image force a
split-plane query to visit every node of a perfect tree. In the affine
image, query distances are distinct and even a tight axis-aligned box
on any two or more points reaches closer than the nearest site. -/

@[expose] public section
namespace AlgorithmAnalysis.KDTree

abbrev Point := ℚ × ℚ
def coord (b : Bool) (p : Point) : ℚ := if b then p.1 else p.2
def norm (p : Point) := p.1^2 + p.2^2
def circle (t : ℚ) : Point := ((t^2-1)/(t^2+1), 2*t/(t^2+1))
def point (i : ℕ) := circle (i+2)

theorem unit (i : ℕ) : norm (point i) = 1 := by
  unfold point norm circle
  dsimp
  field_simp
  ring

theorem inside (i : ℕ) (b : Bool) :
    0 < coord b (point i) ∧ coord b (point i) ^ 2 < 1 := by
  have e := unit i
  have x : 0 < (point i).1 := by
    simp only [point,circle]
    apply div_pos _ (by positivity)
    nlinarith [(show (0:ℚ) ≤ i by positivity)]
  have y : 0 < (point i).2 := by
    simp only [point,circle]
    positivity
  unfold norm at e
  cases b <;> simp only [coord, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> nlinarith

theorem order {i j : ℕ} (h : i < j) :
    (point i).1 < (point j).1 ∧ (point j).2 < (point i).2 := by
  have mono (s t : ℚ) (a : 1 < s) (b : s < t) :
      (circle s).1 < (circle t).1 ∧ (circle t).2 < (circle s).2 := by
    have st : 1 < s*t := by nlinarith
    simp only [circle]
    constructor
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr st)]
  exact mono _ _ (by linarith [(show (0:ℚ) ≤ i by positivity)]) (by exact_mod_cast Nat.add_lt_add_right h 2)

theorem distinct : Function.Injective point := by
  intro i j eq
  rcases lt_trichotomy i j with e|e|e
  · exact ((order e).1.ne (congrArg Prod.fst eq)).elim
  · exact e
  · exact ((order e).1.ne (congrArg Prod.fst eq.symm)).elim

inductive Tree where
  | leaf
  | node (b : Bool) (p : Point) (left right : Tree)

def median (sites : ℕ → Point) (b : Bool) (lo : ℕ) : ℕ → Tree
  | 0 => .leaf
  | h+1 =>
    let mid := lo + 2^h - 1
    let a := median sites (!b) lo h
    let c := median sites (!b) (mid+1) h
    if b then .node b (sites mid) a c else .node b (sites mid) c a

/-- Perfect median tree on the rational circular arc. -/
def build := median point

def All (P : Point → Prop) : Tree → Prop
  | .leaf => True
  | .node _ p l r => P p ∧ All P l ∧ All P r

def Valid : Tree → Prop
  | .leaf => True
  | .node b p l r => All (fun q => coord b q < coord b p) l ∧
      All (fun q => coord b p < coord b q) r ∧ Valid l ∧ Valid r

def height : Tree → ℕ
  | .leaf => 0
  | .node _ _ l r => max (height l) (height r) + 1

def size : Tree → ℕ
  | .leaf => 0
  | .node _ _ l r => size l + size r + 1

theorem intervalFor (p : ℕ → Point) (b : Bool) (lo h : ℕ) (P : Point → Prop)
    (ok : ∀ j, lo ≤ j → j+1 < lo+2^h → P (p j)) : All P (median p b lo h) := by
  induction h generalizing b lo with
  | zero => trivial
  | succ h ih =>
    rw [pow_succ] at ok
    have pos : 0 < 2^h := by positivity
    cases b <;> simp only [median,Bool.false_eq_true,ite_false,ite_true,All] <;>
      refine ⟨ok _ (by omega) (by omega),ih _ _ (fun j a e => ok j (by omega) (by omega)),
        ih _ _ (fun j a e => ok j (by omega) (by omega))⟩

theorem median_spec (p : ℕ → Point)
    (ord : ∀ {i j}, i < j → (p i).1 < (p j).1 ∧ (p j).2 < (p i).2) (b : Bool) (lo h : ℕ) :
    Valid (median p b lo h) ∧ height (median p b lo h) = h ∧ size (median p b lo h) + 1 = 2^h := by
  induction h generalizing b lo with
  | zero => simp [median,Valid,height,size]
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    obtain ⟨al,bl,cl⟩ := ih (!b) lo
    obtain ⟨ar,br,cr⟩ := ih (!b) (lo+2^h-1+1)
    cases b <;> simp only [median,Bool.false_eq_true,ite_false,ite_true,Valid,height,
      size,al,ar,bl,br,max_self,coord,and_true,true_and,pow_succ] <;> refine ⟨⟨?_,?_⟩,by omega⟩
    · apply intervalFor; intro j a e; exact (ord (by omega)).2
    · apply intervalFor; intro j a e; exact (ord (by omega)).2
    · apply intervalFor; intro j a e; exact (ord (by omega)).1
    · apply intervalFor; intro j a e; exact (ord (by omega)).1

theorem interval (b : Bool) (lo h : ℕ) (P : Point → Prop)
    (ok : ∀ j, lo ≤ j → j+1 < lo+2^h → P (point j)) : All P (build b lo h) :=
  intervalFor point b lo h P ok

theorem balanced (b : Bool) (lo h : ℕ) :
    Valid (build b lo h) ∧ height (build b lo h) = h ∧ size (build b lo h) + 1 = 2^h :=
  median_spec point order b lo h

/-- Query at the origin. Search the near child first, then the other
child exactly when its splitting plane is closer than the incumbent.
The counter measures point-distance evaluations. -/
def query : Tree → ℚ → ℚ × ℕ
  | .leaf, d => (d,0)
  | .node b p l r, d =>
    let near := if 0 < coord b p then l else r
    let far := if 0 < coord b p then r else l
    let a := query near (min d (norm p))
    if (coord b p)^2 < a.1 then
      let c := query far a.1
      (c.1,1+a.2+c.2)
    else (a.1,1+a.2)
termination_by t _ => sizeOf t
decreasing_by all_goals simp_wf; split <;> omega

theorem visit (b : Bool) (lo h : ℕ) (d : ℚ) (hd : 1 ≤ d) :
    query (build b lo h) d =
      (if h = 0 then d else 1, size (build b lo h)) := by
  unfold build
  induction h generalizing b lo d with
  | zero => simp [median,query,size]
  | succ h ih =>
    have sub (b : Bool) (i : ℕ) :
        query (median point b i h) 1 = (1,size (median point b i h)) := by
      simpa using ih b i 1 le_rfl
    have p := inside (lo+2^h-1) b
    cases b <;> simp only [median,Bool.false_eq_true,ite_false,ite_true,query,
      p.1,p.2,unit,min_eq_right hd,sub,size,Nat.succ_ne_zero] <;>
      congr 1 <;> omega

theorem worst (h : ℕ) :
    Valid (build true 0 (h+1)) ∧ height (build true 0 (h+1)) = h+1 ∧
    query (build true 0 (h+1)) 2 = (1,2^(h+1)-1) := by
  obtain ⟨v,ht,s⟩ := balanced true 0 (h+1)
  rw [visit _ _ _ _ (by decide)]
  exact ⟨v,ht,by simp [← s]⟩

/-- Raise each site by a quarter of its gap from the line x = 1. -/
def rise (i : ℕ) := (1 - (point i).1)/4
def tilted (i : ℕ) : Point := ((point i).1,(point i).2 + rise i)

theorem rise_pos (i : ℕ) : 0 < rise i := by
  have h : (point i).1 ^ 2 < 1 := (inside i true).2
  unfold rise
  nlinarith

theorem tilt_order {i j : ℕ} (h : i < j) :
    (tilted i).1 < (tilted j).1 ∧ (tilted j).2 < (tilted i).2 := by
  obtain ⟨x,y⟩ := order h
  exact ⟨x,by simp only [tilted,rise]; linarith⟩

theorem norm_tilt (i : ℕ) :
    norm (tilted i) = 1 + rise i * (2 * (point i).2 + rise i) := by
  have e := unit i
  unfold norm at e
  simp only [norm,tilted]
  linarith

theorem outside (i : ℕ) : 1 < norm (tilted i) := by
  have y : 0 < (point i).2 := (inside i false).1
  have := rise_pos i
  rw [norm_tilt]
  exact lt_add_of_pos_right _ (by positivity)

theorem strict_distance : StrictAnti (fun i => norm (tilted i)) := by
  intro i j h
  obtain ⟨x,y⟩ := order h
  have yj : 0 < (point j).2 := (inside j false).1
  have r : rise j < rise i := by unfold rise; linarith
  simp only [norm_tilt]
  exact add_lt_add_right (mul_lt_mul_of_pos r (by linarith) (rise_pos j)
    (by linarith [rise_pos j])) _

theorem small_coord (i : ℕ) (b : Bool) :
    0 < coord b (tilted i) ∧ coord b (tilted i) ^ 2 < 1 := by
  cases b
  · have y : 0 < (point i).2 := (inside i false).1
    have pos : 0 < (tilted i).2 := add_pos y (rise_pos i)
    have upper : (tilted i).2 ≤ (tilted 0).2 := by
      rcases Nat.eq_zero_or_pos i with rfl | p
      · exact le_rfl
      · exact (tilt_order p).2.le
    have start : (tilted 0).2 < 1 := by norm_num [tilted,point,rise,circle]
    exact ⟨pos, show (tilted i).2 ^ 2 < 1 by nlinarith⟩
  · exact inside i true

private theorem interlace (i : ℕ) : (tilted (i+1)).2 < (point i).2 := by
  simp only [tilted,rise,point,circle,Nat.cast_add,Nat.cast_one]
  field_simp
  ring_nf
  linarith [show 0 ≤ (i : ℚ) by positivity, sq_nonneg (i : ℚ)]

/-- The box on two distinct sites contains a corner inside the unit circle. -/
theorem box_corner {i j : ℕ} (h : i < j) :
    norm ((tilted i).1,(tilted j).2) < 1 := by
  have y : (tilted j).2 < (point i).2 := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ j from h) with rfl | lt
    · exact interlace i
    · exact (tilt_order lt).2.trans (interlace i)
  have pos : 0 < (tilted j).2 := (small_coord j false).1
  have x : (tilted i).1 = (point i).1 := rfl
  have u := unit i
  simp only [norm,x] at u ⊢
  nlinarith

theorem visit_all {t : Tree}
    (h : All (fun p => 1 < norm p ∧ ∀ b, 0 < coord b p ∧ coord b p ^ 2 < 1) t)
    {d : ℚ} (hd : 1 ≤ d) : 1 ≤ (query t d).1 ∧ (query t d).2 = size t := by
  induction t generalizing d with
  | leaf => simp [query,size,hd]
  | node b p l r left right =>
    obtain ⟨⟨radius,plane⟩,hl,hr⟩ := h
    obtain ⟨pos,low⟩ := plane b
    obtain ⟨h₁,c₁⟩ := left hl (le_min hd radius.le)
    obtain ⟨h₂,c₂⟩ := right hr h₁
    simp only [query,pos,ite_true,lt_of_lt_of_le low h₁,h₂,c₁,c₂,size,true_and]
    omega

theorem unique_worst (b : Bool) (lo h : ℕ) :
    let t := median tilted b lo h
    Valid t ∧ height t = h ∧ (query t 2).2 = 2^h-1 := by
  obtain ⟨v,ht,count⟩ := median_spec tilted tilt_order b lo h
  have all := intervalFor tilted b lo h
    (fun p => 1 < norm p ∧ ∀ b, 0 < coord b p ∧ coord b p ^ 2 < 1)
    (fun j _ _ => ⟨outside j,small_coord j⟩)
  refine ⟨v, ht, ?_⟩
  rw [(visit_all all (by decide : (1 : ℚ) ≤ 2)).2]
  omega

/-- Count sites tested under tight box pruning. The threshold at a
subtree is the squared incumbent distance on arrival, indexed by the
subtree's median. Child order only affects these thresholds. -/
def boxVisits (incumbent : ℕ → ℚ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 =>
    let mid := lo + 2^h - 1
    let hi := lo + 2^(h+1) - 2
    let corner := ((tilted lo).1,(tilted hi).2)
    if norm corner < incumbent mid then
      1 + boxVisits incumbent lo h + boxVisits incumbent (mid+1) h
    else 0

/-- Every internal node survives even if the nearest distance is already known. -/
theorem box_lower (incumbent : ℕ → ℚ) (hd : ∀ i, 1 ≤ incumbent i) (lo h : ℕ) :
    2^h - 1 ≤ boxVisits incumbent lo (h+1) := by
  induction h generalizing lo with
  | zero => simp
  | succ h ih =>
    let mid := lo + 2^(h+1) - 1
    have lt : lo < lo + 2^(h+1+1) - 2 := by
      have : 0 < 2^h := by positivity
      rw [pow_succ,pow_succ]
      omega
    have test := (box_corner lt).trans_le (hd mid)
    rw [boxVisits,ite_eq_left test]
    have p := ih lo
    have q := ih (lo + 2^(h+1) - 1 + 1)
    have dbl : 2^(h+1) = 2^h * 2 := pow_succ 2 h
    omega

end AlgorithmAnalysis.KDTree
