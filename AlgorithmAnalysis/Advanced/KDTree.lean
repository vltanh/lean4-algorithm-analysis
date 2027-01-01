module
public import AlgorithmAnalysis.Advanced.QuickMean

/-! A planar worst case for exact nearest-neighbor search. All points
are distinct rational points on an open quadrant of the unit circle.
A split-plane pruning rule visits every node even with a strict test
for improvement, in a perfect tree with alternating coordinate axes. -/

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

def build (b : Bool) (lo : ℕ) : ℕ → Tree
  | 0 => .leaf
  | h+1 =>
    let mid := lo + 2^h - 1
    let a := build (!b) lo h
    let c := build (!b) (mid+1) h
    if b then .node b (point mid) a c else .node b (point mid) c a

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

theorem interval (b : Bool) (lo h : ℕ) (P : Point → Prop)
    (ok : ∀ j, lo ≤ j → j+1 < lo+2^h → P (point j)) : All P (build b lo h) := by
  induction h generalizing b lo with
  | zero => trivial
  | succ h ih =>
    rw [pow_succ] at ok
    have pos : 0 < 2^h := by positivity
    cases b <;> simp only [build,Bool.false_eq_true,ite_false,ite_true,All] <;>
      refine ⟨ok _ (by omega) (by omega),ih _ _ (fun j a e => ok j (by omega) (by omega)),
        ih _ _ (fun j a e => ok j (by omega) (by omega))⟩

theorem balanced (b : Bool) (lo h : ℕ) :
    Valid (build b lo h) ∧ height (build b lo h) = h ∧ size (build b lo h) + 1 = 2^h := by
  induction h generalizing b lo with
  | zero => simp [build,Valid,height,size]
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    obtain ⟨al,bl,cl⟩ := ih (!b) lo
    obtain ⟨ar,br,cr⟩ := ih (!b) (lo+2^h-1+1)
    cases b <;> simp only [build,Bool.false_eq_true,ite_false,ite_true,Valid,height,
      size,al,ar,bl,br,max_self,coord,and_true,true_and,pow_succ] <;> refine ⟨⟨?_,?_⟩,by omega⟩
    · apply interval; intro j a e; exact (order (by omega)).2
    · apply interval; intro j a e; exact (order (by omega)).2
    · apply interval; intro j a e; exact (order (by omega)).1
    · apply interval; intro j a e; exact (order (by omega)).1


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
  induction h generalizing b lo d with
  | zero => simp [build,query,size]
  | succ h ih =>
    have sub (b : Bool) (i : ℕ) :
        query (build b i h) 1 = (1,size (build b i h)) := by
      simpa using ih b i 1 le_rfl
    have p := inside (lo+2^h-1) b
    cases b <;> simp only [build,Bool.false_eq_true,ite_false,ite_true,query,
      p.1,p.2,unit,min_eq_right hd,sub,size,Nat.succ_ne_zero] <;>
      congr 1 <;> omega

theorem worst (h : ℕ) :
    Valid (build true 0 (h+1)) ∧ height (build true 0 (h+1)) = h+1 ∧
    query (build true 0 (h+1)) 2 = (1,2^(h+1)-1) := by
  obtain ⟨v,ht,s⟩ := balanced true 0 (h+1)
  rw [visit _ _ _ _ (by decide)]
  exact ⟨v,ht,by simp [← s]⟩

end AlgorithmAnalysis.KDTree
