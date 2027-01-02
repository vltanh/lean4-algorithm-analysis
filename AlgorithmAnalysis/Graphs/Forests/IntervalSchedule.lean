module
public import AlgorithmAnalysis.Graphs.Forests.Reconstruction

/-!
# Edge lifetimes on a binary time axis

At each visited interval, install the edges covering that interval and
pass only the remaining intersecting lifetimes to its children. A
partially covered interval can meet both endpoints or just one.
-/
@[expose] public section
namespace AlgorithmAnalysis.Disjoint.Rollback
variable {V : Type}

structure Lifetime (V : Type) where
  start : ℕ
  stop : ℕ
  edge : V × V
  deriving Repr

def full (h l : ℕ) (e : Lifetime V) : Bool := e.start ≤ l && l+2^h ≤ e.stop

def partialHit (h l : ℕ) (e : Lifetime V) : Bool :=
  l < e.stop && e.start < l+2^h && !full h l e

def here (h l : ℕ) (es : List (Lifetime V)) := (es.filter (full h l)).map Lifetime.edge
def pending (h l : ℕ) (es : List (Lifetime V)) := es.filter (partialHit h l)

def active (t : ℕ) (es : List (Lifetime V)) :=
  (es.filter fun e => e.start ≤ t && t < e.stop).map Lifetime.edge

theorem leaf (l : ℕ) (es : List (Lifetime V)) : here 0 l es = active l es := by
  have e : full 0 l = fun e : Lifetime V => decide (e.start ≤ l) && decide (l < e.stop) := by
    funext x
    rfl
  rw [here,active,e]

theorem edges {h l t : ℕ} (a : l ≤ t) (b : t < l + 2^h)
    (es : List (Lifetime V)) (p : V × V) :
    p ∈ here h l es ++ active t (pending h l es) ↔ p ∈ active t es := by
  simp only [here,pending,active,List.mem_append,List.mem_map,List.mem_filter,full,
    partialHit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_false_iff_not]
  constructor
  · rintro (⟨x,⟨m,hx⟩,e⟩ | ⟨x,⟨⟨m,_⟩,hx⟩,e⟩)
    · exact ⟨x,⟨m,by omega⟩,e⟩
    · exact ⟨x,⟨m,hx⟩,e⟩
  · rintro ⟨x,⟨m,hx⟩,e⟩
    by_cases u : x.start ≤ l ∧ l+2^h ≤ x.stop
    · exact .inl ⟨x,⟨m,u⟩,e⟩
    · exact .inr ⟨x,⟨⟨m,by omega⟩,hx⟩,e⟩

/-- Number of nodes at which an edge is installed. -/
def copies (e : Lifetime V) : ℕ → ℕ → ℕ
  | 0,l => if full 0 l e then 1 else 0
  | h+1,l => if full (h+1) l e then 1 else if partialHit (h+1) l e
    then copies e h l + copies e h (l + 2^h) else 0

theorem disjoint (e : Lifetime V) (h l : ℕ) (out : e.stop ≤ l ∨ l+2^h ≤ e.start) :
    copies e h l = 0 := by
  have pos := Nat.two_pow_pos h
  have x : full h l e = false := by simp [full]; omega
  have y : partialHit h l e = false := by simp [partialHit]; omega
  cases h <;> simp [copies,x,y]

theorem inside (e : Lifetime V) (h l : ℕ) (t : full h l e = true) : copies e h l = 1 := by
  cases h <;> simp [copies,t]

theorem aligned (e : Lifetime V) (h l : ℕ) (side : e.start ≤ l ∨ l+2^h ≤ e.stop) :
    copies e h l ≤ h+1 := by
  induction h generalizing l with
  | zero => rw [copies]; split <;> omega
  | succ h ih =>
    rw [copies]
    split
    · omega
    split
    · rw [Nat.pow_succ] at side
      rcases side with a|b
      · have left := ih l (.inl a)
        by_cases f : l+2^h ≤ e.stop
        · have t : full h l e = true := by simp [full,a,f]
          have r := ih (l+2^h) (.inl (a.trans (Nat.le_add_right _ _)))
          rw [inside e _ _ t]
          omega
        · rw [disjoint e h (l+2^h) (.inl (by omega))]; omega
      · have right := ih (l+2^h) (.inr (by omega))
        by_cases f : e.start ≤ l+2^h
        · have t : full h (l+2^h) e = true := by simp [full,f]; omega
          have r := ih l (.inr (by omega))
          rw [inside e _ _ t]
          omega
        · rw [disjoint _ _ _ (.inr (by omega))]; omega
    · omega

theorem copies_bound (e : Lifetime V) (h l : ℕ) : copies e h l ≤ 2*h+1 := by
  induction h generalizing l with
  | zero => rw [copies]; split <;> omega
  | succ h ih =>
    rw [copies]
    split
    · omega
    split
    · by_cases a : e.stop ≤ l+2^h
      · rw [disjoint e h (l+2^h) (.inl a)]
        have := ih l
        omega
      by_cases b : l+2^h ≤ e.start
      · rw [disjoint e h l (.inr b)]
        have := ih (l+2^h)
        omega
      have := aligned e h l (.inr (by omega))
      have := aligned e h (l+2^h) (.inl (by omega))
      omega
    · omega

def load (h l : ℕ) (es : List (Lifetime V)) := (es.map fun e => copies e h l).sum

theorem load_zero (l : ℕ) (es : List (Lifetime V)) : load 0 l es = (here 0 l es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold load here at *
    rw [List.map_cons,List.sum_cons,ih,copies]
    cases h : full 0 l e <;> simp [h,Nat.add_comm]

theorem load_step (h l : ℕ) (es : List (Lifetime V)) :
    load (h+1) l es = (here (h+1) l es).length +
      load h l (pending (h+1) l es) + load h (l+2^h) (pending (h+1) l es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold load here pending at *
    rw [List.map_cons,List.sum_cons,ih,copies]
    cases x : full (h+1) l e
    · cases y : partialHit (h+1) l e <;> simp [x,y]; omega
    · have y : partialHit (h+1) l e = false := by simp [partialHit,x]
      simp [x,y]
      omega

theorem load_bound (h l : ℕ) (es : List (Lifetime V)) :
    load h l es ≤ es.length * (2*h+1) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (copies_bound e h l) ih

end AlgorithmAnalysis.Disjoint.Rollback
