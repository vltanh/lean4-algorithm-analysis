module
public import AlgorithmAnalysis.DataStructures.Reroot

/-!
# Maximum matching and minimum vertex cover on arbitrary rooted trees

The parent of a sibling list is shared by all its entries. The two
feasibility predicates specify selections by cases on the first edge.
The minimum cover cost excludes the parent, whose state is fixed.
-/
@[expose] public section
namespace AlgorithmAnalysis.TreeMatching
open Reroot Forest Measured

inductive Matching : Forest → Bool → ℕ → Prop
  | nil {free} : Matching nil free 0
  | skip {l r free i j} : Matching l true i → Matching r free j →
      Matching (cons l r) free (i+j)
  | use {l r i j} : Matching l false i → Matching r false j →
      Matching (cons l r) true (1+i+j)

inductive Cover : Forest → Bool → ℕ → Prop
  | nil {selected} : Cover nil selected 0
  | take {l r selected i j} : Cover l true i → Cover r selected j →
      Cover (cons l r) selected (1+i+j)
  | skip {l r i j} : Cover l false i → Cover r true j →
      Cover (cons l r) true (i+j)

def matchDP : Forest → Measured Visit (ℕ × ℕ)
  | nil => .pure (0,0)
  | cons l r => (matchDP l).bind fun (a,b) => (matchDP r).bind fun (c,d) =>
    tick Visit (b+c,max (b+d) (1+a+c))

def coverDP : Forest → Measured Visit (ℕ × ℕ)
  | nil => .pure (0,0)
  | cons l r => (coverDP l).bind fun (a,b) => (coverDP r).bind fun (c,d) =>
    tick Visit (1+b+c,min (1+b) a+d)

def state (p : ℕ × ℕ) (b : Bool) := if b then p.2 else p.1

theorem match_spec (t : Forest) :
    let z := matchDP t
    z.cost = size t ∧ ∀ b, Matching t b (state z.value b) ∧
      ∀ k, Matching t b k → k ≤ state z.value b := by
  induction t with
  | nil =>
    refine ⟨rfl,fun b => ⟨by cases b <;> exact .nil,?_⟩⟩
    intro k hk
    cases hk
    omega
  | cons l r hl hr =>
    obtain ⟨cl,L⟩ := hl
    obtain ⟨cr,R⟩ := hr
    obtain ⟨a,A⟩ := L false
    obtain ⟨b,B⟩ := L true
    obtain ⟨c,C⟩ := R false
    obtain ⟨d,D⟩ := R true
    simp only [matchDP,Measured.bind,tick,size,cl,cr]
    generalize matchDP l = z, matchDP r = w at *
    rcases z with ⟨⟨i,j⟩,u⟩
    rcases w with ⟨⟨k,m⟩,v⟩
    refine ⟨by omega,?_⟩
    intro free
    constructor
    · cases free
      · exact .skip b c
      · dsimp [state]
        by_cases h : 1+i+k ≤ j+m
        · rw [Nat.max_eq_left h]; exact .skip b d
        · rw [Nat.max_eq_right (by omega)]; exact .use a c
    · intro k h
      cases h with
      | skip x y =>
        have := B _ x
        have := (R free).2 _ y
        cases free <;> simp [state] at * <;> omega
      | use x y =>
        have := A _ x
        have := C _ y
        simp [state] at *
        omega

theorem cover_spec (t : Forest) :
    let z := coverDP t
    z.cost = size t ∧ ∀ b, Cover t b (state z.value b) ∧
      ∀ k, Cover t b k → state z.value b ≤ k := by
  induction t with
  | nil =>
    refine ⟨rfl,fun b => ⟨by cases b <;> exact .nil,?_⟩⟩
    intro k hk
    cases hk
    cases b <;> exact le_rfl
  | cons l r hl hr =>
    obtain ⟨cl,L⟩ := hl
    obtain ⟨cr,R⟩ := hr
    obtain ⟨a,A⟩ := L false
    obtain ⟨b,B⟩ := L true
    obtain ⟨c,C⟩ := R false
    obtain ⟨d,D⟩ := R true
    simp only [coverDP,Measured.bind,tick,size,cl,cr]
    generalize coverDP l = z, coverDP r = w at *
    rcases z with ⟨⟨i,j⟩,u⟩
    rcases w with ⟨⟨k,m⟩,v⟩
    refine ⟨by omega,?_⟩
    intro selected
    constructor
    · cases selected
      · exact .take b c
      · dsimp [state]
        by_cases h : 1+j ≤ i
        · rw [Nat.min_eq_left h]; exact .take b d
        · rw [Nat.min_eq_right (by omega)]; exact .skip a d
    · intro k h
      cases h with
      | take x y =>
        have := B _ x
        have := (R selected).2 _ y
        cases selected <;> simp [state] at * <;> omega
      | skip x y =>
        have := A _ x
        have := D _ y
        simp [state] at *
        omega

/-- A local form of matching–cover duality, with both boundary states. -/
theorem dual (t : Forest) :
    (matchDP t).value.1 = (coverDP t).value.2 ∧
    (matchDP t).value.2 = min (1+(coverDP t).value.2) (coverDP t).value.1 := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons l r hl hr =>
    have mono : ∀ t, (coverDP t).value.2 ≤ (coverDP t).value.1 := by
      intro t
      induction t with
      | nil => exact le_rfl
      | cons u v _ ih =>
        simp only [coverDP,Measured.bind,tick]
        generalize coverDP u = x, coverDP v = y at *
        cases x; cases y
        dsimp only at *
        omega
    have ml := mono l
    have mr := mono r
    simp only [matchDP,coverDP,Measured.bind,tick]
    generalize matchDP l = a, matchDP r = b, coverDP l = c, coverDP r = d at *
    cases a; cases b; cases c; cases d
    dsimp only at *
    omega

end AlgorithmAnalysis.TreeMatching
