module
public import Mathlib.Tactic.Ring

/-! A path matching tiles [i,n) with dominoes and singletons.
The singletons are the exposed vertices. Alternating augmentations
join consecutive singletons and retile that interval by dominoes. -/
@[expose] public section
namespace AlgorithmAnalysis.PathPhases

inductive Tiles : ℕ → ℕ → List ℕ → Prop
  | nil {i} : Tiles i i []
  | hole {i n xs} : Tiles (i+1) n xs → Tiles i n (i::xs)
  | pair {i n xs} : Tiles (i+2) n xs → Tiles i n xs

variable {i n d k a b : ℕ} {xs : List ℕ}

theorem pad (k : ℕ) (w : Tiles (i+2*k) n xs) : Tiles i n xs := by
  induction k generalizing i with
  | zero => simpa using w
  | succ k ih => exact .pair (ih (by rw [show i+2+2*k=i+2*(k+1) by omega]; exact w))

def p (i : ℕ) := i*(i+2)
def holes : ℕ → ℕ → List ℕ
  | _,0 => []
  | i,d+1 => p i :: holes (i+1) d

theorem diff (i : ℕ) : p (i+1) = p i+2*i+3 := by unfold p; ring

theorem layout (i d : ℕ) :
    Tiles (p i) ((i+d+1)*(i+d+1)) (holes i (d+1)) := by
  induction d generalizing i with
  | zero =>
    rw [holes, holes, show (i+0+1)*(i+0+1)=p i+1 by unfold p; ring]
    exact .hole .nil
  | succ d ih =>
    rw [holes]
    apply Tiles.hole
    apply pad (i+1)
    rw [show p i+1+2*(i+1)=p (i+1) by rw [diff]; omega,
      show i+(d+1)+1=i+1+d+1 by omega]
    exact ih (i+1)

def Adj (xs : List ℕ) (a b : ℕ) := ∃ u v, xs = u ++ a::b::v

theorem adjacent (h : Adj (holes i d) a b) :
    ∃ j, i ≤ j ∧ a=p j ∧ b=p (j+1) := by
  obtain ⟨u,v,r⟩ := h
  induction u generalizing i d with
  | nil =>
    cases d with
    | zero => simp [holes] at r
    | succ d =>
      cases d with
      | zero => simp [holes] at r
      | succ d => simp only [holes,List.nil_append,List.cons.injEq] at r
                  exact ⟨i,le_rfl,r.1.symm,r.2.1.symm⟩
  | cons u us ih =>
    cases d with
    | zero => simp [holes] at r
    | succ d =>
      simp only [holes,List.cons_append,List.cons.injEq] at r
      obtain ⟨j,h,z,w⟩ := ih r.2
      exact ⟨j,by omega,z,w⟩

/-- Compressed path execution restricted to unique shortest augmentations.
The first phase may choose any maximal set of disjoint unit intervals. -/
inductive Finish (n : ℕ) : List ℕ → ℕ → Prop
  | done : Tiles 0 n [] → Finish n [] 0
  | first {a b k : ℕ} {xs : List ℕ} : Tiles 0 n (a::b::xs) →
      (∀ x y, Adj (a::b::xs) x y → (x=a ∧ y=b) ∨ b-a < y-x) →
      Finish n xs k → Finish n (a::b::xs) (k+1)

theorem rounds (i k : ℕ) :
    Finish ((2*i+2*k)*(2*i+2*k)) (holes (2*i) (2*k)) k := by
  induction k generalizing i with
  | zero =>
    rw [Nat.mul_zero,holes]; apply Finish.done
    apply pad (2*i*i)
    rw [show 0+2*(2*i*i)=(2*i+0)*(2*i+2*0) by ring]
    exact .nil
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,holes,holes]
    apply Finish.first
    · apply pad (2*i*(i+1))
      rw [show 0+2*(2*i*(i+1))=p (2*i) by unfold p; ring,← holes,← holes,
          show 2*i+(2*k+1+1)=2*i+(2*k+1)+1 by omega]
      exact layout _ _
    · intro x y h
      rw [← holes,← holes] at h
      obtain ⟨j,r,rfl,rfl⟩ := adjacent h
      by_cases u : j=2*i
      · exact .inl (by simp [u])
      right
      rw [diff,diff j]
      omega
    · rw [show 2*i+1+1=2*(i+1) by omega,show 2*i+(2*k+1+1)=2*(i+1)+2*k by omega]
      exact ih (i+1)

def Initial (n : ℕ) (xs : List ℕ) := Tiles 0 n xs ∧ ∀ a b, Adj xs a b → a+1 < b

theorem two_orders (k : ℕ) :
    let n := 4*k*k
    (Initial n [] ∧ Finish n [] 0) ∧
    (Initial n (holes 0 (2*k)) ∧ Finish n (holes 0 (2*k)) k) := by
  have v : Tiles 0 (4*k*k) [] := by
    apply pad (2*k*k); rw [show 0+2*(2*k*k)=4*k*k by ring]; exact .nil
  have h := rounds 0 k
  rw [show 2*0+2*k=2*k by omega,show 2*k*(2*k)=4*k*k by ring] at h
  refine ⟨⟨⟨v,by simp [Adj]⟩,.done v⟩,⟨?_,?_⟩,h⟩
  · have m : ∀ {x d}, Finish (4*k*k) x d → Tiles 0 (4*k*k) x := by
      intro x d w; cases w with
      | done t | first t _ _ => exact t
    exact m h
  · intro x y w
    obtain ⟨j,_,rfl,rfl⟩ := adjacent w
    rw [diff]; omega
end AlgorithmAnalysis.PathPhases
