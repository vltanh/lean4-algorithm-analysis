module
public import AlgorithmAnalysis.DataStructures.TreeSweep

/-!
# Distance multiplicities under changes of root

The two sides of an edge give independent trees. Every path joining
the sides has length equal to the two endpoint depths plus one.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot.Centroid
open Forest Sweep

def grid {α β : Type} (f : α → β → ℕ) (xs : List α) (ys : List β) :=
  (xs.map fun x => (ys.map (f x)).sum).sum

theorem grid_sym {α : Type} {f : α → α → ℕ} (h : ∀ x y, f x y = f y x)
    (xs ys : List α) : grid f xs ys = grid f ys xs := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    simp only [grid,List.map_cons,List.sum_cons,List.sum_map_add] at *
    rw [ih]
    have e : f x = fun y => f y x := funext (h x)
    rw [e]

theorem grid_left {α β : Type} (f : α → β → ℕ) (xs ys : List α) (zs : List β) :
    grid f (xs ++ ys) zs = grid f xs zs + grid f ys zs := by
  simp [grid]

theorem grid_right {α β : Type} (f : α → β → ℕ) (xs : List α) (ys zs : List β) :
    grid f xs (ys ++ zs) = grid f xs ys + grid f xs zs := by
  simp [grid,List.sum_map_add]

def hit (k d : ℤ) : ℕ := if d = k then 1 else 0
def cross (k : ℤ) := grid (fun x y : ℤ => hit k (x+y))

theorem cross_sym (k : ℤ) (xs ys : List ℤ) : cross k xs ys = cross k ys xs :=
  grid_sym (fun x y => by rw [add_comm x y]) xs ys

def raise (xs : List ℤ) := xs.map (1+·)
def depths (t : Forest) := (paths t).map depth
def branch (t : Forest) := raise (0::depths t)

theorem depths_cons (l r : Forest) : depths (cons l r) = branch l ++ depths r := by
  simp [depths,paths,branch,raise,Function.comp_def,depth]

def pairs (k : ℤ) : Forest → ℕ
  | nil => 0
  | cons l r => pairs k l + pairs k r + cross k (branch l) (0::depths r)

/-- The ordered sum counts both orientations and includes every diagonal entry. -/
theorem ordered (k : ℤ) (t : Forest) :
    grid (fun x y => hit k (dist x y)) (vertices t) (vertices t) =
      2 * pairs k t + (size t + 1) * hit k 0 := by
  let f := fun x y => hit k (dist x y)
  have sy : ∀ x y, f x y = f y x := by
    have e (x y : Path) : dist x y = dist y x := by
      induction x generalizing y with
      | nil => cases y <;> simp [dist]
      | cons a x ih =>
        cases y with
        | nil => simp [dist]
        | cons b y =>
          simp only [dist]
          simp only [ih y,add_comm (depth (a::x)),eq_comm (a := a)]
    exact fun x y => congrArg (hit k) (e x y)
  induction t with
  | nil => simp [grid,vertices,paths,dist,depth,pairs,size]
  | cons l r hl hr =>
    let a := (vertices l).map (false::·)
    let b := (vertices r).map sibling
    have p : (a ++ ([] :: (paths r).map (true::·))).Perm (vertices (cons l r)) := by
      simpa [a,vertices,paths] using
        (List.perm_middle (a := ([] : Path)) (l₁ := a) (l₂ := (paths r).map (true::·)))
    have p' : (a ++ b).Perm (vertices (cons l r)) := by
      have h : (paths r).map sibling = (paths r).map (true::·) := by
        refine List.map_congr_left (fun x hx => ?_)
        cases x with
        | nil => cases r <;> simp [paths] at hx
        | cons => rfl
      simpa only [b,vertices,List.map_cons,sibling,h] using p
    have eqv : grid f (a ++ b) (a ++ b) = grid f (vertices (cons l r)) (vertices (cons l r)) := by
      unfold grid
      exact (p'.map _).sum_eq.trans (congrArg List.sum (List.map_congr_left
        (fun x _ => (p'.map (f x)).sum_eq)))
    have aa : grid f a a = grid f (vertices l) (vertices l) := by
      simp [a,grid,f,dist,Function.comp_def]
    have bb : grid f b b = grid f (vertices r) (vertices r) := by
      have h (x y : Path) : dist (sibling x) (sibling y) = dist x y := by
        cases x <;> cases y <;> simp [sibling,dist,depth]
      simp [b,grid,f,h,Function.comp_def]
    have ab : grid f a b = cross k (branch l) (0::depths r) := by
      have h (x y : Path) : dist (false::x) (sibling y) = (1+depth x) + depth y := by
        cases y <;> simp [sibling,dist,depth]
      simp only [a,b,cross,grid,f,branch,raise,depths,vertices,h,List.map_map,
        Function.comp_def,List.map_cons,depth]
    change grid f _ _ = _
    change grid f _ _ = _ at hl hr
    rw [← eqv,grid_left,grid_right,grid_right,grid_sym sy b a,aa,bb,ab,hl,hr,pairs,size]
    simp only [Nat.add_mul]
    omega

def append : Forest → Forest → Forest
  | nil,r => r
  | cons l s,r => cons l (append s r)

theorem depths_append (t r : Forest) : depths (append t r) = depths t ++ depths r := by
  induction t with
  | nil => rfl
  | cons l s _ ih => rw [append,depths_cons,ih,depths_cons,List.append_assoc]

theorem size_append (t r : Forest) : size (append t r) = size t + size r := by
  induction t with
  | nil => simp [append,size]
  | cons l s _ ih => simp [append,size,ih,Nat.add_assoc]

theorem pairs_append (k : ℤ) (t r : Forest) :
    pairs k (append t r) = pairs k t + pairs k r + cross k (depths t) (depths r) := by
  induction t with
  | nil => simp [append,pairs,depths,paths,cross,grid]
  | cons l s _ ih =>
    rw [append,pairs,ih,pairs,depths_append,depths_cons,← List.cons_append]
    simp only [cross,grid_right,grid_left]
    omega

theorem permute (k : ℤ) (l r s : Forest) :
    pairs k (cons l (append r s)) = pairs k (append r (cons l s)) := by
  rw [pairs,pairs_append,depths_append,← List.cons_append,pairs_append,pairs,depths_cons]
  have e := cross_sym k (branch l) (depths r)
  simp only [cross,grid,List.map_cons,List.sum_cons,List.map_append,
    List.sum_append,List.sum_map_add] at *
  omega

theorem rotate (k : ℤ) (l r : Forest) : pairs k (cons l r) = pairs k (cons r l) := by
  have e (xs ys : List ℤ) : cross k (raise xs) ys = cross k xs (raise ys) := by
    simp only [cross,grid,raise,List.map_map,Function.comp_def]
    have shift (x y : ℤ) : 1+x+y = x+(1+y) := by omega
    simp only [shift]
  rw [pairs,pairs,add_comm (pairs k l),branch,e,cross_sym]
  rfl

end AlgorithmAnalysis.Reroot.Centroid
