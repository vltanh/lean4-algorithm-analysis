module
public import AlgorithmAnalysis.Advanced.Centroid

/-!
# Counting unordered pairs at a fixed distance

Query the depth histogram before inserting a branch. A pair contributes
at the first centroid separating its endpoints. The histogram starts
with the centroid itself at depth zero.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot.Centroid
open Forest Measured

def collect : Forest → ℤ → List ℤ → List ℤ
  | nil,_,out => out
  | cons l r,d,out => d :: collect l (d+1) (collect r d out)

theorem collect_spec (t : Forest) (d : ℤ) (out : List ℤ) :
    collect t (d+1) out = (depths t).map (d+·) ++ out := by
  induction t generalizing d out with
  | nil => rfl
  | cons l r left right =>
    rw [collect,left,right,depths_cons]
    simp [branch,raise,Function.comp_def,add_assoc]

def distances (l : Forest) := 1 :: collect l (1+1) []

theorem distances_spec (l : Forest) : distances l = branch l ∧ (branch l).length = weight l := by
  rw [distances,collect_spec]
  simp [branch,raise,weight,size_eq,depths]

abbrev Histogram := Std.HashMap ℤ ℕ

def Counts (m : Histogram) (xs : List ℤ) :=
  ∀ q, m.getD q 0 = (xs.map (hit q)).sum

def insertMany : List ℤ → Histogram → Measured Visit Histogram
  | [],m => .pure m
  | d::ds,m => (insertMany ds m).bind fun s => tick Visit (s.insert d (s.getD d 0 + 1))

theorem insert_spec (xs ys : List ℤ) (m : Histogram) (h : Counts m ys) :
    let y := insertMany xs m
    y.cost = xs.length ∧ Counts y.value (xs ++ ys) := by
  induction xs with
  | nil => exact ⟨rfl,h⟩
  | cons d ds ih =>
    obtain ⟨c,q⟩ := ih
    simp only [insertMany,Measured.bind,tick,List.length_cons,c,List.cons_append]
    refine ⟨trivial,fun z => ?_⟩
    simp only [Std.HashMap.getD_insert,beq_iff_eq,List.map_cons,List.sum_cons]
    rw [hit]
    split
    · subst z
      rw [q,Nat.add_comm]
    · rw [q,Nat.zero_add]

def lookup (k : ℤ) (m : Histogram) : List ℤ → Measured Visit ℕ
  | [] => .pure 0
  | d::ds => (tick Visit (m.getD (k-d) 0)).bind fun y =>
    (lookup k m ds).map (y+·)

theorem lookup_spec (k : ℤ) (xs ys : List ℤ) (m : Histogram) (h : Counts m ys) :
    lookup k m xs = ⟨cross k xs ys,xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have e : hit (k-d) = fun y => hit k (d+y) := by
      funext y
      unfold hit
      have : y=k-d ↔ d+y=k := by omega
      simp only [this]
    simp [lookup,Measured.bind,Measured.map,tick,ih,h (k-d),e,cross,grid,Nat.add_comm]

def pivot (k : ℤ) : Forest → Measured Visit (Histogram × ℕ)
  | nil => .pure ((∅ : Histogram).insert 0 1,0)
  | cons l r => (pivot k r).bind fun (m,c) =>
    let xs := distances l
    (lookup k m xs).bind fun z => (insertMany xs m).map (·,c+z)

theorem pivot_spec (k : ℤ) (t : Forest) :
    let x := pivot k t
    x.cost = 2 * size t ∧ Counts x.value.1 (0::depths t) ∧
    x.value.2 + ((children t).map (pairs k)).sum = pairs k t := by
  induction t with
  | nil =>
    refine ⟨rfl,fun q => ?_,rfl⟩
    simp [pivot,Measured.pure,Std.HashMap.getD_insert,depths,paths,hit]
  | cons l r _ ih =>
    obtain ⟨c,m,z⟩ := ih
    obtain ⟨d,len⟩ := distances_spec l
    obtain ⟨a,b⟩ := insert_spec (branch l) _ _ m
    simp only [pivot,Measured.bind,d,lookup_spec _ _ _ _ m,Measured.map,a,len,c,children,
      List.map_cons,List.sum_cons,pairs,depths_cons,size]
    refine ⟨by unfold weight; omega,fun q => ?_,?_⟩
    · rw [b]
      exact (List.perm_middle.map (hit q)).sum_eq
    · rw [← z]; ac_rfl

def evaluate (k : ℤ) : ℕ → Plan → Measured Visit ℕ
  | 0,_ => .pure 0
  | j+1,.node s ps => (pivot k s).bind fun (_,n) =>
    (batch (evaluate k j) ps).map fun counts => n+counts.sum

theorem evaluate_spec (k : ℤ) {j : ℕ} {t : Forest} {p : Plan} (h : Valid j t p) :
    let r := evaluate k j p
    r.cost ≤ 2*j*weight t ∧ r.value = pairs k t := by
  induction j generalizing t p with
  | zero => simp [Valid] at h
  | succ j ih =>
    cases p with
    | node s ps =>
      obtain ⟨⟨w,_,q⟩,hp⟩ := h
      have aux (xs : List Forest) (ys : List Plan) (hh : List.Forall₂ (Valid j) xs ys) :
          let r := batch (evaluate k j) ys
          r.cost ≤ (xs.map (fun a => 2*j*weight a)).sum ∧
          r.value = xs.map (pairs k) := by
        induction hh with
        | nil => exact ⟨Nat.le_refl _,rfl⟩
        | cons h _ tail =>
          obtain ⟨c,e⟩ := ih h
          obtain ⟨d,f⟩ := tail
          simp only [batch,Measured.bind,Measured.map,List.map_cons,List.sum_cons,e,f]
          exact ⟨Nat.add_le_add c d,trivial⟩
      obtain ⟨a,b⟩ := aux _ _ hp
      obtain ⟨c,_,e⟩ := pivot_spec k s
      rw [mass] at a
      simp only [evaluate,Measured.bind,Measured.map,c,b,e,q,and_true]
      unfold weight at w ⊢
      rw [Nat.add_right_cancel w] at a ⊢
      rw [Nat.mul_succ 2 j,Nat.add_mul,Nat.mul_succ (2*j)]
      omega

def countPaths (t : Forest) (k : ℤ) : Measured Visit ℕ :=
  (build t).bind (evaluate k (levels t))

/-- The diagonal term handles zero distance. The cost counts cache writes,
size tests, histogram probes and histogram increments. -/
theorem countPaths_spec (t : Forest) (k : ℤ) :
    let x := countPaths t k
    x.cost ≤ 4 * levels t * weight t ∧
    grid (fun a b => hit k (dist a b)) (Sweep.vertices t) (Sweep.vertices t) =
      2 * x.value + weight t * hit k 0 := by
  obtain ⟨a,h⟩ := build_spec t
  obtain ⟨b,e⟩ := evaluate_spec k h
  simp only [countPaths,Measured.bind,e,ordered]
  refine ⟨?_,rfl⟩
  rw [Nat.mul_assoc 4]
  rw [Nat.mul_assoc 2] at a b
  omega

end AlgorithmAnalysis.Reroot.Centroid
