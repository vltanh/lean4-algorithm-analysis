module
public import AlgorithmAnalysis.Advanced.CentroidPairs
public import Mathlib.Data.Nat.Log
public import Std.Data.HashMap.Lemmas

/-!
# Centroid decomposition and fixed-distance paths

Move the root through a branch heavier than half of the tree. The
component left behind then has at most half of the vertices, so the
search can continue through the cached child sizes. Each decomposition
node stores a tree rooted at its centroid and a plan for each branch.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot.Centroid
open Forest Measured

def weight (t : Forest) := size t + 1

def children : Forest → List Forest
  | nil => []
  | cons l r => l :: children r

def Balanced (N : ℕ) (t : Forest) := ∀ a ∈ children t, 2 * weight a ≤ N

theorem mass (b : ℕ) (t : Forest) :
    ((children t).map (fun a => b * weight a)).sum = b * size t := by
  induction t with
  | nil => simp [children,size]
  | cons l r _ ih =>
    rw [children,List.map_cons,List.sum_cons,ih,← Nat.mul_add,weight,size]
    rw [Nat.add_comm (size l) 1]

def plain : Cache → Forest
  | .nil => nil
  | .cons _ l r => cons (plain l) (plain r)

theorem plain_cache (t : Forest) : plain (cache t) = t := by
  induction t <;> simp_all [plain,cache]

theorem append_nil (t : Forest) : append t nil = t := by
  induction t <;> simp_all [append]

def seek (N : ℕ) : Cache → Forest → Measured Visit Forest
  | .nil,u => .pure u
  | .cons w l r,u => (tick Visit (decide ((N : ℤ) < 2*w))).bind fun heavy =>
    if heavy then seek N l (cons (append (plain r) u) nil)
    else seek N r (cons (plain l) u)

def Centered (t s : Forest) :=
  weight s = weight t ∧ Balanced (weight t) s ∧ ∀ k, pairs k s = pairs k t

theorem seek_spec (N : ℕ) (t u : Forest) (massEq : weight (append t u) = N)
    (small : Balanced N u) :
    (seek N (cache t) u).Ensures (size t) (Centered (append t u)) := by
  induction t generalizing u with
  | nil => exact ⟨Nat.le_refl _,rfl,massEq.symm ▸ small,fun _ => rfl⟩
  | cons l r left right =>
    rw [append] at *
    simp only [seek,cache,tick,Measured.bind,plain_cache]
    have e : n l = size l := by rw [n,size_eq]
    rw [e]
    simp only [decide_eq_true_eq,Ensures,Centered]
    simp only [weight,size,size_append] at massEq
    split
    · have a : weight (append l (cons (append r u) nil)) = N := by
        simp only [weight,size,size_append]; omega
      have b : Balanced N (cons (append r u) nil) := by
        simp only [Balanced,children,List.mem_singleton,forall_eq,weight,size_append]; omega
      obtain ⟨c,w,h,q⟩ := left _ a b
      have d : weight (cons l (append r u)) = N := by
        simp only [weight,size,size_append,massEq]
      refine ⟨by rw [size]; omega,w.trans (a.trans d.symm),by rw [← d] at a; rwa [← a],fun k => ?_⟩
      rw [q,← permute,append_nil,rotate]
    · have a : weight (append r (cons l u)) = N := by
        simp only [weight,size,size_append]; omega
      have b : Balanced N (cons l u) := by
        intro x h
        rcases List.mem_cons.mp h with rfl|m
        · unfold weight; omega
        · exact small _ m
      obtain ⟨c,w,h,q⟩ := right _ a b
      have d : weight (cons l (append r u)) = N := by
        simp only [weight,size,size_append,massEq]
      refine ⟨by rw [size]; omega,w.trans (a.trans d.symm),by rw [← d] at a; rwa [← a],fun k => ?_⟩
      rw [q,permute]

def center (t : Forest) : Measured Visit Forest :=
  (down t).bind fun (s,_,c) => seek (s.toNat + 1) c nil

theorem center_spec (t : Forest) : (center t).Ensures (2 * size t) (Centered t) := by
  have h := seek_spec (weight t) t nil (by rw [append_nil]) (by simp [Balanced,children])
  rw [append_nil] at h
  have e : (n t).toNat + 1 = weight t := by simp [n,weight,size_eq]
  simp only [center,down_spec,Measured.bind,e,Ensures]
  exact ⟨by have := h.1; omega,h.2⟩

inductive Plan
  | node (shape : Forest) (branches : List Plan)

def Valid : ℕ → Forest → Plan → Prop
  | 0,_,_ => False
  | j+1,t,.node s ps => Centered t s ∧ List.Forall₂ (Valid j) (children s) ps

def divide : ℕ → Forest → Measured Visit Plan
  | 0,t => .pure (.node t [])
  | j+1,t => (center t).bind fun s => (batch (divide j) (children s)).map (.node s)

theorem divide_spec (j : ℕ) (t : Forest) (cap : weight t < 2^j) :
    (divide j t).Ensures (2*j*weight t) (Valid j t) := by
  induction j generalizing t with
  | zero => simp only [weight,Nat.pow_zero] at cap; omega
  | succ j ih =>
    obtain ⟨c,w,h,q⟩ := center_spec t
    obtain ⟨b,ok⟩ := batch_spec (divide j) (children (center t).value)
      (fun a => 2*j*weight a) (Valid j) (fun a ha => ih _ (by
        have := h a ha
        rw [Nat.pow_succ] at cap
        omega))
    rw [mass] at b
    simp only [divide,Measured.bind,Measured.map,Ensures,Valid]
    refine ⟨?_,⟨w,h,q⟩,ok⟩
    unfold weight at w ⊢
    rw [Nat.add_right_cancel w] at b
    rw [Nat.mul_succ 2 j,Nat.add_mul,Nat.mul_succ (2*j)]
    omega

def levels (t : Forest) := Nat.log 2 (weight t) + 1
def build (t : Forest) := divide (levels t) t

theorem build_spec (t : Forest) :
    (build t).Ensures (2*levels t*weight t) (Valid (levels t) t) :=
  divide_spec _ t (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

end AlgorithmAnalysis.Reroot.Centroid
