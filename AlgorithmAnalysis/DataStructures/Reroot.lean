module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# All distance sums on an ordered tree

The input is the forest of children of a distinguished root. No bound on
degree is required. A false bit enters the first child, a true bit skips
one sibling. Only the former travels an edge. Answers are in preorder.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot
open Measured
inductive Forest
  | nil
  | cons (children siblings : Forest)
  deriving Repr
open Forest
abbrev Path := List Bool

def paths : Forest → List Path
  | nil => []
  | cons l r => (false::[]) :: ((paths l).map (false::·) ++ (paths r).map (true::·))

def depth : Path → ℤ
  | [] => 0
  | false::p => 1 + depth p
  | true::p => depth p

def dist : Path → Path → ℤ
  | [], q => depth q
  | b::p,[] => depth (b::p)
  | b::p,c::q => if b=c then dist p q else depth (b::p) + depth (c::q)

def total (t : Forest) (p : Path) := ((paths t).map (dist p)).sum
def n (t : Forest) : ℤ := (paths t).length

theorem n_cons (l r : Forest) : n (cons l r) = 1+n l+n r := by
  simp [n,paths]
  omega

private theorem shift (a : ℤ) (ps : List Path) :
    (ps.map fun p => a + depth p).sum = a * ps.length + (ps.map depth).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,Int.natCast_one]
    ring

theorem root (l r : Forest) : total (cons l r) [] = 1 + n l + total l [] + total r [] := by
  simp only [total,paths,List.map_cons,List.map_append,List.map_map,Function.comp_def,
    List.sum_cons,List.sum_append,dist,depth,shift,n]
  ring

theorem enter (l r : Forest) (p : Path) :
    total (cons l r) (false::p) =
      depth p + total l p + (1+depth p)*n r + total r [] := by
  have e : dist p [] = depth p := by cases p <;> simp [dist,depth]
  simp only [total,paths,List.map_cons,List.map_append,List.map_map,Function.comp_def,
    List.sum_cons,List.sum_append,dist,↓reduceIte,Bool.false_eq_true,depth,e,shift,n]
  ring

theorem skip (l r : Forest) (p : Path) :
    total (cons l r) (true::p) =
      (depth p+1)*(1+n l) + total l [] + total r p := by
  simp only [total,paths,List.map_cons,List.map_append,List.map_map,Function.comp_def,
    List.sum_cons,List.sum_append,dist,↓reduceIte,Bool.true_eq_false,depth,n,
    ← add_assoc (depth p) 1,shift]
  ring

inductive Cache
  | nil
  | cons (size : ℤ) (children siblings : Cache)
inductive Visit | edge

def size : Forest → ℕ
  | nil => 0
  | cons l r => 1 + size l + size r

theorem size_eq (t : Forest) : size t = (paths t).length := by
  induction t with
  | nil => rfl
  | cons l r hl hr => simp [size,paths,hl,hr]; omega

def cache : Forest → Cache
  | nil => .nil
  | cons l r => .cons (1+n l) (cache l) (cache r)

def down : Forest → Measured Visit (ℤ × ℤ × Cache)
  | nil => .pure (0,0,.nil)
  | cons l r => (down l).bind fun (a,d,u) => (down r).bind fun (b,e,v) =>
    tick Visit (1+a+b,1+a+d+e,.cons (1+a) u v)

theorem down_spec (t : Forest) : down t = ⟨(n t,total t [],cache t),size t⟩ := by
  induction t with
  | nil => rfl
  | cons l r hl hr =>
    simp only [down,hl,hr,Measured.bind,tick,cache,n_cons,root,size]
    congr 1
    omega

/-- Passing an output tail avoids repeated append on long paths. -/
def up (N : ℤ) : Cache → ℤ → List ℤ → Measured Visit (List ℤ)
  | .nil,_,out => .pure out
  | .cons k l r,d,out =>
    let a := d + N - 2*k
    (up N r d out).bind fun rest => (up N l a rest).bind fun kids =>
      tick Visit (a::kids)

def answer (t : Forest) (N d : ℤ) (p : Path) :=
  total t p + (N - n t)*depth p + d - total t []

theorem up_spec (t : Forest) (N d : ℤ) (out : List ℤ) :
    up N (cache t) d out = ⟨(paths t).map (answer t N d) ++ out,size t⟩ := by
  induction t generalizing d out with
  | nil => rfl
  | cons l r hl hr =>
    have left : (fun p => answer (cons l r) N d (false::p)) =
        answer l N (d+N-2*(1+n l)) := by
      funext p
      simp only [answer,enter,n_cons,root,depth]
      ring
    have right : (fun p => answer (cons l r) N d (true::p)) = answer r N d := by
      funext p
      simp only [answer,skip,n_cons,root,depth]
      ring
    have fst : answer (cons l r) N d [false] = d+N-2*(1+n l) := by
      rw [congrFun left []]
      simp [answer,depth]
    simp only [cache,up,hr,hl,Measured.bind,tick,paths,List.map_cons,List.map_append,
      List.map_map,Function.comp_def,left,right,fst,List.cons_append,List.append_assoc,size]
    congr 1
    omega

def solve (t : Forest) := (down t).bind fun (k,d,c) => (up (k+1) c d []).map (d::·)

theorem solve_spec (t : Forest) :
    let ps := [] :: paths t
    solve t = ⟨ps.map (fun p => (ps.map (dist p)).sum),2*size t⟩ := by
  have e : answer t (n t+1) (total t []) =
      fun p => (([] :: paths t).map (dist p)).sum := by
    funext p
    have h : dist p [] = depth p := by cases p <;> simp [dist,depth]
    simp only [answer,List.map_cons,List.sum_cons,h,total]
    ring
  simp only [solve,down_spec,Measured.bind,Measured.map,up_spec,List.append_nil,e]
  simp only [
    List.map_cons,List.sum_cons,dist,depth,zero_add,Nat.two_mul,total]

end AlgorithmAnalysis.Reroot
