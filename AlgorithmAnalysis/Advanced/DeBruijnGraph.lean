module
public import AlgorithmAnalysis.Graphs.Tours.Euler
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The word overlap graph

An edge is a word, from its prefix to its suffix. Rotating the first
symbol to the end pairs incoming and outgoing edges. A vertex is
reachable from a constant word by shifting in its own symbols.
-/
@[expose] public section
namespace AlgorithmAnalysis.DeBruijn
open Tours Search
abbrev Word (a n : ℕ) := Fin n → Fin a
abbrev Code (a n : ℕ) := Fin (a^n)

def encode (a : ℕ) : (n : ℕ) → Word a n ≃ Code a n
  | 0 =>
    { toFun := fun _ => ⟨0,by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := by intro f; funext i; exact Fin.elim0 i
      right_inv := by
        intro i; apply Fin.ext
        have : i.val < 1 := i.isLt
        change 0=i.val
        omega }
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => Fin a)).symm.trans
      (((Equiv.refl (Fin a)).prodCongr (encode a n)).trans
        (finProdFinEquiv.trans (finCongr Nat.pow_succ'.symm)))

variable {a n : ℕ}

def front (w : Word a (n+1)) : Word a n := fun i => w i.castSucc
def back (w : Word a (n+1)) : Word a n := fun i => w i.succ

def graph (a n : ℕ) : EdgeArray (a^n) (a^(n+1)) :=
  ⟨fun e => encode a n (front ((encode a (n+1)).symm e)),
   fun e => encode a n (back ((encode a (n+1)).symm e)),fun _ => 0⟩

def rotate (a n : ℕ) : Equiv.Perm (Word a (n+1)) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Fin a)).symm.trans
    (Fin.snocEquiv (fun _ : Fin (n+1) => Fin a))

def rot (a n : ℕ) : Equiv.Perm (Code a (n+1)) :=
  (encode a (n+1)).symm.trans ((rotate a n).trans (encode a (n+1)))

theorem rotation (w : Word a (n+1)) : front (rotate a n w) = back w := by
  funext i
  change (Fin.snoc (α := fun _ => Fin a) (back w) (w 0)) i.castSucc = back w i
  exact Fin.snoc_castSucc (α := fun _ => Fin a) _ _ _

theorem balanced (s : Code a n) :
    Balanced (graph a n) (List.finRange (a^(n+1))) s s := by
  have perm : ((List.finRange (a^(n+1))).map (rot a n)).Perm (List.finRange _) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange _).map (rot a n).injective) (List.nodup_finRange _)).mpr
    intro i
    exact iff_of_true (List.mem_map.mpr ⟨_,List.mem_finRange _,(rot a n).apply_symm_apply i⟩)
      (List.mem_finRange _)
  have e : (graph a n).x ∘ rot a n = (graph a n).y := by
    funext i
    simp [graph,rot,rotation]
  have p := perm.map (graph a n).x
  rw [List.map_map,e] at p
  intro x
  rw [p.count_eq x]

def start (n : ℕ) (z : Fin a) := encode a n (fun _ => z)

theorem reach (n : ℕ) (z : Fin a) (x : Code a n) :
    Path (arcs (graph a n)) (start n z) x := by
  have grow (k : ℕ) (w : Word a n) (pad : ∀ i : Fin n, i.val + k < n → w i = z) :
      Path (arcs (graph a n)) (start n z) (encode a n w) := by
    induction k generalizing w with
    | zero =>
      have e : w = fun _ => z := funext (fun i => pad i i.isLt)
      rw [e]
      exact .root
    | succ k ih =>
      let e : Word a (n+1) := Fin.cons z w
      have pred (i : Fin n) (h : i.val + k < n) : front e i = z := by
        cases n with
        | zero => exact Fin.elim0 i
        | succ n =>
          cases i using Fin.cases with
          | zero => exact Fin.cons_zero _ _
          | succ i =>
            rw [front,Fin.castSucc_succ]
            change Fin.cons (α := fun _ => Fin a) z w i.castSucc.succ = _
            rw [Fin.cons_succ]
            apply pad
            simp only [Fin.val_castSucc,Fin.val_succ] at *
            omega
      have eq : back e = w := funext (fun i => Fin.cons_succ _ _ i)
      refine .step (ih _ pred) (mem_arcs.mpr ⟨encode a (n+1) e,?_,?_⟩)
      · simp [graph]
      · simp [graph,eq]
  simpa using grow n ((encode a n).symm x) (by intros; omega)

end AlgorithmAnalysis.DeBruijn
