module
public import AlgorithmAnalysis.Advanced.DeBruijnGraph
public import Mathlib.Data.List.OfFn

/-!
# De Bruijn sequences from Euler circuits

Start with the constant vertex word and append the last symbol of
each traversed edge. Consecutive windows in the resulting linear word
decode exactly the traversed edge identities, in circuit order.
-/
@[expose] public section
namespace AlgorithmAnalysis.DeBruijn
open Tours Measured
variable {a n : ℕ}

def windows (n : ℕ) (xs : List (Fin a)) :=
  (List.range (xs.length - n)).map fun i => (xs.drop i).take (n+1)

theorem peel (xs : List (Fin a)) (h : n < xs.length) :
    windows n xs = xs.take (n+1) :: windows n xs.tail := by
  unfold windows
  rw [show xs.length-n = (xs.tail.length-n)+1 by rw [List.length_tail]; omega,
    List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,List.drop_tail]

def symbol (e : Code a (n+1)) := (encode a (n+1)).symm e (Fin.last n)

def spell (x : Code a n) (es : List (Code a (n+1))) :=
  List.ofFn ((encode a n).symm x) ++ es.map (symbol (a := a) (n := n))

def decode (e : Code a (n+1)) := List.ofFn ((encode a (n+1)).symm e)

theorem trace_spec {x y : Code a n} {es : List (Code a (n+1))}
    (h : Trace (graph a n) x es y) :
    windows n (spell x es) = es.map (decode (a := a) (n := n)) := by
  induction h with
  | nil => simp [windows,spell]
  | @cons x y e es first _ ih =>
    let w := (encode a (n+1)).symm e
    have eq : spell x (e::es) = List.ofFn w ++ es.map (symbol (a := a) (n := n)) := by
      rw [← first,spell,List.map_cons,← List.singleton_append,← List.append_assoc]
      congr 1
      rw [List.ofFn_succ' w,List.concat_eq_append]
      simp [graph,symbol,w]; rfl
    have tail : (spell x (e::es)).tail = spell ((graph a n).y e) es := by
      rw [eq,List.ofFn_succ]
      simp [spell,graph,w]; rfl
    rw [peel _ (by simp [spell]),tail,ih,eq,List.take_append_of_le_length
      (by simp : n+1 ≤ (List.ofFn w).length),List.take_of_length_le (by simp),List.map_cons]
    rfl

def solve (n : ℕ) (z : Fin a) :=
  (run (graph a n) (start n z)).map fun p => spell (start n z) p.1

theorem decode_inj (a n : ℕ) : Function.Injective (decode (a := a) (n := n)) :=
  fun _ _ e => (encode _ _).symm.injective (List.ofFn_injective e)

theorem solve_spec (n : ℕ) (z : Fin a) :
    let r := solve n z
    r.cost = 2*a^(n+1)+1 ∧ r.value.length = a^(n+1)+n ∧
    (windows n r.value).Nodup ∧ ∀ w : Word a (n+1),
      (windows n r.value).count (List.ofFn w) = 1 := by
  let s := start n z
  let tour := run (graph a n) s
  obtain ⟨_,⟨p,_⟩,t⟩ := run_complete (graph a n) s s (balanced _) (fun _ => reach _ z _)
  have len := p.length_eq
  rw [List.length_finRange] at len
  have unique := (p.nodup_iff.mpr (List.nodup_finRange _)).map (decode_inj a n)
  have c := (work (graph a n) s).2
  rw [len] at c
  refine ⟨c,?_,?_,fun w => ?_⟩
  · change (spell s tour.value.1).length = _
    unfold tour
    simp [spell,len,Nat.add_comm]
  · rw [solve,Measured.map]
    exact (trace_spec t).symm ▸ unique
  · apply List.count_eq_one_of_mem
    · exact (trace_spec t).symm ▸ unique
    · change List.ofFn w ∈ windows n (spell s tour.value.1)
      rw [trace_spec t]
      exact List.mem_map.mpr ⟨encode a (n+1) w,p.mem_iff.mpr (List.mem_finRange _),
        by simp [decode]⟩

end AlgorithmAnalysis.DeBruijn
