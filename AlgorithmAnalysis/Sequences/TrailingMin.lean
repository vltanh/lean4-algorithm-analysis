module
public import AlgorithmAnalysis.Sequences.MonotoneWindow

/-!
# Minimum at every right endpoint

Report the front of the monotone deque even before the window reaches
its full width. Expiration and insertion follow the same schedule as for
complete windows, including the copies made during compaction.
-/

@[expose] public section
namespace AlgorithmAnalysis.TrailingMin
open MonotoneWindow
variable {α : Type} [LinearOrder α]

def run (lo next need : Nat) (q : Queue α) : List α → Joint Event (List (Option α))
  | [] => .pure []
  | x::xs =>
    (insert (next,x) q).bind fun t =>
    match need with
    | k+1 =>
      (run lo (next+1) k t xs).map (t.front.map Prod.snd :: ·)
    | 0 =>
      (Joint.atEvent .copy (expire lo t)).bind fun r =>
      (run (lo+1) (next+1) 0 r xs).map (t.front.map Prod.snd :: ·)

theorem run_cost (lo next need : Nat) (q : Queue α) (xs : List α) :
    (run lo next need q xs).cost = (MonotoneWindow.run lo next need q xs).cost := by
  induction xs generalizing lo next need q with
  | nil => rfl
  | cons x xs ih =>
    cases need <;> simp only [run, MonotoneWindow.run, Joint.bind, Joint.map, ih]

theorem run_length (lo next need : Nat) (q : Queue α) (xs : List α) :
    (run lo next need q xs).value.length = xs.length := by
  induction xs generalizing lo next need q with
  | nil => rfl
  | cons x xs ih =>
    cases need <;> simp only [run, Joint.bind, Joint.map, List.length_cons, ih]

theorem run_get {lo i : Nat} {q : Queue α} {past xs : List α}
    (v : Valid lo past q) (need : Nat) (hi : i < xs.length) :
    (run lo (lo+past.length) need q xs).value[i]? =
      some ((((past ++ xs).take (past.length+i+1)).drop (i-need)).min?) := by
  induction xs generalizing i lo past q need with
  | nil => simp at hi
  | cons x xs ih =>
    let t := insert (lo+past.length,x) q
    have ex : Valid lo (past ++ [x]) t.value := v.add x
    have head : t.value.front.map Prod.snd = (past ++ [x]).min? :=
      ex.front.trans (Windows.reduce_min _)
    cases i with
    | zero =>
      cases need <;> simp only [run,Joint.bind,Joint.map,List.getElem?_cons_zero,Nat.add_zero,
        Nat.zero_sub,List.drop_zero,List.take_length_add_append,List.take_succ_cons,
        List.take_zero] <;> exact congrArg some head
    | succ i =>
      have lt : i < xs.length := Nat.lt_of_succ_lt_succ hi
      cases need with
      | succ k =>
        have h := ih ex k lt
        rw [show (past ++ [x]).length = past.length+1 by simp,
          show lo+(past.length+1) = lo+past.length+1 by omega,
          show past.length+1+i+1=past.length+(i+1)+1 by omega,
          List.append_assoc,List.singleton_append] at h
        simp only [run,Joint.bind,Joint.map,List.getElem?_cons_succ,Nat.succ_sub_succ_eq_sub]
        exact h
      | zero =>
        have rem := ex.remove (by simp)
        have h := ih rem 0 lt
        have e : (past ++ [x]).tail ++ xs = (past ++ x::xs).drop 1 := by
          rw [← List.drop_one,← List.drop_append_of_le_length (by simp),List.append_assoc,
            List.singleton_append]
        rw [show (past ++ [x]).tail.length = past.length by simp,
          show lo+1+past.length = lo+past.length+1 by omega,e,List.take_drop,List.drop_drop,
          show 1+(past.length+i+1)=past.length+(i+1)+1 by omega,
          show 1+(i-0)=i+1 by omega] at h
        simp only [run,Joint.bind,Joint.map,List.getElem?_cons_succ,Nat.sub_zero]
        exact h

def minima (k : Nat) (xs : List α) := run 0 0 k .empty xs

theorem minima_spec (k : Nat) (xs : List α) :
    let z := minima k xs
    z.value.length = xs.length ∧
    (∀ i, i < xs.length → z.value[i]? = some (((xs.take (i+1)).drop (i-k)).min?)) ∧
    z.cost .test ≤ limit (k+1) xs.length ∧ z.cost .copy ≤ xs.length-k := by
  refine ⟨run_length _ _ _ _ _,?_,?_⟩
  · intro i hi
    simpa [minima] using run_get initial k hi
  · rw [minima,run_cost]
    exact ⟨bound (k+1) xs,(MonotoneWindow.minima_spec k xs).2.2⟩


theorem minima_sharp {a b : α} (lt : a < b) (k n : Nat) :
    ∃ xs : List α, xs.length = n ∧ (minima k xs).cost .test = limit (k+1) n := by
  obtain ⟨xs,len,c⟩ := sharp lt (k+1) n
  refine ⟨xs,len,?_⟩
  rw [minima,run_cost]
  exact c

end AlgorithmAnalysis.TrailingMin
