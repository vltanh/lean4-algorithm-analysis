module
public import AlgorithmAnalysis.DynamicProgramming.Digits
public import AlgorithmAnalysis.Sequences.Pattern
public import AlgorithmAnalysis.Core.Joint

/-!
# Counting words with a required substring

A state records the longest prefix ending at the current position until
the first occurrence. The accepting state then absorbs every symbol. On a
mismatch the compiler copies a transition from a shorter prefix, so each
entry takes a single pattern comparison.
-/
@[expose] public section
namespace AlgorithmAnalysis.RequiredPattern
open Pattern Digits

abbrev Rows (b : ℕ) := Array (Vector ℕ b)
variable {b : ℕ}

def get (t : Rows b) (i : ℕ) (c : Fin b) :=
  (t[i]?.map fun row => row[c.val]).getD 0

def fill (p : Word) (a : Array ℕ) (b : ℕ) : ℕ → Measured Comparison (Rows b)
  | 0 => .pure #[]
  | i+1 => (fill p a b i).bind fun t =>
    let x := p[i]?.getD 0
    let row := Vector.ofFn fun c : Fin b =>
      if x = c.val then i+1 else if i = 0 then 0 else get t (link a i) c
    ⟨t.push row, b⟩

theorem fill_spec (p : Word) (a : Array ℕ) (b i : ℕ) (ok : Valid p a)
    (size : a.size = p.length) (hi : i ≤ p.length) :
    let z := fill p a b i
    z.cost = i * b ∧ z.value.size = i ∧
    ∀ q < i, ∀ c : Fin b, ∀ h > q, get z.value q c = (advance p a c.val h q).value := by
  induction i with
  | zero => simp [fill, Measured.pure]
  | succ i ih =>
    obtain ⟨cost, len, prev⟩ := ih (by omega)
    simp only [fill,Measured.bind,Array.size_push,cost,len,Nat.succ_mul,true_and]
    intro q hq c h fuel
    by_cases eq : q = i
    · subst q
      cases h with
      | zero => omega
      | succ h =>
        have lt : i < p.length := hi
        simp only [get,Array.getElem?_push,len,ite_true,Option.map_some,
          Option.getD_some,Vector.getElem_ofFn,List.getElem?_eq_getElem lt]
        by_cases hit : p[i] = c.val
        · simp [advance,List.getElem?_eq_getElem lt,hit,Measured.bind,Measured.pure]
        have miss : p[i]? ≠ some c.val := by simp [List.getElem?_eq_getElem lt,hit]
        rw [(advance_miss p a c.val h i miss).1, ite_eq_right hit]
        by_cases bottom : i = 0
        · simp [bottom,Measured.pure]
        have smaller := (ok.border (q:=i) (by omega) (by omega)).1
        rw [ite_eq_right bottom,ite_eq_right bottom]
        exact prev _ smaller c h (by omega)
    · unfold get
      rw [Array.getElem?_push,len,ite_eq_right eq]
      exact prev _ (by omega) c h fuel

def machine (p : Word) (a : Array ℕ) (t : Rows b) : Machine (p.length+1) where
  next q x :=
    if q.val = p.length then q else
    let k := if h : x < b then get t q ⟨x,h⟩ else (advance p a x (q.val+1) q).value
    ⟨min k p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  final q := decide (q.val = p.length)

def compile (p : Word) (b : ℕ) :=
  (build p).bind fun a => (fill p a b p.length).map (machine p a)

def State (p w : Word) (q : Fin (p.length+1)) : Prop :=
  (q.val = p.length ∧ p <:+: w) ∨ (¬p <:+: w ∧ Best p w q.val)

theorem step (p w : Word) (b x : ℕ) (q : Fin (p.length+1)) (s : State p w q) :
    State p (w ++ [x]) ((compile p b).value.next q x) := by
  obtain ⟨valid,size,_⟩ := build_spec p
  have table := (fill_spec p _ b p.length valid size le_rfl).2.2
  simp only [compile,Measured.bind,Measured.map,machine]
  rcases s with ⟨hit,found⟩ | ⟨absent,best⟩
  · rw [ite_eq_left hit]
    exact .inl ⟨hit,List.infix_concat_iff.mpr (.inr found)⟩
  have ne : q.val ≠ p.length := fun e => absent ((best.full_iff.mp e).isInfix)
  have lt : q.val < p.length := by omega
  have next := (advance_spec p w x _ q.val (q.val+1) valid best (by omega) (by omega)).1
  rw [ite_eq_right ne]
  have lookup : (if h : x < b then
      get (fill p (build p).value b p.length).value q ⟨x,h⟩ else
      (advance p (build p).value x (q.val+1) q).value) =
      (advance p (build p).value x (q.val+1) q).value := by
    split
    · exact table _ lt _ _ (by omega)
    · rfl
  simp only [State,lookup,min_eq_left next.1.1,List.infix_concat_iff,absent,or_false,← next.full_iff]
  by_cases e : (advance p (build p).value x (q.val+1) q).value = p.length
  · exact .inl ⟨e,e⟩
  · exact .inr ⟨e,next⟩

theorem accepts (p w : Word) (b : ℕ) :
    accept (compile p b).value 0 w = if p <:+: w then 1 else 0 := by
  have state : State p w (w.foldl (compile p b).value.next 0) := by
    induction w using List.reverseRecOn with
    | nil =>
      by_cases e : p = []
      · subst p; exact .inl ⟨rfl,List.nil_infix⟩
      exact .inr ⟨by simpa using e,best_nil _⟩
    | append_singleton w x ih =>
      rw [List.foldl_append]
      exact step p w b x _ ih
  unfold accept
  change (if decide ((w.foldl (compile p b).value.next 0).val = p.length) then _ else _) = _
  generalize w.foldl (compile p b).value.next (0 : Fin (p.length+1)) = q at *
  rcases state with ⟨hit,found⟩ | ⟨absent,best⟩
  · simp [hit,found]
  · have ne : q.val ≠ p.length := fun e => absent (best.full_iff.mp e).isInfix
    simp [absent,ne]

inductive Event | comparison | transition

def count (p : Word) (b d : ℕ) : Joint Event ℕ :=
  let m := compile p b
  let z := table m.value b (List.replicate d 0)
  ⟨z.value[(0 : Fin (p.length+1))].1, fun | .comparison => m.cost | .transition => z.cost⟩

theorem count_spec (p : Word) (b d : ℕ) :
    let z := count p b d
    z.value = ((words b d).map fun w => if p <:+: w then 1 else 0).sum ∧
    z.cost .comparison ≤ 2*(p.length-1) + p.length*b ∧
    z.cost .transition = d*((p.length+1)*b) := by
  obtain ⟨valid,size,cost⟩ := build_spec p
  have eq := (fill_spec p _ b p.length valid size le_rfl).1
  obtain ⟨work,values⟩ := table_spec (compile p b).value b (List.replicate d 0)
  refine ⟨?_,Nat.add_le_add cost eq.le,by simpa [count] using work⟩
  simp [count,values,brute,funext (fun w => accepts p w b)]

end AlgorithmAnalysis.RequiredPattern
