module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Greedy binary prefix codes

A linear minimum extraction compares weights. The charge excludes computing
weights, allocating nodes and traversing paths. Alphabets can have ties and
symbols can have zero weight.
-/

@[expose] public section
namespace AlgorithmAnalysis.Huffman

inductive Tree (α : Type) where
  | leaf (x : α)
  | fork (l r : Tree α)
  deriving Repr

variable {α : Type}

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork s t => leaves s ++ leaves t

def mass (w : α → ℕ) : Tree α → ℕ
  | .leaf x => w x
  | .fork s t => mass w s + mass w t

def cost (w : α → ℕ) : Tree α → ℕ
  | .leaf _ => 0
  | .fork s t => cost w s + cost w t + mass w s + mass w t

def paths : Tree α → List (α × List Bool)
  | .leaf x => [(x,[])]
  | .fork s t =>
    (paths s).map (fun z => (z.1,false::z.2)) ++ (paths t).map (fun z => (z.1,true::z.2))

def decode : Tree α → List Bool → Option α
  | .leaf x, [] => some x
  | .leaf _, _::_ => none
  | .fork _ _, [] => none
  | .fork s _, false::l => decode s l
  | .fork _ t, true::l => decode t l

inductive Bit | branch

/-- Charge a bit when decoding follows a child of a fork. An invalid
codeword can reach a leaf with bits still unconsumed. -/
def measuredDecode : Tree α → List Bool → Measured Bit (Option α)
  | .leaf x, [] => .pure (some x)
  | .leaf _, _::_ => .pure none
  | .fork _ _, [] => .pure none
  | .fork s t, b::l =>
    (Measured.tick Bit b).bind fun right => measuredDecode (if right then t else s) l
termination_by _ l => l.length

theorem measuredDecode_spec (t : Tree α) (l : List Bool) :
    let r := measuredDecode t l
    r.value = decode t l ∧ r.cost ≤ l.length ∧ (r.value ≠ none → r.cost = l.length) := by
  induction l generalizing t with
  | nil => cases t <;> simp [measuredDecode, decode, Measured.pure]
  | cons b l ih =>
    cases t with
    | leaf x => simp [measuredDecode, decode, Measured.pure]
    | fork s t =>
      cases b
      · obtain ⟨val, le, eq⟩ := ih s
        simp only [measuredDecode, Measured.bind, Measured.tick, decode, List.length_cons]
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨val, by omega, fun h => by have := eq h; omega⟩
      · obtain ⟨val, le, eq⟩ := ih t
        simp only [measuredDecode, Measured.bind, Measured.tick, decode, List.length_cons, ite_true]
        exact ⟨val, by omega, fun h => by have := eq h; omega⟩

inductive Test | compare

def pick (w : α → ℕ) (a : Tree α) : List (Tree α) → Measured Test (Tree α × List (Tree α))
  | [] => .pure (a,[])
  | b::l => (Measured.mk (decide (mass w a ≤ mass w b)) 1).bind fun smaller =>
      if smaller then (pick w a l).map fun z => (z.1,b::z.2)
      else (pick w b l).map fun z => (z.1,a::z.2)

def merge (w : α → ℕ) (a b : Tree α) (l : List (Tree α)) :=
  (pick w a (b::l)).bind fun z =>
    match z.2 with
    | [] => .pure (z.1,[])
    | y::ys => (pick w y ys).map fun p => (Tree.fork z.1 p.1,p.2)

def build (w : α → ℕ) : ℕ → Tree α → List (Tree α) → Measured Test (Tree α)
  | 0, a, _ => .pure a
  | _+1, a, [] => .pure a
  | n+1, a, b::l => (merge w a b l).bind fun z => build w n z.1 z.2

def huffman (w : α → ℕ) (x : α) (xs : List α) :=
  build w xs.length (.leaf x) (xs.map Tree.leaf)

theorem pick_spec (w : α → ℕ) (a : Tree α) (l : List (Tree α)) :
    let z := pick w a l
    z.cost = l.length ∧ (z.value.1 :: z.value.2).Perm (a::l) ∧
      ∀ b ∈ z.value.2, mass w z.value.1 ≤ mass w b := by
  induction l generalizing a with
  | nil => exact ⟨rfl, .refl _, by simp [pick, Measured.pure]⟩
  | cons b l ih =>
    have lower (x : Tree α) : mass w (pick w x l).value.1 ≤ mass w x := by
      obtain ⟨_, perm, least⟩ := ih x
      rcases List.mem_cons.mp (perm.symm.subset List.mem_cons_self) with e | h
      · exact le_of_eq (congrArg (mass w) e.symm)
      exact least _ h
    by_cases ab : mass w a ≤ mass w b
    · obtain ⟨charge, perm, least⟩ := ih a
      simp only [pick, Measured.bind, decide_eq_true ab, ite_true, Measured.map, charge,
        List.length_cons]
      refine ⟨Nat.add_comm _ _, (List.Perm.swap _ _ _).trans
        ((perm.cons _).trans (List.Perm.swap _ _ _)), ?_⟩
      simpa using And.intro ((lower a).trans ab) least
    · obtain ⟨charge, perm, least⟩ := ih b
      simp only [pick, Measured.bind, decide_eq_false ab, Bool.false_eq_true, ite_false,
        Measured.map, charge, List.length_cons]
      refine ⟨Nat.add_comm _ _, (List.Perm.swap _ _ _).trans (perm.cons _), ?_⟩
      simpa using And.intro ((lower b).trans (le_of_not_ge ab)) least

theorem merge_spec (w : α → ℕ) (a b : Tree α) (l : List (Tree α)) :
    let z := merge w a b l
    z.cost = 2*l.length + 1 ∧ z.value.2.length = l.length ∧
    ∃ x y, z.value.1 = .fork x y ∧ (x::y::z.value.2).Perm (a::b::l) ∧
      mass w x ≤ mass w y ∧ ∀ t ∈ z.value.2, mass w y ≤ mass w t := by
  obtain ⟨charge, perm, least⟩ := pick_spec w a (b::l)
  have len := perm.length_eq
  cases rest : (pick w a (b::l)).value.2 with
  | nil => simp [rest] at len
  | cons c cs =>
    rw [rest] at perm least len
    obtain ⟨charge', perm', least'⟩ := pick_spec w c cs
    have len' := perm'.length_eq
    simp only [List.length_cons] at len len' charge
    simp only [merge, Measured.bind, rest, Measured.map, charge, charge']
    exact ⟨by omega, by omega, _, _, rfl, (perm'.cons _).trans perm,
      least _ (perm'.subset List.mem_cons_self), least'⟩

theorem mass_eq (w : α → ℕ) (t : Tree α) : ((leaves t).map w).sum = mass w t := by
  induction t with
  | leaf x => simp [leaves, mass]
  | fork s t hs ht => simp [leaves, mass, hs, ht]

private theorem path_step (w : α → ℕ) (t : Tree α) (labels : (paths t).map Prod.fst = leaves t)
    (lengths : ((paths t).map fun z => w z.1 * z.2.length).sum = cost w t) :
    ((paths t).map fun z => w z.1 * (z.2.length + 1)).sum = cost w t + mass w t := by
  have weight : ((paths t).map fun z => w z.1).sum = mass w t := by
    simpa only [← labels, List.map_map, Function.comp_def] using mass_eq w t
  simp only [Nat.mul_succ, List.sum_map_add, lengths, weight]

theorem paths_spec (w : α → ℕ) (t : Tree α) :
    (paths t).map Prod.fst = leaves t ∧
    ((paths t).map fun z => w z.1 * z.2.length).sum = cost w t ∧
    ∀ z ∈ paths t, ∀ l, decode t (z.2 ++ l) = if l = [] then some z.1 else none := by
  induction t with
  | leaf x =>
    refine ⟨rfl, by simp [paths, cost], ?_⟩
    intro z hz l
    obtain rfl := List.mem_singleton.mp hz
    cases l <;> rfl
  | fork s t hs ht =>
    obtain ⟨ls, cs, ds⟩ := hs
    obtain ⟨lt, ct, dt⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · simp [paths, leaves, Function.comp_def, ls, lt]
    · simp only [paths, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.length_cons, path_step w s ls cs, path_step w t lt ct, cost]
      omega
    intro z hz l
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ds a ha l
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact dt a ha l

theorem decode_iff (t : Tree α) (l : List Bool) (x : α) :
    decode t l = some x ↔ (x,l) ∈ paths t := by
  induction t generalizing l with
  | leaf y =>
    cases l <;> simp [decode, paths, eq_comm]
  | fork s t hs ht =>
    cases l with
    | nil => simp [decode, paths]
    | cons b l => cases b <;> simp [decode, paths, hs, ht, Prod.ext_iff]

/-- A codeword cannot extend a different codeword, even if the labels coincide. -/
theorem prefix_free (t : Tree α) {x y : α} {l r : List Bool}
    (left : (x,l) ∈ paths t) (right : (y,l ++ r) ∈ paths t) : r = [] ∧ x = y := by
  have read := (paths_spec (fun _ => 0) t).2.2 (x,l) left r
  have full := (decode_iff _ _ _).mpr right
  cases r with
  | nil =>
    change decode t (l ++ []) = some x at read
    exact ⟨rfl, Option.some.inj (read.symm.trans full)⟩
  | cons b r =>
    change decode t (l ++ b::r) = none at read
    rw [read] at full
    contradiction

/-! ## A pair of siblings at maximum depth

The list along a chosen branch stores the opposite subtrees, from
the root down. Permuting children leaves the weighted length unchanged,
so each opposite subtree may be placed on the left.
-/

private def height : Tree α → ℕ
  | .leaf _ => 0
  | .fork s t => max (height s) (height t) + 1

private def burden (w : α → ℕ) (d : ℕ) (t : Tree α) := cost w t + d * mass w t

private theorem burden_fork (w : α → ℕ) (d : ℕ) (s t : Tree α) :
    burden w d (.fork s t) = burden w (d+1) s + burden w (d+1) t := by
  simp only [burden, mass, cost, Nat.mul_add, Nat.succ_mul]
  omega

private def outside (w : α → ℕ) : ℕ → List (Tree α) → ℕ
  | _, [] => 0
  | d, s::ss => burden w (d+1) s + outside w (d+1) ss

private def Bounded : List (Tree α) → Prop
  | [] => True
  | s::ss => height s ≤ ss.length + 1 ∧ Bounded ss

private def Split (w : α → ℕ) (d : ℕ) (t : Tree α) : Prop :=
  ∃ (a b : α) (ss : List (Tree α)), Bounded ss ∧ ss.length + 1 = height t ∧
    (a :: b :: ss.flatMap leaves).Perm (leaves t) ∧
    outside w d ss + (d + ss.length + 1) * (w a + w b) = burden w d t

private theorem extend_split {w : α → ℕ} {d : ℕ} {s t : Tree α}
    (le : height s ≤ height t) (split : Split w (d+1) t) : Split w d (.fork s t) := by
  obtain ⟨a, b, ss, ok, len, perm, charge⟩ := split
  refine ⟨a, b, s::ss, ⟨by omega, ok⟩, ?_, ?_, ?_⟩
  · simp only [List.length_cons, height]; omega
  · simp only [List.flatMap_cons, leaves]
    exact (List.perm_middle.symm.cons _).trans
      (List.perm_middle.symm.trans (perm.append_left _))
  · rw [burden_fork, outside, List.length_cons,
      show d + (ss.length+1) + 1 = d+1+ss.length+1 by omega, Nat.add_assoc, charge]

private theorem flip_split {w : α → ℕ} {d : ℕ} {s t : Tree α}
    (split : Split w d (.fork s t)) : Split w d (.fork t s) := by
  obtain ⟨a,b,ss,ok,len,perm,charge⟩ := split
  refine ⟨a, b, ss, ok, ?_, perm.trans List.perm_append_comm, ?_⟩
  · simpa only [height, Nat.max_comm (height t)] using len
  · rw [burden_fork] at charge
    rw [burden_fork, Nat.add_comm (burden w (d+1) t), charge]

private theorem deepest (w : α → ℕ) (d : ℕ) (t : Tree α) (positive : 0 < height t) :
    Split w d t := by
  induction t generalizing d with
  | leaf x => simp [height] at positive
  | fork s t hs ht =>
    by_cases shallow : max (height s) (height t) = 0
    · cases s <;> cases t <;> simp [height] at shallow
      rename_i x y
      refine ⟨x, y, [], trivial, rfl, .refl _, ?_⟩
      simp [outside, burden, mass, cost, Nat.succ_mul]
      omega
    rcases le_total (height s) (height t) with le | le
    · exact extend_split le (ht _ (by omega))
    exact flip_split (extend_split le (hs _ (by omega)))

private theorem fill (w : α → ℕ) (d : ℕ) (ss : List (Tree α)) (z : α) :
    let t := ss.foldr Tree.fork (.leaf z)
    leaves t = ss.flatMap leaves ++ [z] ∧
      burden w d t = outside w d ss + (d + ss.length) * w z := by
  induction ss generalizing d with
  | nil => simp [leaves, outside, burden, cost, mass]
  | cons s ss ih =>
    obtain ⟨labels, charge⟩ := ih (d+1)
    simp only [List.foldr_cons, leaves, labels, List.flatMap_cons, List.append_assoc,
      burden_fork, charge, outside, List.length_cons, true_and,
      show d + (ss.length+1) = d+1+ss.length by omega]
    omega

/-! ## Exchange and contraction -/

private theorem under_append {x a : α} {l r : List α} (p : (x::l).Perm (a::r)) (s : List α) :
    (x::(s ++ l)).Perm (a::(s ++ r)) :=
  List.perm_middle.symm.trans ((p.append_left _).trans List.perm_middle)

private theorem swap_cost {x a d D : ℕ} (small : x ≤ a) (deep : d ≤ D) :
    d*a + D*x ≤ d*x + D*a := by
  have le := Nat.mul_le_mul_left (D-d) small
  have eq (u : ℕ) : d*u + (D-d)*u = D*u := by rw [← Nat.add_mul, Nat.add_sub_of_le deep]
  have := eq x
  have := eq a
  omega

/-- Exchange one occurrence of a light symbol with a symbol at depth
`D`, where every leaf of the given subtree has depth at most `D`. -/
private theorem replace_tree (w : α → ℕ) {x a : α} (small : w x ≤ w a)
    (t : Tree α) (mem : x ∈ leaves t) (d D : ℕ) (deep : d + height t ≤ D) :
    ∃ u, height u = height t ∧ (x::leaves u).Perm (a::leaves t) ∧
      burden w d u + D*w x ≤ burden w d t + D*w a := by
  induction t generalizing d with
  | leaf b =>
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨.leaf a, rfl, .swap _ _ _, ?_⟩
    simp only [height] at deep
    simpa [burden, cost, mass] using swap_cost small deep
  | fork s t hs ht =>
    simp only [height] at deep
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u, hu, perm, charge⟩ := hs h (d+1) (by omega)
      refine ⟨.fork u t, by simp [height, hu], perm.append_right _, ?_⟩
      rw [burden_fork, burden_fork]; omega
    · obtain ⟨u, hu, perm, charge⟩ := ht h (d+1) (by omega)
      refine ⟨.fork s u, by simp [height, hu], under_append perm _, ?_⟩
      rw [burden_fork, burden_fork]; omega

private theorem replace_side (w : α → ℕ) {x a : α} (small : w x ≤ w a)
    (ss : List (Tree α)) (ok : Bounded ss) (mem : x ∈ ss.flatMap leaves)
    (d D : ℕ) (deep : d + ss.length + 1 ≤ D) :
    ∃ us : List (Tree α), Bounded us ∧ us.length = ss.length ∧
      (x::us.flatMap leaves).Perm (a::ss.flatMap leaves) ∧
      outside w d us + D*w x ≤ outside w d ss + D*w a := by
  induction ss generalizing d with
  | nil => simp at mem
  | cons s ss ih =>
    obtain ⟨bound, rest⟩ := ok
    rw [List.length_cons] at deep
    rw [List.flatMap_cons] at mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u, hu, perm, charge⟩ := replace_tree w small s h (d+1) D (by omega)
      refine ⟨u::ss, ⟨hu.symm ▸ bound, rest⟩, rfl, perm.append_right _, ?_⟩
      rw [outside, outside]; omega
    · obtain ⟨us, good, len, perm, charge⟩ := ih rest h (d+1) (by omega)
      refine ⟨s::us, ⟨by omega, good⟩, by simp [len], under_append perm _, ?_⟩
      rw [outside, outside]; omega

private theorem place (w : α → ℕ) {x a : α} (small : w x ≤ w a)
    (ss : List (Tree α)) (ok : Bounded ss) (mem : x ∈ a::ss.flatMap leaves)
    (D : ℕ) (deep : ss.length + 1 ≤ D) :
    ∃ us : List (Tree α), Bounded us ∧ us.length = ss.length ∧
      (x::us.flatMap leaves).Perm (a::ss.flatMap leaves) ∧
      outside w 0 us + D*w x ≤ outside w 0 ss + D*w a := by
  rcases List.mem_cons.mp mem with rfl | h
  · exact ⟨ss, ok, rfl, .refl _, le_rfl⟩
  exact replace_side w small ss ok h 0 D (by omega)

private theorem place_first (w : α → ℕ) {x a b : α} (small : w x ≤ w a)
    (ss : List (Tree α)) (ok : Bounded ss) (mem : x ∈ a::b::ss.flatMap leaves)
    (D : ℕ) (deep : ss.length + 1 ≤ D) :
    ∃ (c : α) (us : List (Tree α)), Bounded us ∧ us.length = ss.length ∧
      (x::c::us.flatMap leaves).Perm (a::b::ss.flatMap leaves) ∧
      outside w 0 us + D*w x + D*w c ≤ outside w 0 ss + D*w a + D*w b := by
  rcases List.mem_cons.mp ((List.Perm.swap b a _).subset mem) with rfl | h
  · exact ⟨a, ss, ok, rfl, .swap _ _ _, by omega⟩
  obtain ⟨us, good, len, perm, cost⟩ := place w small ss ok h D deep
  exact ⟨b, us, good, len, (List.Perm.swap _ _ _).trans
    ((perm.cons _).trans (List.Perm.swap _ _ _)), by omega⟩

/-- Place the two lightest symbols in a deepest sibling pair and replace
their parent by one symbol of the combined weight. Contraction reduces
the weighted length by at least that weight. -/
theorem contract (w : α → ℕ) {x y z : α} {l : List α}
    (small : w x ≤ w y) (next : ∀ u ∈ l, w y ≤ w u) (sum : w z = w x + w y)
    (t : Tree α) (labels : (leaves t).Perm (x::y::l)) :
    ∃ u, (leaves u).Perm (z::l) ∧ cost w u + w z ≤ cost w t := by
  have positive : 0 < height t := by
    cases t with
    | leaf a => have := labels.length_eq; simp [leaves] at this
    | fork s t => simp [height]
  obtain ⟨a,b,ss,ok,_,perm,charge⟩ := deepest w 0 t positive
  have order := perm.trans labels
  have low : w x ≤ w a := by
    have mem := order.subset List.mem_cons_self
    rcases List.mem_cons.mp mem with rfl | h
    · exact le_rfl
    rcases List.mem_cons.mp h with rfl | h
    · exact small
    exact small.trans (next _ h)
  obtain ⟨c,us,good,len,ex,first⟩ :=
    place_first w low ss ok (order.symm.subset List.mem_cons_self) (ss.length+1) le_rfl
  have rest := (ex.trans order).cons_inv
  have low' : w y ≤ w c := by
    rcases List.mem_cons.mp (rest.subset List.mem_cons_self) with rfl | h
    · exact le_rfl
    exact next _ h
  obtain ⟨vs,_,len',ex',second⟩ :=
    place w low' us good (rest.symm.subset List.mem_cons_self) (ss.length+1) (by omega)
  obtain ⟨p,e⟩ := fill w 0 vs z
  refine ⟨vs.foldr Tree.fork (.leaf z), ?_, ?_⟩
  · rw [p]
    exact (List.perm_append_singleton _ _).trans ((ex'.trans rest).cons_inv.cons z)
  simp only [burden, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_add] at e charge
  rw [e, len', len, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, sum, Nat.mul_add]
  omega

/-! ## Optimality over a forest -/

/-- A competitor joins the current trees as whole subtrees. Its total
cost includes their internal costs and the cost of their outer code. -/
theorem build_spec (w : α → ℕ) (n : ℕ) (a : Tree α) (l : List (Tree α)) (len : l.length = n) :
    let z := build w n a l
    z.cost = n^2 ∧ (leaves z.value).Perm ((a::l).flatMap leaves) ∧
    ∀ t, (leaves t).Perm (a::l) →
      cost w z.value ≤ ((a::l).map (cost w)).sum + cost (mass w) t := by
  induction n generalizing a l with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst l
    simp [build, Measured.pure]
  | succ n ih =>
    cases l with
    | nil => simp at len
    | cons b l =>
      have size : l.length = n := Nat.succ.inj len
      obtain ⟨charge, left, x, y, eq, perm, small, next⟩ := merge_spec w a b l
      obtain ⟨count, flat, optimal⟩ := ih (.fork x y) _ (left.trans size)
      simp only [build, Measured.bind, eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [charge, size, count, Nat.pow_two, Nat.pow_two,
          Nat.add_mul n 1 (n+1), Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      · have mapped := perm.flatMap_right leaves
        simp only [List.flatMap_cons, leaves, List.append_assoc] at flat mapped
        exact flat.trans mapped
      intro t p
      obtain ⟨u, labels, bound⟩ :=
        contract (mass w) (z := .fork x y) small next rfl t (p.trans perm.symm)
      have comparison := optimal u labels
      have internal := (perm.map (cost w)).sum_eq
      simp only [List.map_cons, List.sum_cons, cost, mass] at comparison internal bound ⊢
      omega

private def lift : Tree α → Tree (Tree α)
  | .leaf x => .leaf (.leaf x)
  | .fork s t => .fork (lift s) (lift t)

private theorem lift_spec (w : α → ℕ) (t : Tree α) :
    leaves (lift t) = (leaves t).map Tree.leaf ∧
      mass (mass w) (lift t) = mass w t ∧ cost (mass w) (lift t) = cost w t := by
  induction t with
  | leaf x => exact ⟨rfl, rfl, rfl⟩
  | fork s t hs ht =>
    simp [lift, leaves, mass, cost, hs.1, hs.2.1, hs.2.2, ht.1, ht.2.1, ht.2.2]

theorem huffman_spec (w : α → ℕ) (x : α) (xs : List α) :
    let z := huffman w x xs
    z.cost = xs.length^2 ∧ (leaves z.value).Perm (x::xs) ∧
    ∀ t, (leaves t).Perm (x::xs) → cost w z.value ≤ cost w t := by
  obtain ⟨count, flat, optimal⟩ :=
    build_spec w xs.length (.leaf x) (xs.map Tree.leaf) (List.length_map ..)
  refine ⟨count, ?_, ?_⟩
  · simpa [List.flatMap_map, Function.comp_def, leaves, huffman] using flat
  intro t labels
  obtain ⟨leaves_eq, _, cost_eq⟩ := lift_spec w t
  have p := labels.map Tree.leaf
  rw [← leaves_eq] at p
  have bound := optimal (lift t) p
  simpa [Function.comp_def, cost_eq, cost, huffman] using bound

/-! ## Comparison with arbitrary binary prefix codes -/

/-- Distinct positions must have incomparable words. This excludes repeated
words while allowing a label to appear at several positions. -/
def PrefixFree (ps : List (α × List Bool)) : Prop :=
  ps.Pairwise fun p q => ¬ List.IsPrefix p.2 q.2 ∧ ¬ List.IsPrefix q.2 p.2

def codeCost (w : α → ℕ) (ps : List (α × List Bool)) :=
  (ps.map fun p => w p.1 * p.2.length).sum

private def tag (b : Bool) (ps : List (α × List Bool)) :=
  ps.map fun p => (p.1, b::p.2)

private theorem tag_free (b : Bool) (ps : List (α × List Bool)) :
    PrefixFree (tag b ps) ↔ PrefixFree ps := by
  simp [tag, PrefixFree, List.pairwise_map]

theorem paths_prefixFree (t : Tree α) : PrefixFree (paths t) := by
  induction t with
  | leaf x => simp [PrefixFree, paths]
  | fork s t hs ht =>
    change PrefixFree (tag false (paths s) ++ tag true (paths t))
    refine List.pairwise_append.mpr ⟨(tag_free _ _).mpr hs, (tag_free _ _).mpr ht, ?_⟩
    intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    simp

private theorem tag_cost (w : α → ℕ) (b : Bool) (ps : List (α × List Bool)) :
    codeCost w (tag b ps) = codeCost w ps + ((ps.map Prod.fst).map w).sum := by
  simp [codeCost, tag, Function.comp_def, Nat.mul_succ, List.sum_map_add]

private theorem split_words (ps : List (α × List Bool)) (nonempty : ∀ p ∈ ps, p.2 ≠ []) :
    ∃ l r, ps.Perm (tag false l ++ tag true r) := by
  induction ps with
  | nil => exact ⟨[], [], .refl _⟩
  | cons p ps ih =>
    obtain ⟨l,r,perm⟩ := ih fun q h => nonempty q (List.mem_cons_of_mem p h)
    obtain ⟨x, _ | ⟨b,bs⟩⟩ := p
    · exact (nonempty _ List.mem_cons_self rfl).elim
    cases b with
    | false => exact ⟨(x,bs)::l, r, perm.cons _⟩
    | true => exact ⟨l, (x,bs)::r, (perm.cons _).trans List.perm_middle.symm⟩

private def Realizable (w : α → ℕ) (ps : List (α × List Bool)) : Prop :=
  ps ≠ [] → ∃ t, (leaves t).Perm (ps.map Prod.fst) ∧ cost w t ≤ codeCost w ps

/-- A missing branch can be suppressed. Nonnegative weights make that
change weakly decrease the total weighted length. -/
private theorem combine {w : α → ℕ} {l r : List (α × List Bool)}
    (hl : Realizable w l) (hr : Realizable w r) :
    Realizable w (tag false l ++ tag true r) := by
  intro ne
  have labels : ((tag false l ++ tag true r).map Prod.fst) =
      l.map Prod.fst ++ r.map Prod.fst := by simp [tag, Function.comp_def]
  have charge : codeCost w (tag false l ++ tag true r) =
      codeCost w (tag false l) + codeCost w (tag true r) := by simp [codeCost]
  rw [labels, charge, tag_cost, tag_cost]
  by_cases left : l = []
  · subst l
    have right : r ≠ [] := by intro e; simp [e, tag] at ne
    obtain ⟨t,p,c⟩ := hr right
    exact ⟨t,p,by omega⟩
  obtain ⟨s,p,c⟩ := hl left
  by_cases right : r = []
  · subst r
    exact ⟨s, by simpa using p, by omega⟩
  obtain ⟨t,q,e⟩ := hr right
  refine ⟨.fork s t, p.append q, ?_⟩
  rw [cost, ← (p.map w).sum_eq, ← (q.map w).sum_eq, mass_eq, mass_eq]
  omega

private theorem realize_depth (w : α → ℕ) (ps : List (α × List Bool)) (free : PrefixFree ps)
    (d : ℕ) (bound : ∀ p ∈ ps, p.2.length ≤ d) : Realizable w ps := by
  match ps with
  | [] => exact fun h => (h rfl).elim
  | [p] => exact fun _ => ⟨.leaf p.1, .refl _, Nat.zero_le _⟩
  | a::b::ps =>
    have first := (List.pairwise_cons.mp free).1
    have nonempty : ∀ p ∈ a::b::ps, p.2 ≠ [] := by
      intro p hp e
      rcases List.mem_cons.mp hp with rfl | h
      · exact (first b List.mem_cons_self).1 (by rw [e]; exact List.nil_prefix)
      · exact (first _ h).2 (by rw [e]; exact List.nil_prefix)
    have positive := List.length_pos_iff.mpr (nonempty a List.mem_cons_self)
    have le := bound a List.mem_cons_self
    obtain ⟨l,r,p⟩ := split_words _ nonempty
    have preserve : PrefixFree (a::b::ps) ↔ PrefixFree (tag false l ++ tag true r) :=
      p.pairwise_iff (fun h => h.symm)
    obtain ⟨left, right, _⟩ := List.pairwise_append.mp (preserve.mp free)
    have shorter (bit : Bool) (xs : List (α × List Bool))
        (sub : tag bit xs ⊆ tag false l ++ tag true r) :
        ∀ z ∈ xs, z.2.length ≤ d-1 := by
      intro z hz
      have mem : (z.1, bit::z.2) ∈ tag bit xs := List.mem_map_of_mem hz
      have smaller := bound _ (p.symm.subset (sub mem))
      simp only [List.length_cons] at smaller
      omega
    have hl := realize_depth w l ((tag_free _ _).mp left) (d-1)
      (shorter _ _ fun _ h => List.mem_append_left _ h)
    have hr := realize_depth w r ((tag_free _ _).mp right) (d-1)
      (shorter _ _ fun _ h => List.mem_append_right _ h)
    intro ne
    obtain ⟨t,q,c⟩ := combine hl hr (fun e => ne (e ▸ p).eq_nil)
    refine ⟨t, q.trans (p.symm.map _), ?_⟩
    exact c.trans_eq (p.symm.map (fun z : α × List Bool => w z.1 * z.2.length)).sum_eq
termination_by d
decreasing_by all_goals omega

theorem realize_code (w : α → ℕ) (ps : List (α × List Bool))
    (free : PrefixFree ps) (ne : ps ≠ []) :
    ∃ t, (leaves t).Perm (ps.map Prod.fst) ∧ cost w t ≤ codeCost w ps := by
  have bound (xs : List (α × List Bool)) : ∃ d, ∀ p ∈ xs, p.2.length ≤ d := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨d, small⟩ := ih
      refine ⟨max x.2.length d, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact le_max_left _ _
      exact (small p h).trans (le_max_right _ _)
  obtain ⟨d,h⟩ := bound ps
  exact realize_depth w ps free d h ne

/-- Huffman codes minimize weighted length even among prefix-free lists
that leave some branches of the binary tree unused. -/
theorem huffman_prefix_optimal (w : α → ℕ) (x : α) (xs : List α) :
    let code := paths (huffman w x xs).value
    PrefixFree code ∧ (code.map Prod.fst).Perm (x::xs) ∧
      ∀ ps, PrefixFree ps → (ps.map Prod.fst).Perm (x::xs) → codeCost w code ≤ codeCost w ps := by
  obtain ⟨_,p,optimal⟩ := huffman_spec w x xs
  obtain ⟨labels,value,_⟩ := paths_spec w (huffman w x xs).value
  refine ⟨paths_prefixFree _, labels.symm ▸ p, ?_⟩
  intro ps free perm
  have ne : ps ≠ [] := by intro e; have := perm.length_eq; simp [e] at this
  obtain ⟨t,q,c⟩ := realize_code w ps free ne
  exact value.trans_le ((optimal t (q.trans perm)).trans c)

end AlgorithmAnalysis.Huffman
