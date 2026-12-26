module
public import AlgorithmAnalysis.Sequences.Coding.Huffman
public import AlgorithmAnalysis.Sequences.Ordering
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Binary coding by a sorted stream and a queue of merged trees

Entries cache the subtree mass. Each comparison uses the front masses
in the merge phase or lexicographic keys during sorting. Arithmetic,
list operations including append, and storage for the code are uncharged.
-/

@[expose] public section
namespace AlgorithmAnalysis.Huffman.TwoQueue

variable {α : Type}

abbrev Entry (α : Type) := ℕ × Tree α
abbrev Queues (α : Type) := List (Entry α) × List (Entry α)

def pop : Queues α → Measured Ordering.Compare (Option (Entry α × Queues α))
  | ([],[]) => .pure none
  | ([],b::r) => .pure (some (b,[],r))
  | (a::l,[]) => .pure (some (a,l,[]))
  | (a::l,b::r) =>
    ⟨if a.1 ≤ b.1 then some (a,l,b::r) else some (b,a::l,r),1⟩

def run : ℕ → Queues α → Measured Ordering.Compare (Option (Tree α))
  | 0,q => (pop q).map (Option.map (fun z => z.1.2))
  | i+1,q =>
    (pop q).bind fun z =>
    match z with
    | none => .pure none
    | some (a,u) =>
      (pop u).bind fun y =>
      match y with
      | none => .pure none
      | some (b,v) => run i (v.1,v.2 ++ [(a.1+b.1,.fork a.2 b.2)])

def sorted (w : α → ℕ) (xs : List α) :=
  run (xs.length - 1) (xs.map (fun x => (w x,Tree.leaf x)),[])

def Best (w : α → ℕ) (xs : List α) (o : Option (Tree α)) :=
  (o = none ↔ xs = []) ∧ ∀ t, o = some t →
    PrefixFree (paths t) ∧ (leaves t).Perm xs ∧
      ∀ ps, PrefixFree ps → (ps.map Prod.fst).Perm xs → cost w t ≤ codeCost w ps

/-! ## Comparison counts -/

def entries (q : Queues α) := q.1 ++ q.2

private theorem pop_cost (q : Queues α) :
    (pop q).cost ≤ 1 ∧ ((entries q).length ≤ 1 → (pop q).cost = 0) ∧
      ∀ a u, (pop q).value = some (a,u) → (entries u).length + 1 = (entries q).length := by
  obtain ⟨l,r⟩ := q
  cases l <;> cases r
  · simp [entries, pop, Measured.pure]
  · simp [entries, pop, Measured.pure]
  · simp [entries, pop, Measured.pure]
  · rename_i a l b r
    by_cases le : a.1 ≤ b.1 <;> simp [entries, pop, le]
    omega

private theorem run_bound (n : ℕ) (q : Queues α) (size : (entries q).length ≤ n+1) :
    (run n q).cost ≤ 2*n - 1 := by
  induction n generalizing q with
  | zero =>
    rw [run]
    exact le_of_eq ((pop_cost q).2.1 size)
  | succ n ih =>
    obtain ⟨first, _, shorter⟩ := pop_cost q
    rw [run]
    cases p : (pop q).value with
    | none =>
      simp only [Measured.bind, p, Measured.pure]
      omega
    | some z =>
      obtain ⟨a,u⟩ := z
      have len := shorter a u p
      obtain ⟨second, last, shrink⟩ := pop_cost u
      cases r : (pop u).value with
      | none =>
        simp only [Measured.bind, p, r, Measured.pure]
        omega
      | some z =>
        obtain ⟨b,v⟩ := z
        have len' := shrink b v r
        let next : Queues α := (v.1,v.2 ++ [(a.1+b.1,.fork a.2 b.2)])
        have total : (entries next).length = (entries v).length + 1 := by
          simp [entries, next, Nat.add_assoc]
        have bound := ih next (by omega)
        simp only [Measured.bind, p, r]
        change (pop q).cost + ((pop u).cost + (run n next).cost) ≤ _
        omega

/-- The first merge needs no key comparison. The last needs at most
one comparison. The bound holds in any input order. -/
theorem sorted_bound (w : α → ℕ) (xs : List α) :
    (sorted w xs).cost ≤ 2*xs.length - 5 := by
  match xs with
  | [] => simp [sorted, run, pop, Measured.map, Measured.pure]
  | [x] => simp [sorted, run, pop, Measured.map, Measured.pure]
  | x::y::xs =>
    let q : Queues α := (xs.map (fun z => (w z,Tree.leaf z)), [(w x+w y,.fork (.leaf x) (.leaf y))])
    have bound := run_bound xs.length q (by simp [entries,q])
    simp only [sorted, List.length_cons, Nat.add_sub_cancel, List.map_cons, run, pop,
      Measured.pure, Measured.bind, Nat.zero_add]
    change (run xs.length q).cost ≤ _
    omega

private def doubling (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => x :: doubling (x+x) n

private theorem doubling_spec (x n : ℕ) :
    (doubling x n).length = n ∧ (doubling x n).Pairwise (· ≤ ·) ∧
    ∀ y ∈ doubling x n, x ≤ y := by
  induction n generalizing x with
  | zero => simp [doubling]
  | succ n ih =>
    obtain ⟨size, order, large⟩ := ih (x+x)
    have bound : ∀ y ∈ doubling (x+x) n, x ≤ y := fun y h => by have := large y h; omega
    simpa [doubling, size, order] using bound

private theorem doubling_cost (n x : ℕ) (t : Tree ℕ) (pos : 0 < x) :
    (run n ((doubling x n).map (fun z => (z,Tree.leaf z)), [(x,t)])).cost = 2*n - 1 := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [run, doubling, pop, Measured.bind, Measured.pure, Measured.map]
    | succ n =>
      have h := ih (x+x) (.fork (.leaf x) t) (by omega)
      rw [doubling, List.map_cons] at h
      rw [run]
      simp only [doubling, List.map_cons, pop, ite_eq_left (le_refl x),
        ite_eq_right (by omega : ¬ x+x ≤ x), Measured.bind, List.nil_append, h]
      omega

/-- With weights 1, 1, 2, 4, 8, and so on, the stream head ties the
queued weight and the next stream head strictly exceeds it. -/
theorem sorted_sharp (n : ℕ) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧ (sorted id xs).cost = 2*n - 5 := by
  match n with
  | 0 => exact ⟨[], rfl, .nil, rfl⟩
  | 1 => exact ⟨[1], rfl, by simp, rfl⟩
  | n+2 =>
    obtain ⟨size, order, large⟩ := doubling_spec 2 n
    refine ⟨1::1::doubling 2 n, by simp [size], ?_, ?_⟩
    · have bound : ∀ y ∈ doubling 2 n, 1 ≤ y := fun y h => by have := large y h; omega
      simpa [order] using bound
    · have h := doubling_cost n 2 (.fork (.leaf 1) (.leaf 1)) (by decide)
      simp only [sorted, List.length_cons, size, Nat.add_sub_cancel, List.map_cons,
        id_eq, run, pop, Measured.pure, Measured.bind, Nat.zero_add, List.nil_append]
      rw [show (1:ℕ)+1 = 2 by rfl, h]
      omega

/-! ## The sorted queues -/

private def Keys (l : List (Entry α)) := l.Pairwise fun a b => a.1 ≤ b.1

private theorem pop_min (q : Queues α) (left : Keys q.1) (right : Keys q.2)
    (pos : 0 < (entries q).length) :
    ∃ a u, (pop q).value = some (a,u) ∧ (a :: entries u).Perm (entries q) ∧
      Keys u.1 ∧ Keys u.2 ∧ u.2 ⊆ q.2 ∧ ∀ b ∈ entries u, a.1 ≤ b.1 := by
  obtain ⟨l,r⟩ := q
  cases l <;> cases r
  · simp [entries] at pos
  · rename_i b r
    obtain ⟨lower, order⟩ := List.pairwise_cons.mp right
    exact ⟨b, ([],r), rfl, .refl _, .nil, order,
      fun _ h => List.mem_cons_of_mem _ h, lower⟩
  · rename_i a l
    obtain ⟨lower, order⟩ := List.pairwise_cons.mp left
    exact ⟨a, (l,[]), rfl, .refl _, order, .nil, fun _ h => h, by simpa [entries] using lower⟩
  · rename_i a l b r
    obtain ⟨al, ls⟩ := List.pairwise_cons.mp left
    obtain ⟨br, rs⟩ := List.pairwise_cons.mp right
    by_cases le : a.1 ≤ b.1
    · refine ⟨a, (l,b::r), by simp [pop, le], .refl _, ls, right, fun _ h => h, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact al x h
      rcases List.mem_cons.mp h with rfl | h
      · exact le
      exact le.trans (br x h)
    · refine ⟨b, (a::l,r), by simp [pop, le], List.perm_middle.symm, left, rs,
        fun _ h => List.mem_cons_of_mem _ h, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact le_of_not_ge le
        exact (le_of_not_ge le).trans (al x h)
      exact br x h

/-- Every generated mass is at most twice the mass of any entry still
in either queue. The next pair therefore sums to at least the rear key. -/
private structure Ready (w : α → ℕ) (q : Queues α) : Prop where
  exactKey : ∀ e ∈ entries q, e.1 = mass w e.2
  left : Keys q.1
  right : Keys q.2
  rear : ∀ a ∈ q.2, ∀ b ∈ entries q, a.1 ≤ 2*b.1

private theorem Ready.extract {w : α → ℕ} {q : Queues α} (ok : Ready w q)
    (pos : 0 < (entries q).length) :
    ∃ a u, (pop q).value = some (a,u) ∧ (a :: entries u).Perm (entries q) ∧
      Ready w u ∧ u.2 ⊆ q.2 ∧ a.1 = mass w a.2 ∧ ∀ b ∈ entries u, a.1 ≤ b.1 := by
  obtain ⟨a,u,e,p,left,right,sub,low⟩ := pop_min q ok.left ok.right pos
  have kept : entries u ⊆ entries q := fun _ h => p.subset (List.mem_cons_of_mem a h)
  exact ⟨a,u,e,p,⟨fun _ h => ok.exactKey _ (kept h),left,right,
    fun _ h _ g => ok.rear _ (sub h) _ (kept g)⟩, sub,
    ok.exactKey _ (p.subset List.mem_cons_self),low⟩

private def enqueue (q : Queues α) (z : Entry α) : Queues α := (q.1, q.2 ++ [z])

private theorem entries_enqueue (q : Queues α) (z : Entry α) :
    entries (enqueue q z) = entries q ++ [z] := by simp [entries, enqueue]

private theorem Ready.push {w : α → ℕ} {q : Queues α} (ok : Ready w q) (z : Entry α)
    (key : z.1 = mass w z.2) (large : ∀ a ∈ q.2, a.1 ≤ z.1)
    (small : ∀ b ∈ entries q, z.1 ≤ 2*b.1) : Ready w (enqueue q z) := by
  refine ⟨?_, ok.left, List.pairwise_append.mpr ⟨ok.right, by simp, ?_⟩, ?_⟩
  · intro a h
    rw [entries_enqueue] at h
    rcases List.mem_append.mp h with h | h
    · exact ok.exactKey _ h
    obtain rfl := List.mem_singleton.mp h
    exact key
  · intro a h b hb
    obtain rfl := List.mem_singleton.mp hb
    exact large a h
  · intro a ha b hb
    rw [entries_enqueue] at hb
    have bound : z.1 ≤ 2*b.1 := by
      rcases List.mem_append.mp hb with h | h
      · exact small _ h
      obtain rfl := List.mem_singleton.mp h
      omega
    rcases List.mem_append.mp ha with h | h
    · exact (large a h).trans bound
    obtain rfl := List.mem_singleton.mp h
    exact bound

private def forest (q : Queues α) := (entries q).map Prod.snd

private theorem step {w : α → ℕ} {q : Queues α} (ok : Ready w q)
    (size : 2 ≤ (entries q).length) :
    ∃ (a : Entry α) (u : Queues α) (b : Entry α) (v : Queues α),
      (pop q).value = some (a,u) ∧ (pop u).value = some (b,v) ∧
      Ready w (enqueue v (a.1+b.1,.fork a.2 b.2)) ∧
      (a.2 :: b.2 :: forest v).Perm (forest q) ∧
      mass w a.2 ≤ mass w b.2 ∧ ∀ t ∈ forest v, mass w b.2 ≤ mass w t := by
  obtain ⟨a,u,p,pa,good,sub,ca,first⟩ := ok.extract (by omega)
  have len := pa.length_eq
  rw [List.length_cons] at len
  obtain ⟨b,v,r,pb,valid,sub',cb,second⟩ := good.extract (by omega)
  have ab := first _ (pb.subset List.mem_cons_self)
  refine ⟨a,u,b,v,p,r,?_,((pb.cons a).trans pa).map Prod.snd,by omega,?_⟩
  · apply valid.push
    · simp [mass, ca, cb]
    · intro t ht
      have low := ok.rear t (sub (sub' ht)) a (pa.subset List.mem_cons_self)
      dsimp
      omega
    · intro t ht
      have high := second _ ht
      dsimp
      omega
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    rw [← cb, ← valid.exactKey _ he]
    exact second _ he

/-! ## Comparison with arbitrary codes -/

private theorem run_optimal (w : α → ℕ) (n : ℕ) (q : Queues α) (ok : Ready w q)
    (size : (forest q).length = n+1) :
    ∃ t, (run n q).value = some t ∧ (leaves t).Perm ((forest q).flatMap leaves) ∧
      ∀ s, (leaves s).Perm (forest q) →
        cost w t ≤ ((forest q).map (cost w)).sum + cost (mass w) s := by
  have len : (entries q).length = n+1 := by simpa [forest] using size
  induction n generalizing q with
  | zero =>
    obtain ⟨a,u,e,p,_⟩ := ok.extract (by omega)
    have empty : entries u = [] := by
      have h := p.length_eq
      rw [List.length_cons] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    have only : forest q = [a.2] := by
      simpa [forest, empty] using p.symm.map Prod.snd
    exact ⟨a.2, by simp [run, Measured.map, e], by simp [only], by simp [only]⟩
  | succ n ih =>
    obtain ⟨a,u,b,v,p,r,valid,order,low,next⟩ := step ok (by omega)
    let out := enqueue v (a.1 + b.1, Tree.fork a.2 b.2)
    have joined : (forest out).Perm (.fork a.2 b.2 :: forest v) := by
      simp only [out, forest, entries_enqueue, List.map_append, List.map_cons, List.map_nil]
      exact List.perm_append_singleton _ _
    have shorter : (forest out).length = n+1 := by
      have one := order.length_eq
      have two := joined.length_eq
      simp only [List.length_cons] at one two
      omega
    obtain ⟨t,result,flat,optimal⟩ := ih out valid shorter (by simpa [forest] using shorter)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [run]
      simp only [Measured.bind, p, r]
      exact result
    · have left := joined.flatMap_right leaves
      have right := order.flatMap_right leaves
      simp only [List.flatMap_cons, leaves, List.append_assoc] at left right
      exact flat.trans (left.trans right)
    intro s perm
    obtain ⟨y,labels,bound⟩ := contract (mass w) (z := .fork a.2 b.2)
      low next rfl s (perm.trans order.symm)
    have score := optimal y (labels.trans joined.symm)
    rw [(joined.map (cost w)).sum_eq] at score
    rw [← (order.map (cost w)).sum_eq]
    simp only [List.map_cons, List.sum_cons, cost, mass] at score bound ⊢
    omega

private theorem lift_tree (w : α → ℕ) (s : Tree α) :
    ∃ t : Tree (Tree α), leaves t = (leaves s).map Tree.leaf ∧
      mass (mass w) t = mass w s ∧ cost (mass w) t = cost w s := by
  induction s with
  | leaf x => exact ⟨.leaf (.leaf x), rfl, rfl, rfl⟩
  | fork a b ha hb =>
    obtain ⟨s,p,m,c⟩ := ha
    obtain ⟨t,q,n,e⟩ := hb
    exact ⟨.fork s t, by simp [leaves,p,q], by simp [mass,m,n], by simp [cost,m,n,c,e]⟩

theorem sorted_best (w : α → ℕ) (xs : List α) (h : xs.Pairwise (fun x y => w x ≤ w y)) :
    Best w xs (sorted w xs).value := by
  cases xs with
  | nil => simp [Best, sorted, run, pop, Measured.pure, Measured.map]
  | cons x xs =>
    let q : Queues α := ((x::xs).map (fun z => (w z,Tree.leaf z)),[])
    have ok : Ready w q := by
      refine ⟨?_, ?_, .nil, by simp [q]⟩
      · intro e he
        have mem : e ∈ (x::xs).map (fun z => (w z,Tree.leaf z)) := by
          simpa [entries,q] using he
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
        rfl
      · exact List.pairwise_map.mpr h
    have labels : forest q = (x::xs).map Tree.leaf := by
      simp [forest, entries, q, Function.comp_def]
    obtain ⟨t,result,flat,optimal⟩ :=
      run_optimal w xs.length q ok (by rw [labels, List.length_map, List.length_cons])
    change Best w (x::xs) (run xs.length q).value
    rw [result]
    refine ⟨by simp, ?_⟩
    intro u e
    obtain rfl := Option.some.inj e
    refine ⟨paths_prefixFree _, ?_, ?_⟩
    · rw [labels] at flat
      simpa [List.flatMap_map, Function.comp_def, leaves] using flat
    intro ps free perm
    have ne : ps ≠ [] := by intro p; have := perm.length_eq; simp [p] at this
    obtain ⟨s,p,le⟩ := realize_code w ps free ne
    obtain ⟨y,lifted,_,c⟩ := lift_tree w s
    have candidate : (leaves y).Perm (forest q) := by
      rw [labels, lifted]
      exact (p.trans perm).map _
    have bound := optimal y candidate
    apply le_trans _ le
    simpa [labels, Function.comp_def, cost, c] using bound

theorem sorted_spec (w : α → ℕ) (xs : List α) (h : xs.Pairwise (fun x y => w x ≤ w y)) :
    (sorted w xs).Ensures (2*(xs.length-1)) (Best w xs) :=
  ⟨(sorted_bound w xs).trans (by omega), sorted_best w xs h⟩

variable [LinearOrder α]

def order (w : α → ℕ) (xs : List α) :=
  (Ordering.mergeSort (xs.map (fun x => toLex (w x,x)))).map (List.map fun z => (ofLex z).2)

def encode (w : α → ℕ) (xs : List α) :=
  (order w xs).bind (sorted w)

theorem order_spec (w : α → ℕ) (xs : List α) :
    let l := (order w xs).value
    l.Perm xs ∧ l.Pairwise (fun x y => w x ≤ w y) := by
  let keys := xs.map fun x => toLex (w x,x)
  obtain ⟨perm, ordered⟩ := (Ordering.mergeSort_spec keys).2
  have weight (a) (h : a ∈ (Ordering.mergeSort keys).value) : w (ofLex a).2 = (ofLex a).1 := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (perm.subset h)
    rfl
  simp only [order, Measured.map]
  constructor
  · simpa [keys, Function.comp_def] using perm.map (fun z => (ofLex z).2)
  apply List.pairwise_map.mpr
  apply ordered.imp_of_mem
  intro a b ha hb le
  rw [weight a ha, weight b hb]
  exact Prod.Lex.monotone_fst _ _ le

omit [LinearOrder α] in
private theorem Best.perm {w : α → ℕ} {xs ys : List α} {z : Option (Tree α)}
    (h : Best w xs z) (p : xs.Perm ys) : Best w ys z := by
  refine ⟨h.1.trans ⟨fun e => (e ▸ p).symm.eq_nil, fun e => (e ▸ p).eq_nil⟩, ?_⟩
  intro t ht
  obtain ⟨free, labels, optimal⟩ := h.2 t ht
  exact ⟨free, labels.trans p, fun ps hf hp => optimal ps hf (hp.trans p.symm)⟩

theorem encode_bound (w : α → ℕ) (xs : List α) :
    let n := xs.length
    let d := Nat.clog 2 n
    (encode w xs).Ensures (n*d+1-2^d+(2*n-5)) (Best w xs) := by
  obtain ⟨p, h⟩ := order_spec w xs
  have charge := sorted_bound w (order w xs).value
  rw [p.length_eq] at charge
  have merge := Ordering.mergeSort_comparisons (xs.map fun x => toLex (w x,x))
  rw [List.length_map] at merge
  refine ⟨?_, (sorted_best w _ h).perm p⟩
  change (order w xs).cost + (sorted w (order w xs).value).cost ≤ _
  have cap : (order w xs).cost ≤ xs.length * Nat.clog 2 xs.length + 1 - 2^Nat.clog 2 xs.length :=
    Nat.le_sub_of_add_le merge
  exact Nat.add_le_add cap charge

theorem encode_spec (w : α → ℕ) (xs : List α) :
    let n := xs.length
    let d := Nat.clog 2 n
    (encode w xs).Ensures (n*d+1-2^d+2*(n-1)) (Best w xs) := by
  obtain ⟨bound, best⟩ := encode_bound w xs
  exact ⟨bound.trans (by omega), best⟩

theorem agrees (w : α → ℕ) (x : α) (xs : List α) :
    ∃ t, (encode w (x::xs)).value = some t ∧
      cost w t = cost w (huffman w x xs).value := by
  obtain ⟨nil, best⟩ := (encode_spec w (x::xs)).2
  cases e : (encode w (x::xs)).value with
  | none => exact (List.cons_ne_nil _ _ (nil.mp e)).elim
  | some t =>
    obtain ⟨_, perm, opt⟩ := best _ e
    obtain ⟨_, _, scan⟩ := huffman_spec w x xs
    obtain ⟨free, labels, _⟩ := huffman_prefix_optimal w x xs
    exact ⟨t, rfl, Nat.le_antisymm
      ((opt _ free labels).trans_eq (paths_spec w _).2.1) (scan t perm)⟩

end AlgorithmAnalysis.Huffman.TwoQueue
