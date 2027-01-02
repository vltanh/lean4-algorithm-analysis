module
public import AlgorithmAnalysis.Advanced.Preorder
public import AlgorithmAnalysis.Sequences.Coordinates

/-!
# Virtual trees

Adjoin the lowest common ancestors of consecutive marked vertices in
preorder. The resulting set contains all pairwise common ancestors of
minimum height above their endpoints. After sorting by entry time, an
ancestor stack connects each vertex to its closest strict ancestor in
the set. Query preparation for binary lifting is shared across batches.
-/
@[expose] public section
namespace AlgorithmAnalysis.VirtualTree
open Lifting Measured
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z u v w : Fin n} {a : Times n}

def keyOrder (a : Times n) (order : ℕ → Fin n) (xs : List (Fin n)) :=
  (Coordinates.dictionary (xs.map a.enter)).map (List.map order)

def Sorted (a : Times n) (xs : List (Fin n)) :=
  xs.Pairwise fun x y => a.enter x < a.enter y

theorem keyOrder_spec (a : Times n) (order : ℕ → Fin n) (inv : ∀ x, order (a.enter x) = x)
    (xs : List (Fin n)) :
    let z := keyOrder a order xs
    Sorted a z.value ∧ (∀ x, x ∈ z.value ↔ x ∈ xs) ∧ z.value.length ≤ xs.length ∧
      z.cost ≤ Frequency.sortBudget xs.length + (xs.length-1) := by
  obtain ⟨o,b⟩ := Coordinates.dictionary_spec (xs.map a.enter)
  have rt (i : ℕ) (m : i ∈ (Coordinates.dictionary (xs.map a.enter)).value) :
      a.enter (order i) = i := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((o.owns i).mp m)
    rw [inv]
  simp only [keyOrder,Measured.map]
  refine ⟨List.pairwise_map.mpr (o.order.imp_of_mem ?_),fun x => ?_,?_,?_⟩
  · intro i j u v h
    rw [rt i u,rt j v]
    exact h
  · rw [List.mem_map]
    constructor
    · rintro ⟨i,m,rfl⟩
      obtain ⟨x,v,rfl⟩ := List.mem_map.mp ((o.owns i).mp m)
      rwa [inv]
    · exact fun m => ⟨_,(o.owns _).mpr (List.mem_map_of_mem m),inv x⟩
  · simpa using o.size
  · simpa using b

theorem consecutive (h : Rooted p d r) (t : Tour p a)
    (xy : a.enter x ≤ a.enter y) (yz : a.enter y ≤ a.enter z)
    (l : Lowest p x y u) (m : Lowest p y z v) (k : Lowest p x z w) : w = u ∨ w = v := by
  have yw := t.between k.2.1 ((t.monotone k.1).trans xy) yz
  rcases h.chain l.2.1 m.1 with uv|vu
  · exact .inr (h.antisymm (k.2.2 v (l.1.trans uv) m.2.1) (m.2.2 w yw k.2.1))
  · exact .inl (h.antisymm (k.2.2 u l.1 (m.2.1.trans vu)) (l.2.2 w k.1 yw))

def joins (p : Row n) (d : Fin n → ℕ) (rows : List (Row n)) :
    List (Fin n) → Measured Test (List (Fin n))
  | [] | [_] => .pure []
  | x::y::xs =>
    (lca p d rows x y).bind fun z => (joins p d rows (y::xs)).map (z::·)

def augment (p : Row n) (d : Fin n → ℕ) (rows : List (Row n)) (xs : List (Fin n)) :=
  (joins p d rows xs).map (xs ++ ·)

def Span (p : Row n) (xs : List (Fin n)) (w : Fin n) :=
  ∃ x ∈ xs, ∃ y ∈ xs, Lowest p x y w

private theorem single (p : Row n) (x : Fin n) : Lowest p x x x :=
  ⟨⟨0,rfl⟩,⟨0,rfl⟩,fun _ c _ => c⟩

private theorem reverse_lowest (l : Lowest p x y z) : Lowest p y x z :=
  ⟨l.2.1,l.1,fun _ u v => l.2.2 _ v u⟩

private theorem nearby (h : Rooted p d r) (t : Tour p a)
    {xs : List (Fin n)} (sorted : Sorted a (x::xs)) (m : y ∈ x::xs) (low : Lowest p x y w) :
    w ∈ (augment p d (Lifting.build p (Nat.clog 2 n)).value (x::xs)).value := by
  induction xs generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    obtain rfl := low.unique h (single p _)
    simp [augment,Measured.map]
  | cons z xs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain rfl := low.unique h (single p _)
      simp [augment,Measured.map]
    obtain ⟨s,q⟩ := List.pairwise_cons.mp sorted
    have zy : a.enter z ≤ a.enter y := by
      rcases List.mem_cons.mp m with rfl|v
      · exact le_rfl
      · exact ((List.pairwise_cons.mp q).1 _ v).le
    have left := (lca_clog h x z).2
    have right := (lca_clog h z y).2
    simp only [augment,joins,Measured.bind,Measured.map,List.mem_append,List.mem_cons]
    rcases consecutive h t (s z List.mem_cons_self).le zy left right low with eq|eq
    · exact .inr (.inl eq)
    · subst w
      have := ih q m right
      simp only [augment,Measured.map,List.mem_append,List.mem_cons] at this
      tauto

theorem augment_spec (h : Rooted p d r) (t : Tour p a) (xs : List (Fin n))
    (sorted : Sorted a xs) :
    let z := augment p d (Lifting.build p (Nat.clog 2 n)).value xs
    (∀ w, w ∈ z.value ↔ Span p xs w) ∧
    z.value.length = xs.length + (xs.length-1) ∧
    z.cost ≤ (xs.length-1) * (3*Nat.clog 2 n+1) := by
  match xs with
  | [] => simp [augment,joins,Measured.pure,Measured.map,Span]
  | [x] =>
    simp only [augment,joins,Measured.pure,Measured.map,List.append_nil,List.mem_singleton,
      Span,exists_eq_left,List.length_cons,List.length_nil,Nat.sub_self,zero_mul]
    exact ⟨fun w => ⟨fun e => e.symm ▸ single p x,fun l => l.unique h (single _ _)⟩,trivial,le_rfl⟩
  | x::y::xs =>
    obtain ⟨s,q⟩ := List.pairwise_cons.mp sorted
    obtain ⟨mem,len,c⟩ := augment_spec h t (y::xs) q
    have m := lca_clog h x y
    refine ⟨fun w => ?_,?_⟩
    · constructor
      · simp only [augment,joins,Measured.bind,Measured.map,List.mem_append,List.mem_cons]
        rintro (v|v)
        · rcases v with rfl|v
          · exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,single _ _⟩
          · have e : w ∈ y::xs := List.mem_cons.mpr v
            exact ⟨_,List.mem_cons_of_mem _ e,_,List.mem_cons_of_mem _ e,single _ _⟩
        · rcases v with rfl|v
          · exact ⟨_,List.mem_cons_self,_,by simp,m.2⟩
          · obtain ⟨u,a,z,b,l⟩ := (mem w).mp (List.mem_append_right _ v)
            exact ⟨_,List.mem_cons_of_mem _ a,_,List.mem_cons_of_mem _ b,l⟩
      · rintro ⟨u,hu,z,hz,l⟩
        rcases List.mem_cons.mp hu with rfl|tailu
        · exact nearby h t sorted hz l
        rcases List.mem_cons.mp hz with rfl|tailz
        · exact nearby h t sorted (List.mem_cons_of_mem _ tailu) (reverse_lowest l)
        have := (mem w).mpr ⟨_,tailu,_,tailz,l⟩
        simp only [augment,joins,Measured.bind,Measured.map,List.mem_append,List.mem_cons] at *
        tauto
    · have b := m.1
      simp only [augment,joins,Measured.bind,Measured.map,List.length_append,List.length_cons,
        Nat.add_sub_cancel,Nat.succ_mul xs.length] at len c ⊢
      omega
termination_by xs.length

end AlgorithmAnalysis.VirtualTree
