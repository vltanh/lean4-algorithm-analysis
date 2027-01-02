module
public import AlgorithmAnalysis.Advanced.VirtualTree

/-!
# Parent pointers in a virtual tree

A stack retains the ancestors of the latest vertex. At the next
entry, discard consecutive tops whose subtrees have ended and
use the surviving top as the parent.
-/
@[expose] public section
namespace AlgorithmAnalysis.VirtualTree
open Lifting Measured
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z : Fin n} {a : Times n}
abbrev Keys (n : ℕ) := List (Fin n)

def trim (a : Times n) (x : Fin n) : Keys n → Measured Test (Keys n)
  | [] => .pure []
  | y::ys => (tick Test (decide (a.enter x < a.leave y))).bind fun ok =>
      if ok then .pure (y::ys) else trim a x ys

def Stack (p : Row n) (a : Times n) (keys pending st : Keys n) :=
  st.Pairwise (ancestor p) ∧ st ⊆ keys ∧
  (∀ u ∈ st, ∀ v ∈ pending, a.enter u < a.enter v) ∧
  (∀ v ∈ pending, ∀ u ∈ keys, ancestor p v u → a.enter u < a.enter v → u ∈ st ∨ u ∈ pending)

def Parent (p : Row n) (keys : Keys n) (v : Fin n) (result : Option (Fin n)) :=
  (∀ u, result = some u → u ∈ keys ∧ ancestor p v u ∧ u ≠ v) ∧
  (∀ w ∈ keys, ancestor p v w → w ≠ v → ∃ u, result = some u ∧ ancestor p u w)

theorem trim_spec (t : Tour p a) {st : Keys n} (s : st.Pairwise (ancestor p))
    (lower : ∀ y ∈ st, a.enter y ≤ a.enter x) :
    let z := trim a x st
    z.value.Pairwise (ancestor p) ∧
      (∀ y, y ∈ z.value ↔ y ∈ st ∧ ancestor p x y) ∧
      z.cost + z.value.length ≤ st.length + 1 := by
  induction st with
  | nil => simp [trim,Measured.pure]
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp s
    simp only [trim,tick,Measured.bind,decide_eq_true_eq]
    by_cases ok : a.enter x < a.leave y <;> simp only [ok,↓reduceIte]
    · have parent := (t.contains _ _).mpr ⟨lower y List.mem_cons_self,ok⟩
      refine ⟨s,fun u => ⟨fun m => ⟨m,?_⟩,And.left⟩,by simp [Measured.pure,Nat.add_comm]⟩
      rcases List.mem_cons.mp m with rfl|q
      · exact parent
      · exact parent.trans (head _ q)
    · have no := ok
      obtain ⟨chain,owns,c⟩ := ih tail (fun _ m => lower _ (List.mem_cons_of_mem _ m))
      refine ⟨chain,fun u => ?_,by rw [List.length_cons]; omega⟩
      rw [owns,List.mem_cons]
      refine ⟨fun ⟨m,v⟩ => ⟨Or.inr m,v⟩,?_⟩
      rintro ⟨rfl|m,v⟩
      · exact absurd ((t.contains _ _).mp v).2 no
      · exact ⟨m,v⟩

theorem Stack.push {keys xs st : Keys n} (h : Rooted p d r) (t : Tour p a)
    (s : Stack p a keys (x::xs) st) (order : Sorted a (x::xs)) (sub : x::xs ⊆ keys) :
    let rest := (trim a x st).value
    Parent p keys x rest.head? ∧ Stack p a keys xs (x::rest) := by
  obtain ⟨chain,valid,low,seen⟩ := s
  obtain ⟨sorted,_⟩ := List.pairwise_cons.mp order
  obtain ⟨ch,mem,_⟩ := trim_spec (x:=x) t chain
    (fun u m => (low _ m x List.mem_cons_self).le)
  let rest := (trim a x st).value
  have rest_lower : ∀ u ∈ rest, a.enter u < a.enter x :=
    fun u m => low u ((mem _).mp m).1 _ List.mem_cons_self
  have all {w} (m : w ∈ keys) (v : ancestor p x w) (ne : w ≠ x) : w ∈ rest := by
    have small := lt_of_le_of_ne (t.monotone v) (fun e => ne (t.inj h e))
    rcases seen _ List.mem_cons_self _ m v small with wst|later
    · exact (mem _).mpr ⟨wst,v⟩
    · exact absurd (List.mem_cons.mp later) (not_or.mpr ⟨ne,fun l => (sorted w l).not_ge small.le⟩)
  constructor
  · refine ⟨fun u e => ?_,fun w m v ne => ?_⟩
    · have r : u ∈ rest := List.mem_of_mem_head? (by rw [show rest.head? = _ from e]; simp)
      have pair := (mem _).mp r
      exact ⟨valid pair.1,pair.2,fun eq => (rest_lower u r).ne (congrArg _ eq)⟩
    · have m' := all m v ne
      change rest.Pairwise (ancestor p) at ch
      change ∃ u, rest.head? = some u ∧ ancestor p u w
      cases e : rest <;> rw [e] at m' ch
      · contradiction
      · rename_i u us
        refine ⟨u,rfl,?_⟩
        rcases List.mem_cons.mp m' with rfl|wus
        · exact ⟨0,rfl⟩
        · exact (List.pairwise_cons.mp ch).1 _ wus
  · refine ⟨List.pairwise_cons.mpr ⟨fun _ m => ((mem _).mp m).2,ch⟩,
      List.cons_subset.mpr ⟨sub List.mem_cons_self,fun _ m => valid ((mem _).mp m).1⟩,?_,?_⟩
    · intro u m v l
      rcases List.mem_cons.mp m with rfl|m
      · exact sorted _ l
      · exact low _ ((mem _).mp m).1 _ (List.mem_cons_of_mem _ l)
    · intro v l u m an lt
      rcases seen _ (List.mem_cons_of_mem _ l) _ m an lt with wst|pending
      · have e := low u wst x List.mem_cons_self
        exact Or.inl (List.mem_cons_of_mem _ ((mem _).mpr
          ⟨wst,t.between an e.le (sorted v l).le⟩))
      · rcases List.mem_cons.mp pending with rfl|u'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr u'

abbrev Links (n : ℕ) := List (Fin n × Option (Fin n))

def parents (a : Times n) : Keys n → Keys n → Measured Test (Links n)
  | [],_ => .pure []
  | x::xs,st => (trim a x st).bind fun rest =>
    (parents a xs (x::rest)).map ((x,rest.head?)::·)

theorem parents_spec (h : Rooted p d r) (t : Tour p a) {keys xs st : Keys n}
    (s : Stack p a keys xs st) (sorted : Sorted a xs) (sub : xs ⊆ keys) :
    let z := parents a xs st
    z.value.map Prod.fst = xs ∧
    (∀ v u, (v,u) ∈ z.value → Parent p keys v u) ∧ z.cost ≤ st.length + 2*xs.length := by
  induction xs generalizing st with
  | nil => simp [parents,Measured.pure]
  | cons x xs ih =>
    obtain ⟨par,z⟩ := s.push h t sorted sub
    have c := (trim_spec (x:=x) t s.1 (fun _ m => (s.2.2.1 _ m _ List.mem_cons_self).le)).2.2
    obtain ⟨e,ok,b⟩ := ih z (List.pairwise_cons.mp sorted).2
      (fun _ m => sub (List.mem_cons_of_mem _ m))
    simp only [parents,Measured.bind,Measured.map,List.map_cons,List.length_cons,e,
      List.mem_cons,Prod.mk.injEq] at b ⊢
    refine ⟨trivial,?_,by omega⟩
    rintro v u (⟨rfl,rfl⟩|m)
    · exact par
    · exact ok _ _ m

/-- Use a cached binary lifting table and the inverse preorder. -/
def solve (p : Row n) (d : Fin n → ℕ) (rows : List (Row n)) (a : Times n)
    (order : ℕ → Fin n) (xs : Keys n) : Measured Test (Links n) :=
  ((keyOrder a order xs).reprice Test 1).bind fun ks =>
  (augment p d rows ks).bind fun ys =>
  ((keyOrder a order ys).reprice Test 1).bind fun vs => parents a vs []

theorem solve_spec (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ x, order (a.enter x) = x) (xs : Keys n) :
    let k := (keyOrder a order xs).value.length
    let m := k + (k-1)
    let z := solve p d (build p (Nat.clog 2 n)).value a order xs
    let vs := z.value.map Prod.fst
    k ≤ xs.length ∧ z.value.length ≤ m ∧ Sorted a vs ∧
    (∀ v, v ∈ vs ↔ Span p xs v) ∧ (∀ v u, (v,u) ∈ z.value → Parent p vs v u) ∧
    z.cost ≤ Frequency.sortBudget xs.length + (xs.length-1) + (k-1)*(3*Nat.clog 2 n+1) +
      Frequency.sortBudget m + (m-1) + 2*m := by
  obtain ⟨o,all,len,c⟩ := keyOrder_spec a order inv xs
  obtain ⟨sp,m,c'⟩ := augment_spec h t _ o
  obtain ⟨s,own,b,c''⟩ := keyOrder_spec a order inv
    (augment p d (build p (Nat.clog 2 n)).value (keyOrder a order xs).value).value
  have empty (vs : Keys n) : Stack p a vs vs [] := by
    simp [Stack]
    exact fun _ _ _ u _ _ => u
  obtain ⟨eq,pa,w⟩ := parents_spec h t (empty _) s (List.Subset.refl _)
  have num := congrArg List.length eq
  rw [List.length_map] at num
  rw [m] at b c''
  simp only [solve,Measured.reprice,Measured.bind,one_mul,eq,num]
  refine ⟨len,b,s,fun v => ?_,pa,?_⟩
  · simp only [own,sp,Span,all]
  · simp only [List.length_nil] at w
    omega

end AlgorithmAnalysis.VirtualTree
