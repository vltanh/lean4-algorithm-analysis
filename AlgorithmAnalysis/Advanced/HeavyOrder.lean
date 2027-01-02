module
public import AlgorithmAnalysis.Advanced.Preorder

/-!
# Largest-child preorder

Take subtree sizes from preorder intervals, move a largest child to
the front of each row and traverse the reordered adjacency lists.
The largest child receives the position immediately after its parent.
-/
@[expose] public section
namespace AlgorithmAnalysis.HeavyOrder
open Lifting SubtreeIndex Measured Finset
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z : Fin n} {a : Times n}

def width (a : Times n) (x : Fin n) := a.leave x - a.enter x

theorem placed (h : Rooted p d r) (t : Tour p a) (i : ℕ) (b : i < n) :
    ∃ x, a.enter x = i := by
  let f := fun x => (⟨a.enter x,t.lt x⟩ : Fin n)
  have inj : Function.Injective f := fun _ _ eq => t.inj h (congrArg Fin.val eq)
  obtain ⟨x,e⟩ := Finite.surjective_of_injective inj ⟨i,b⟩
  exact ⟨x,congrArg Fin.val e⟩

theorem nested (h : Rooted p d r) (t : Tour p a) (m : ancestor p y x) :
    a.leave y ≤ a.leave x := by
  by_contra! no
  obtain ⟨w,e⟩ := placed h t _ (no.trans_le (t.bound y))
  have wy : ancestor p w y := (t.contains _ _).mpr
    ⟨by rw [e]; exact ((t.contains _ _).mp m).2.le,by rw [e]; exact no⟩
  exact ((t.contains _ _).mp (wy.trans m)).2.ne e

theorem adjacent (h : Rooted p d r) (t : Tour p a) (m : x ≠ r) :
    a.enter (p x) < a.enter x ∧ width a x < width a (p x) := by
  have step := (h.parent_iff (x:=x) (y:=p x)).mp ⟨m,⟨0,rfl⟩⟩
  have e := lt_of_le_of_ne (t.monotone step.1) (fun eq => step.2 (t.inj h eq.symm))
  have := nested h t step.1
  exact ⟨e,by unfold width; have := t.inside x; omega⟩

theorem room (h : Rooted p d r) (t : Tour p a)
    (mx : x ≠ r) (my : y ≠ r) (parent : p x = p y) (ne : x ≠ y) :
    1 + width a x + width a y ≤ width a (p x) := by
  have siblings : d x = d y := by
    have eq := congrArg d parent
    rw [h.step,h.step] at eq
    have := (h.zero x).not.mpr mx
    have := (h.zero y).not.mpr my
    omega
  have apart {u v} (neq : u ≠ v) (same : d u = d v) (le : a.enter u ≤ a.enter v) :
      a.leave u ≤ a.enter v := by
    by_contra! no
    have m := (h.ancestor_depth ((t.contains u v).mpr ⟨le,no⟩)).2
    rw [same,Nat.sub_self,Function.iterate_zero_apply] at m
    exact neq m.symm
  have x0 := (adjacent h t mx).1
  have y0 := (adjacent h t my).1
  have x1 := nested h t (show ancestor p x (p x) from ⟨1,rfl⟩)
  have y1 := nested h t (show ancestor p y (p y) from ⟨1,rfl⟩)
  rw [← parent] at y0 y1
  have := t.inside x
  have := t.inside y
  unfold width
  rcases le_total (a.enter x) (a.enter y) with e|e
  · have := apart ne siblings e; omega
  · have := apart ne.symm siblings.symm e; omega

def promote (a : Times n) : List (Fin n) → Measured Cell (List (Fin n))
  | [] => .pure []
  | x::xs => (promote a xs).bind fun ys =>
    match ys with
    | [] => .pure [x]
    | y::zs => tick Cell (if width a x < width a y then y::x::zs else x::y::zs)

theorem promote_spec (a : Times n) (xs : List (Fin n)) :
    let z := promote a xs
    z.value.Perm xs ∧ z.cost = xs.length-1 ∧
    ∀ y, z.value.head? = some y → ∀ x ∈ xs, width a x ≤ width a y := by
  induction xs with
  | nil => simp [promote,Measured.pure]
  | cons x xs ih =>
    obtain ⟨q,c,b⟩ := ih
    simp only [promote,Measured.bind,c,List.length_cons,Nat.add_sub_cancel]
    cases eq : (promote a xs).value with
    | nil =>
      rw [eq] at q
      have z := q.symm.eq_nil
      subst xs
      simp [Measured.pure]
    | cons y ys =>
      rw [eq] at q
      have l := q.length_eq
      have top := b y (by rw [eq]; rfl)
      simp only [tick]
      by_cases h : width a x < width a y
      · rw [ite_eq_left h]
        refine ⟨(List.Perm.swap _ _ _).trans (q.cons _),by simp at l; omega,?_⟩
        intro z m u h
        obtain rfl := Option.some.inj m
        rcases List.mem_cons.mp h with rfl|e
        · exact le_of_lt (by assumption)
        · exact top _ e
      · rw [ite_eq_right h]
        refine ⟨q.cons _,by simp at l; omega,?_⟩
        intro z m u e
        obtain rfl := Option.some.inj m
        rcases List.mem_cons.mp e with rfl|e
        · exact le_rfl
        · exact (top _ e).trans (le_of_not_gt h)

abbrev Rows (n : ℕ) := Fin n → List (Fin n)

def RowsOf (p : Row n) (r : Fin n) (row : Rows n) :=
  (∀ x y, y ∈ row x ↔ p y = x ∧ y ≠ r) ∧ ∀ x, (row x).Nodup

variable {row : Rows n}

theorem RowsOf.total (ok : RowsOf p r row) : ∑ v, (row v).length = n-1 := by
  have count (v : Fin n) : (row v).length =
      ∑ x, if x ≠ r then (if p x = v then 1 else 0 : ℕ) else 0 := by
    have eq : (row v).toFinset = univ.filter fun x => p x = v ∧ x ≠ r := by
      ext x; simp [ok.1]
    rw [← List.toFinset_card_of_nodup (ok.2 v),eq]
    have e := sum_boole (R:=ℕ) (fun x : Fin n => p x = v ∧ x ≠ r) univ
    rw [Nat.cast_id] at e
    rw [← e]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  simp only [count]
  rw [sum_comm]
  have eq (x : Fin n) : ∑ v, (if x ≠ r then (if p x = v then 1 else 0 : ℕ) else 0) =
      if x ≠ r then 1 else 0 := by
    by_cases h : x = r <;> simp [h]
  simp only [eq,sum_boole,filter_ne',card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_id]

def heavyRows (a : Times n) (row : Rows n) := tabulate fun x => promote a (row x)

theorem heavyRows_spec (a : Times n) (ok : RowsOf p r row) :
    let z := heavyRows a row
    RowsOf p r z.value ∧ z.cost = ∑ x, ((row x).length-1) ∧ z.cost ≤ n-1 ∧
    ∀ x y, (z.value x).head? = some y → ∀ u ∈ z.value x, width a u ≤ width a y := by
  have c (x : Fin n) := promote_spec a (row x)
  simp only [heavyRows,tabulate_value,tabulate_cost,fun x => (c x).2.1]
  refine ⟨⟨fun x y => (c x).1.mem_iff.trans (ok.1 x y),fun x =>
    (c x).1.symm.nodup (ok.2 x)⟩,trivial,?_,fun x y e u m =>
    (c x).2.2 y e u ((c x).1.subset m)⟩
  exact (sum_le_sum (fun x _ => Nat.sub_le (row x).length 1)).trans ok.total.le

theorem first {t i xs es} (s : Layout row xs t i es) {e : Entry (Fin n)} (u : e ∈ es)
    (front : (row e.key).head? = some y) :
    ∃ f ∈ es, f.key = y ∧ f.lo = e.lo + 1 := by
  induction s with
  | nil => contradiction
  | cons a b hl hr =>
    rcases List.mem_cons.mp u with rfl|u
    · obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp front
      dsimp only at eq
      rw [eq] at a
      cases a
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self),rfl,rfl⟩
    · rcases List.mem_append.mp u with v|v
      · obtain ⟨f,m,q⟩ := hl v
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ m),q⟩
      · obtain ⟨f,m,q⟩ := hr v
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ m),q⟩

end AlgorithmAnalysis.HeavyOrder
