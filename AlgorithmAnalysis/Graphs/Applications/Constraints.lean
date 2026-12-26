module
public import AlgorithmAnalysis.Core.Constraints
public import AlgorithmAnalysis.Graphs.Applications.Coloring
public import AlgorithmAnalysis.Core.Parametric
public import AlgorithmAnalysis.Graphs.Matching.Greedy

/-!
# Exact graph optimization by finite domain search

Coloring and clique use the loopless undirected support of a Boolean
matrix. Embeddings use the supplied directed adjacency including loops.
The test unit is one attempted assignment or one final check. List
lookups and the work inside a constraint test are unpriced.
-/

@[expose] public section
namespace AlgorithmAnalysis
open Assign Matching Coloring Boundary

variable {n m : ℕ}

namespace Coloring

def Proper (g : Graph n) (f : Fin n → Fin m) :=
  ∀ x y, y ∈ neighbors g x → f x ≠ f y

def Allows (g : Graph n) (m : ℕ) := ∃ f : Fin n → Fin m, Proper g f

def constraint (g : Graph n) (m : ℕ) : Binary.Test n m :=
  fun x c y d => decide (y ∈ neighbors g x → c ≠ d)

def color (g : Graph n) (m : ℕ) := Binary.solve (constraint g m)

theorem color_spec (g : Graph n) (m : ℕ) :
    (color g m).Ensures (budget m n) fun o =>
      (∀ f, o = some f → Proper g f) ∧ (o = none ↔ ¬Allows g m) := by
  have eq (f) : Binary.Satisfies (constraint g m) f ↔ Proper g f := by
    exact forall_congr' fun _ => forall_congr' fun _ => decide_eq_true_iff
  have h := Binary.solve_spec (constraint g m)
  simp_rw [eq] at h
  exact h

theorem allows_mono (g : Graph n) (i j : ℕ) (le : i ≤ j) : Allows g i → Allows g j := by
  rintro ⟨f,h⟩
  exact ⟨fun x => (f x).castLE le,
    fun x y e same => h x y e (Fin.ext (congrArg (Fin.val (n := j)) same))⟩

theorem allows_n (g : Graph n) : Allows g n :=
  ⟨id,fun _ _ h => (Finset.mem_filter.mp h).2.1⟩

def feasible (g : Graph n) (i : ℕ) := (color g i).map Option.isSome
def chromatic (g : Graph n) := priced (feasible g) 0 n

theorem chromatic_spec (g : Graph n) :
    let z := chromatic g
    (∀ i, Allows g i ↔ z.value ≤ i) ∧ z.cost .calls ≤ Nat.clog 2 (n+1) ∧
      z.cost .work ≤ z.cost .calls * budget n n := by
  have ok (i) : (feasible g i).value = true ↔ Allows g i := by
    simp only [feasible,Measured.map,Option.isSome_iff_ne_none,ne_eq,(color_spec g i).2.2,not_not]
  apply minimum _ (Allows g) ok (allows_mono g) n _ (allows_n g)
  intro i hi
  refine (color_spec g i).1.trans ?_
  exact budget_mono hi.le n

end Coloring

namespace Clique
open Finset

def Valid (g : Graph n) (f : Fin m → Fin n) :=
  ∀ i j, i ≠ j → f j ∈ neighbors g (f i)

def Has (g : Graph n) (m : ℕ) := ∃ f : Fin m → Fin n, Valid g f

def constraint (g : Graph n) (m : ℕ) : Binary.Test m n :=
  fun i x j y => decide (i ≠ j → y ∈ neighbors g x)

def find (g : Graph n) (m : ℕ) := Binary.solve (constraint g m)

theorem find_spec (g : Graph n) (m : ℕ) :
    (find g m).Ensures (budget n m) fun o =>
      (∀ f, o = some f → Valid g f) ∧ (o = none ↔ ¬Has g m) := by
  have eq (f) : Binary.Satisfies (constraint g m) f ↔ Valid g f := by
    exact forall_congr' fun _ => forall_congr' fun _ => decide_eq_true_iff
  have h := Binary.solve_spec (constraint g m)
  simp_rw [eq] at h
  exact h

theorem injective {g : Graph n} {f : Fin m → Fin n} (h : Valid g f) :
    Function.Injective f :=
  fun i j e => by_contra fun ne => (mem_filter.mp (h i j ne)).2.1 e

theorem has_iff (g : Graph n) (m : ℕ) :
    Has g m ↔ ∃ s : SetV n, s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → y ∈ neighbors g x := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨univ.image f,by rw [card_image_of_injective _ (injective h)]; simp,?_⟩
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact h i j (fun e => ne (congrArg f e))
  · rintro ⟨s,size,h⟩
    let f := (s.equivFinOfCardEq size).symm
    exact ⟨fun i => f i,fun i j ne =>
      h _ (f i).2 _ (f j).2 (fun e => ne (f.injective (Subtype.ext e)))⟩

theorem has_mono (g : Graph n) (i j : ℕ) (le : i ≤ j) : Has g j → Has g i := by
  rintro ⟨f,h⟩
  exact ⟨fun x => f (x.castLE le),
    fun x y e => h _ _ (fun same => e (Fin.ext (congrArg (Fin.val (n := j)) same)))⟩

theorem impossible (g : Graph n) : ¬Has g (n+1) := by
  rintro ⟨f,h⟩
  simpa using Fintype.card_le_of_injective f (injective h)

def fails (g : Graph n) (i : ℕ) := (find g (i+1)).map Option.isNone
def number (g : Graph n) := priced (fails g) 0 n

theorem number_spec (g : Graph n) :
    let z := number g
    (∀ i, Has g i ↔ i ≤ z.value) ∧ z.cost .calls ≤ Nat.clog 2 (n+1) ∧
      z.cost .work ≤ z.cost .calls * budget n n := by
  have ok (i) : (fails g i).value = true ↔ ¬Has g (i+1) := by
    simp [fails,Measured.map,(find_spec g _).2.2]
  obtain ⟨eq,k,c⟩ := minimum (fails g) (fun i => ¬Has g (i+1)) ok
    (fun i j h no yes => no (has_mono _ _ _ (Nat.succ_le_succ h) yes))
    n (budget n n) (impossible g)
    (fun i hi => (find_spec _ _).1.trans (budget_length (by omega) hi))
  refine ⟨fun i => ?_,k,c⟩
  cases i with
  | zero => exact iff_of_true ⟨Fin.elim0,fun x => Fin.elim0 x⟩ (Nat.zero_le _)
  | succ i => exact (not_iff_not.mp ((eq i).trans (not_lt.symm)))

def complement (g : Graph n) : Graph n := fun x y => decide (y ∉ neighbors g x)

theorem complement_neighbors (g : Graph n) (x y : Fin n) :
    y ∈ neighbors (complement g) x ↔ x ≠ y ∧ y ∉ neighbors g x := by
  rw [neighbors,mem_filter]
  simp [complement, adjacent (g := g) (x := y) (y := x)]

def independence (g : Graph n) := number (complement g)
def vertexCover (g : Graph n) := (independence g).map (n - ·)

theorem independence_spec (g : Graph n) (m : ℕ) :
    m ≤ (independence g).value ↔
    ∃ s : SetV n, s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, y ∉ neighbors g x := by
  rw [independence,← (number_spec _).1,has_iff]
  simp_rw [complement_neighbors]
  refine exists_congr (fun s => and_congr_right fun _ => ?_)
  constructor
  · intro h x hx y hy
    by_cases e : x = y
    · subst y
      simp [neighbors]
    exact (h x hx y hy e).2
  · intro h x hx y hy ne
    exact ⟨ne,h x hx y hy⟩

theorem cover_iff (g : Graph n) (s : SetV n) :
    Cover g s ↔ ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, y ∉ neighbors g x := by
  simp only [mem_compl]
  constructor
  · intro h x hx y hy edge
    obtain ⟨ne,e | e⟩ := (mem_filter.mp edge).2
    · exact (h x y ne e).elim hx hy
    · exact (h y x ne.symm e).elim hy hx
  · intro h x y ne e
    exact or_iff_not_imp_left.mpr fun hx =>
      by_contra fun hy => h x hx y hy (mem_filter.mpr ⟨mem_univ _,ne,Or.inl e⟩)

theorem vertexCover_spec (g : Graph n) :
    let z := vertexCover g
    (∃ s, Cover g s ∧ s.card = z.value) ∧ (∀ s, Cover g s → z.value ≤ s.card) ∧
      z.cost .calls ≤ Nat.clog 2 (n+1) ∧ z.cost .work ≤ z.cost .calls * budget n n := by
  obtain ⟨s,size,h⟩ := (independence_spec g _).mp le_rfl
  refine ⟨⟨sᶜ,(cover_iff _ _).mpr (by simpa using h),?_⟩,?_,(number_spec (complement g)).2⟩
  · simp [card_compl,size,vertexCover,Joint.map]
  · intro u hu
    have le := (independence_spec g _).mpr ⟨uᶜ,rfl,(cover_iff _ _).mp hu⟩
    simp only [card_compl,Fintype.card_fin] at le
    change n - (independence g).value ≤ u.card
    omega

theorem greedy_bounds (g : Graph n) :
    (greedy g).1.card ≤ (vertexCover g).value ∧
      (vertexCover g).value ≤ (greedy g).2.card ∧
      (greedy g).2.card ≤ 2 * (vertexCover g).value := by
  obtain ⟨⟨s,u,e⟩,best,_⟩ := vertexCover_spec g
  have h := greedy_spec g
  rw [← e]
  exact ⟨u.bound h.1,e.le.trans (best _ h.2.2.1),h.2.2.2.2.2 _ u⟩

end Clique

namespace Embedding

def Matches (g : Graph n) (h : Graph m) (induced : Bool) (f : Fin n → Fin m) :=
  Function.Injective f ∧ ∀ i j, (g i j = true → h (f i) (f j) = true) ∧
    (induced = true → h (f i) (f j) = g i j)

def constraint (g : Graph n) (h : Graph m) (induced : Bool) : Binary.Test n m :=
  fun i x j y => decide ((x = y → i = j) ∧ (g i j = true → h x y = true) ∧
    (induced = true → h x y = g i j))

def embed (g : Graph n) (h : Graph m) (induced : Bool) :=
  Binary.solve (constraint g h induced)

theorem embed_spec (g : Graph n) (h : Graph m) (induced : Bool) :
    (embed g h induced).Ensures (budget m n) fun o =>
      (∀ f, o = some f → Matches g h induced f) ∧
      (o = none ↔ ¬∃ f, Matches g h induced f) := by
  have eq (f) : Binary.Satisfies (constraint g h induced) f ↔ Matches g h induced f := by
    constructor
    · intro ok
      exact ⟨fun i j => (of_decide_eq_true (ok i j)).1,
        fun i j => (of_decide_eq_true (ok i j)).2⟩
    · rintro ⟨inj,edges⟩ i j
      exact decide_eq_true ⟨fun e => inj e,edges i j⟩
  have ok := Binary.solve_spec (constraint g h induced)
  simp_rw [eq] at ok
  exact ok

def Iso (g h : Graph n) (f : Fin n → Fin n) :=
  Function.Bijective f ∧ ∀ i j, g i j = h (f i) (f j)

theorem isomorphism (g h : Graph n) :
    (embed g h true).Ensures (budget n n) fun o =>
      (∀ f, o = some f → Iso g h f) ∧ (o = none ↔ ¬∃ f, Iso g h f) := by
  have eq (f) : Matches g h true f ↔ Iso g h f :=
    ⟨fun p => ⟨Finite.injective_iff_bijective.mp p.1,fun i j => ((p.2 i j).2 rfl).symm⟩,
     fun p => ⟨p.1.1,fun i j => ⟨fun e => (p.2 i j).symm.trans e,fun _ => (p.2 i j).symm⟩⟩⟩
  have z := embed_spec g h true
  simp_rw [eq] at z
  exact z

end Embedding

namespace Queens

def Board (f : Fin n → Fin n) :=
  ∀ i j, i ≠ j → f i ≠ f j ∧ i.val + (f i).val ≠ j.val + (f j).val ∧
    i.val + (f j).val ≠ j.val + (f i).val

def constraint (n : ℕ) : Binary.Test n n :=
  fun i x j y => decide (i ≠ j → x ≠ y ∧ i.val + x.val ≠ j.val + y.val ∧
    i.val + y.val ≠ j.val + x.val)

def solve (n : ℕ) := Binary.solve (constraint n)

theorem solve_spec (n : ℕ) :
    (solve n).Ensures (budget n n) fun o =>
      (∀ f, o = some f → Board f) ∧ (o = none ↔ ¬∃ f : Fin n → Fin n, Board f) := by
  have eq (f) : Binary.Satisfies (constraint n) f ↔ Board f :=
    forall_congr' fun _ => forall_congr' fun _ => decide_eq_true_iff
  have z := Binary.solve_spec (constraint n)
  simp_rw [eq] at z
  exact z

end Queens
end AlgorithmAnalysis
