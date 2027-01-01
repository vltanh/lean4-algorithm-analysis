module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Log

/-! Bipartite matching by cross comparisons alone. A pivot nut is
compared to every bolt. The unique equal bolt is compared to every
other nut. Partition predicates share each three-way comparison. -/

@[expose] public section
namespace AlgorithmAnalysis.NutsBolts
open Finset PivotMean
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (cmp : A → B → Ordering)

def nuts (s : Finset A) (x : A) (y : B) (o : Ordering) :=
  (s.erase x).filter fun a => cmp a y = o
def bolts (t : Finset B) (x : A) (o : Ordering) :=
  t.filter fun b => cmp x b = o

/-- All pivot choices are permitted. The only tests of sizes are the
three-way comparisons with an object of the opposite type. -/
inductive Match : Finset A → Finset B → Finset (A × B) → Prop
  | done : Match ∅ ∅ ∅
  | step {s t x y l r} (pivot : x ∈ s) (mate : bolts cmp t x .eq = {y})
      (left : Match (nuts cmp s x y .lt) (bolts cmp t x .gt) l)
      (right : Match (nuts cmp s x y .gt) (bolts cmp t x .lt) r) :
      Match s t (insert (x,y) (l ∪ r))

variable (e : A ≃ B) (key : A → ℕ)
def Consistent := Function.Injective key ∧ ∀ x y, cmp x (e y) =
  if key x < key y then .lt else if key y < key x then .gt else .eq

def pairs (s : Finset A) := s.image fun x => (x,e x)
def below (s : Finset A) (x : A) := s.filter fun y => key y < key x
def above (s : Finset A) (x : A) := s.filter fun y => key x < key y

omit [DecidableEq B] in
theorem split {s : Finset A} {x : A} (h : Consistent cmp e key) (hx : x ∈ s) :
    bolts cmp (s.map e.toEmbedding) x .eq = {e x} ∧
    nuts cmp s x (e x) .lt = below key s x ∧
    nuts cmp s x (e x) .gt = above key s x ∧
    bolts cmp (s.map e.toEmbedding) x .gt = (below key s x).map e.toEmbedding ∧
    bolts cmp (s.map e.toEmbedding) x .lt = (above key s x).map e.toEmbedding := by
  obtain ⟨inj,test⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    simp [bolts,test]
    unfold Function.Injective at inj
    split_ifs <;> grind
  · ext y; simp [nuts,below,test]; split_ifs <;> grind
  · ext y; simp [nuts,above,test]; split_ifs <;> grind
  · ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    simp [bolts,below,test]
    split_ifs <;> grind
  · ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    simp [bolts,above,test]
    split_ifs <;> grind

omit [DecidableEq B] in
theorem sizes {s : Finset A} {x : A} (inj : Function.Injective key) (hx : x ∈ s) :
    (below key s x).card + (above key s x).card + 1 = s.card := by
  have dis : Disjoint (below key s x) (above key s x) := by
    rw [disjoint_left]; simp [below,above]; grind
  have union : below key s x ∪ above key s x = s.erase x := by
    ext y
    simp [below,above]
    unfold Function.Injective at inj
    grind
  rw [← card_union_of_disjoint dis,union,card_erase_add_one hx]

theorem combine {s : Finset A} {x : A} (inj : Function.Injective key) (hx : x ∈ s) :
    insert (x,e x) (pairs e (below key s x) ∪ pairs e (above key s x)) = pairs e s := by
  ext ⟨a,b⟩
  simp [pairs,below,above]
  unfold Function.Injective at inj
  grind

theorem exists_matching (h : Consistent cmp e key) (s : Finset A) :
    Match cmp s (s.map e.toEmbedding) (pairs e s) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simpa [pairs] using (Match.done (cmp := cmp))
  obtain ⟨mate,l,r,a,b⟩ := split cmp e key h hx
  have sz := sizes key h.1 hx
  rw [← combine e key h.1 hx]
  refine Match.step hx mate ?_ ?_
  · rw [l,a]; exact exists_matching h _
  · rw [r,b]; exact exists_matching h _
termination_by s.card
decreasing_by all_goals omega

theorem correct (h : Consistent cmp e key) {s : Finset A} {t : Finset B}
    {m : Finset (A × B)} (run : Match cmp s t m) (valid : t = s.map e.toEmbedding) :
    m = pairs e s := by
  induction run with
  | done => simp [pairs]
  | @step s t x y l r hx mate left right ihl ihr =>
    subst t
    obtain ⟨q,a,b,u,v⟩ := split cmp e key h hx
    rw [q,singleton_inj] at mate
    subst y
    rw [a,u] at ihl
    rw [b,v] at ihr
    rw [ihl rfl,ihr rfl]
    exact combine e key h.1 hx


omit [DecidableEq A] [DecidableEq B] in
theorem rank_lt {s : Finset A} {x y : A} (hy : y ∈ s) (xy : key y < key x) :
    (below key s y).card < (below key s x).card := by
  refine card_lt_card ⟨fun a ha => ?_,fun bad => ?_⟩
  · obtain ⟨m,n⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨m,n.trans xy⟩
  · have := (mem_filter.mp (bad (mem_filter.mpr ⟨hy,xy⟩))).2
    exact lt_irrefl _ this

omit [DecidableEq B] in
theorem ranks (inj : Function.Injective key) (s : Finset A) (n : ℕ) (eq : s.card = n+1) :
    ∃ r : ↥s ≃ Fin (n+1), ∀ x : s, (r x).val = (below key s x).card ∧
      (r x).rev.val = (above key s x).card := by
  let f : ↥s → Fin (n+1) := fun x =>
    ⟨(below key s x).card,by have := sizes key inj x.property; omega⟩
  have one : Function.Injective f := by
    intro a b e
    have g := congrArg Fin.val e
    change (below key s a).card = (below key s b).card at g
    apply Subtype.ext
    apply inj
    rcases lt_trichotomy (key a) (key b) with h|h|h
    · exact ((rank_lt key a.property h).ne g).elim
    · exact h
    · exact ((rank_lt key b.property h).ne g.symm).elim
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨one,by simp [eq]⟩)
  refine ⟨r, fun x => ⟨rfl,?_⟩⟩
  have a : (r x).val = (below key s x).card := rfl
  have := sizes key inj x.property
  simp only [Fin.val_rev]
  omega

def expected : ℕ → Finset A → ℚ
  | 0,_ => 0
  | k+1,s => (∑ x ∈ s, ((s.card : ℚ) + (s.erase x).card +
      expected k (below key s x) + expected k (above key s x))) / s.card

omit [DecidableEq B] in
theorem identity (inj : Function.Injective key) (fuel : ℕ) (s : Finset A)
    (h : s.card ≤ fuel) :
    expected key fuel s = 2*mean fuel s.card + s.card := by
  induction fuel generalizing s with
  | zero => simp [expected,mean,show s.card = 0 by omega]
  | succ k ih =>
    cases eq : s.card with
    | zero => simp [expected,eq,mean]
    | succ n =>
      obtain ⟨r,hr⟩ := ranks key inj s n eq
      let g := fun i : Fin (n+1) => (n : ℚ) + mean k i.val + mean k i.rev.val
      rw [expected,← sum_coe_sort,eq,mean]
      have e : ∑ x : s, (((n+1:ℕ):ℚ) + (s.erase x.val).card +
          expected key k (below key s x) + expected key k (above key s x)) =
          ∑ i : Fin (n+1), (2*g i + ((n:ℚ)+1)) := by
        refine Fintype.sum_equiv r _ _ fun x => ?_
        obtain ⟨l,b⟩ := hr x
        have sz := sizes key inj x.property
        have erase : (s.erase x.val).card = n := by
          have := card_erase_add_one x.property
          omega
        unfold g
        rw [ih _ (by omega),ih _ (by omega),l,b,erase]
        rw [eq] at sz
        have z : ((below key s x).card:ℚ) + (above key s x).card = n := by
          exact_mod_cast (show (below key s x).card + (above key s x).card = n by omega)
        push_cast
        linarith
      rw [e,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold g
      push_cast
      field_simp

omit [DecidableEq B] in
theorem exact (inj : Function.Injective key) (fuel : ℕ) (s : Finset A)
    (h : s.card ≤ fuel) :
    expected key fuel s = 4*((s.card:ℚ)+1)*harmonic s.card - 7*s.card := by
  rw [identity key inj fuel s h,PivotMean.exact fuel s.card h,formula]
  ring


theorem tail_bound (a b : ℕ) :
    (harmonic (a+b) - harmonic a) * ((a:ℚ)+1) ≤ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,harmonic]
    have h : (1:ℚ)/((a+b:ℕ)+1:ℚ) * ((a:ℚ)+1) ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      push_cast
      linarith [(Nat.cast_nonneg (α := ℚ) b)]
    push_cast at *
    linarith

theorem harmonic_bound (n : ℕ) : harmonic n ≤ Nat.log 2 n + (1:ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 2
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> norm_num [harmonic]
    have h := ih (n/2) (by omega)
    have pos := Nat.le_log_of_pow_le (b := 2) (x := 1) (y := n) (by decide)
      (by simp; omega)
    rw [Nat.log_div_base,Nat.cast_sub pos] at h
    have a := tail_bound (n/2) (n-n/2)
    rw [Nat.add_sub_of_le (by omega)] at a
    have b : ((n-n/2:ℕ):ℚ) ≤ (↑(n/2:ℕ):ℚ)+1 := by
      exact_mod_cast (show n-n/2 ≤ n/2+1 by omega)
    have c : harmonic n - harmonic (n/2) ≤ 1 := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < (↑(n/2:ℕ):ℚ)+1)
      linarith
    norm_num at h
    linarith

omit [DecidableEq B] in
theorem logarithmic (inj : Function.Injective key) (s : Finset A) :
    expected key s.card s ≤ 4*((s.card:ℚ)+1)*(Nat.log 2 s.card + (1:ℚ)) - 7*s.card := by
  rw [exact key inj _ _ le_rfl]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (harmonic_bound s.card) (by positivity)) le_rfl

end AlgorithmAnalysis.NutsBolts
