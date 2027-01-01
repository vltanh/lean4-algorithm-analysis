module
public import Mathlib.Order.PiLex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Randomized incremental optimization on affine slices. T holds forced
equalities and S the remaining inequalities. The base oracle sees only
the fixed domain and at most the ambient dimension many equalities. -/
namespace AlgorithmAnalysis.Incremental
noncomputable section
open Finset Module
variable {I E R : Type} [DecidableEq I] [AddCommGroup E] [Module ℝ E]
  [LinearOrder R]

structure Problem (I E R : Type) [AddCommGroup E] [Module ℝ E] [LinearOrder R] where
  box : Set E
  convex : Convex ℝ box
  L : I → E →ₗ[ℝ] ℝ
  b : I → ℝ
  cost : E → R
  better : ∀ y, Convex ℝ {x | x ∈ box ∧ cost x < cost y}
  strict : ∀ x ∈ box, ∀ y ∈ box, x ≠ y → cost x ≤ cost y →
    ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 → cost (a • x + b • y) < cost y

variable (p : Problem I E R)

def Holds (i : I) (x : E) := p.b i ≤ p.L i x
instance (i : I) (x : E) : Decidable (Holds p i x) := by unfold Holds; infer_instance

def Feasible (T S : Finset I) (x : E) :=
  x ∈ p.box ∧ (∀ i ∈ T, p.L i x = p.b i) ∧ ∀ i ∈ S, Holds p i x

def Opt (T S : Finset I) (x : E) :=
  Feasible p T S x ∧ ∀ y, Feasible p T S y → x ≠ y → p.cost x < p.cost y

def dir (T : Finset I) : Submodule ℝ E where
  carrier := {x | ∀ i ∈ T, p.L i x = 0}
  zero_mem' := by simp
  add_mem' := by intro x y h k i u; simp [h i u,k i u]
  smul_mem' := by intro a x h i u; simp [h i u]

def rank (T : Finset I) := finrank ℝ (dir p T)
def Fits (T : Finset I) := T.card + rank p T ≤ finrank ℝ E
def Possible (T S : Finset I) := ∃ x, Feasible p T S x

variable {p} {S T : Finset I} {x y : E} {i : I}

theorem restrict (a : Feasible p T S y) (i : I) : Feasible p T (S.erase i) y :=
  ⟨a.1,a.2.1,fun j h => a.2.2 j (mem_erase.mp h).2⟩

theorem retain (h : Opt p T (S.erase i) x) (e : Holds p i x) : Opt p T S x := by
  refine ⟨⟨h.1.1,h.1.2.1,fun j u => ?_⟩,fun y g => h.2 y (restrict g i)⟩
  by_cases q : j=i
  · exact q.symm ▸ e
  exact h.1.2.2 j (mem_erase.mpr ⟨q,u⟩)

theorem restore (x : E) (a : Feasible p (insert i T) (S.erase i) x) :
    Feasible p T S x := by
  refine ⟨a.1,fun j u => a.2.1 _ (mem_insert_of_mem u),fun j u => ?_⟩
  by_cases e : j=i
  · subst j; exact (a.2.1 _ (mem_insert_self _ _)).ge
  exact a.2.2 j (mem_erase.mpr ⟨e,u⟩)

theorem segment (m : i ∈ S) (h : Opt p T (S.erase i) x) (e : ¬Holds p i x)
    (g : Feasible p T S y) (slack : p.b i < p.L i y) :
    ∃ z, Feasible p (insert i T) (S.erase i) z ∧ p.cost z < p.cost y := by
  have low := lt_of_not_ge e
  let a := (p.L i y-p.b i)/(p.L i y-p.L i x)
  let b := (p.b i-p.L i x)/(p.L i y-p.L i x)
  have d : 0 < p.L i y-p.L i x := by linarith
  have ap : 0 < a := div_pos (by linarith) d
  have bp : 0 < b := div_pos (by linarith) d
  have u : a+b=1 := by unfold a b; field_simp; ring
  have law (j) : p.L j (a • x + b • y) = a*p.L j x+b*p.L j y := by simp
  have ne : x≠y := by rintro rfl; linarith
  refine ⟨a • x+b • y,⟨p.convex h.1.1 g.1 ap.le bp.le u,?_,?_⟩,
    p.strict x h.1.1 y g.1 ne (h.2 y (restrict g i) ne).le a b ap bp u⟩
  · intro j v
    rw [law]
    rcases mem_insert.mp v with rfl|v
    · unfold a b; field_simp; ring
    rw [h.1.2.1 _ v,g.2.1 _ v,← add_mul,u,one_mul]
  · intro j v
    unfold Holds
    rw [law]
    have l := mul_le_mul_of_nonneg_left (h.1.2.2 j v) ap.le
    have r := mul_le_mul_of_nonneg_left (g.2.2 j (mem_erase.mp v).2) bp.le
    linarith [congrArg (fun z => z*p.b j) u]

theorem boundary (m : i∈S) (h : Opt p T (S.erase i) x) (e : ¬Holds p i x)
    (g : Possible p T S) : Possible p (insert i T) (S.erase i) := by
  obtain ⟨y,v⟩ := g
  rcases (v.2.2 i m : p.b i ≤ p.L i y).eq_or_lt with eq|w
  · exact ⟨y,v.1,fun j q => by rcases mem_insert.mp q with rfl|u; exact eq.symm; exact v.2.1 j u,
      (restrict v i).2.2⟩
  obtain ⟨z,u,_⟩ := segment m h e v w
  exact ⟨z,u⟩

theorem force (m : i∈S) (h : Opt p T (S.erase i) x) (e : ¬Holds p i x)
    (v : Opt p (insert i T) (S.erase i) y) : Opt p T S y := by
  refine ⟨restore _ v.1,fun z q ne => ?_⟩
  rcases (q.2.2 i m : p.b i ≤ p.L i z).eq_or_lt with eq|w
  · exact v.2 _ ⟨q.1,fun j t => by rcases mem_insert.mp t with rfl|u; exact eq.symm; exact q.2.1 j u,
      (restrict q i).2.2⟩ ne
  obtain ⟨r,u,l⟩ := segment m h e q w
  by_cases b : y=r
  · exact b.symm ▸ l
  exact (v.2 r u b).trans l


variable [FiniteDimensional ℝ E]

theorem drop (m : i∈S) (h : Opt p T (S.erase i) x) (e : ¬Holds p i x)
    (g : Feasible p T S y) : rank p (insert i T) < rank p T := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ u j a => u j (mem_insert_of_mem a),fun w => ?_⟩
  have d : y-x ∈ dir p T := by
    intro j a
    rw [map_sub,g.2.1 _ a,h.1.2.1 _ a,sub_self]
  have z := w d i (mem_insert_self i T)
  rw [map_sub] at z
  have := g.2.2 i m
  unfold Holds at *
  linarith

omit [FiniteDimensional ℝ E] in
theorem fits (g : Fits p T) (h : rank p (insert i T) < rank p T) :
    Fits p (insert i T) := by
  have := card_insert_le i T
  unfold Fits at *
  omega

structure Base (p : Problem I E R) where
  point : Finset I → E
  ok : ∀ T, Fits p T → Possible p T ∅ → Opt p T ∅ (point T)

abbrev Choice (I : Type) := (s : Finset I) → s.Nonempty → {i // i ∈ s}

def solve (p : Problem I E R) (base : Base p) (choose : Choice I) (T S : Finset I) : E :=
  if h : S.Nonempty then
    let i := choose S h
    let x := solve p base choose T (S.erase i.val)
    if Holds p i.val x then x else solve p base choose (insert i.val T) (S.erase i.val)
  else base.point T
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem (choose S h).property

variable (base : Base p) (choose : Choice I)

theorem optimal (T S : Finset I) (t : Fits p T) (g : Possible p T S) :
    Opt p T S (solve p base choose T S) := by
  rw [solve]
  split
  · next h =>
    let i := choose S h
    have r : Possible p T (S.erase i.val) := ⟨_,restrict g.choose_spec i.val⟩
    have b := optimal T _ t r
    dsimp only
    split
    · next e => exact retain b e
    · next e =>
      have d := drop i.property b e g.choose_spec
      exact force i.property b e (optimal _ _ (fits t d) (boundary i.property b e g))
  · next h =>
    rw [not_nonempty_iff_eq_empty.mp h] at g ⊢
    exact base.ok _ t g
termination_by S.card
decreasing_by all_goals apply card_erase_lt_of_mem; exact Subtype.property _

omit [FiniteDimensional ℝ E] [DecidableEq I] in
theorem unique (u : Opt p T S x) (v : Opt p T S y) : x = y := by
  by_contra e
  exact lt_asymm (u.2 _ v.1 e) (v.2 _ u.1 (Ne.symm e))

theorem independent (t : Fits p T) (g : Possible p T S) (another : Choice I) :
    solve p base choose T S = solve p base another T S :=
  unique (optimal base choose _ _ t g) (optimal base another _ _ t g)

/-- The face is translated to its linear space of directions. -/
def family (p : Problem I E R) (T : Finset I) (y : E) : Option I → Set (dir p T)
  | none => {v | y+v.val ∈ p.box ∧ p.cost (y+v.val) < p.cost y}
  | some i => {v | Holds p i (y+v.val)}

omit [FiniteDimensional ℝ E] [DecidableEq I] in
theorem convex (p : Problem I E R) (T : Finset I) (y : E) (i : Option I) :
    Convex ℝ (family p T y i) := by
  intro u hu v hv a b ha hb h
  have eq : y+(a • u+b • v).val = a • (y+u.val)+b • (y+v.val) := by
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,smul_add]
    have w : a • y + b • y = y := by rw [← add_smul,h,one_smul]
    conv => lhs; lhs; rw [← w]
    abel
  cases i with
  | none =>
    simp only [family,Set.mem_ofPred_eq,eq]
    exact p.better y hu hv ha hb h
  | some i =>
    have w : p.b i ≤ p.L i (y+u.val) := hu
    have z : p.b i ≤ p.L i (y+v.val) := hv
    change p.b i ≤ p.L i (y+(a • u+b • v).val)
    rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left w ha,mul_le_mul_of_nonneg_left z hb,
      congrArg (fun r => r*p.b i) h]

def essential (T S : Finset I) :=
  S.filter fun i => ¬Holds p i (solve p base choose T (S.erase i))

theorem extreme (t : Fits p T) (g : Possible p T S) :
    (essential base choose T S).card ≤ rank p T := by
  let y := solve p base choose T S
  have h : Opt p T S y := optimal base choose _ _ t g
  let K := essential base choose T S
  let all := insert none (S.image some)
  have inj : Function.Injective (@some I) := fun _ _ e => Option.some.inj e
  by_contra! bad
  have meet (J : Finset (Option I)) (sub : J ⊆ all)
      (size : J.card ≤ rank p T+1) : (⋂ j ∈ J, family p T y j).Nonempty := by
    by_cases n : none ∈ J
    · have small : ¬ K.image some ⊆ J.erase none := by
        intro u
        have v := card_le_card u
        rw [card_image_of_injective _ inj] at v
        have := card_erase_add_one n
        change rank p T < K.card at bad
        omega
      obtain ⟨_,b,v⟩ := not_subset.mp small
      obtain ⟨i,m,rfl⟩ := mem_image.mp b
      obtain ⟨l,e⟩ := mem_filter.mp m
      let x := solve p base choose T (S.erase i)
      have hx : Opt p T (S.erase i) x :=
        optimal base choose _ _ t ⟨_,restrict h.1 i⟩
      have ne : x ≠ y := fun eq => e (show Holds p i x by rw [eq]; exact h.1.2.2 _ l)
      have d : x-y ∈ dir p T := by
        intro j m
        rw [map_sub,hx.1.2.1 _ m,h.1.2.1 _ m,sub_self]
      refine ⟨⟨x-y,d⟩,?_⟩
      simp only [Set.mem_iInter]
      intro j w
      have u := sub w
      cases j with
      | none =>
        change y+(x-y) ∈ p.box ∧ p.cost (y+(x-y)) < p.cost y
        rw [add_sub_cancel]
        exact ⟨hx.1.1,hx.2 _ (restrict h.1 i) ne⟩
      | some j =>
        have r : j ∈ S := by simpa [all] using u
        have z : j ≠ i := by rintro rfl; exact v (mem_erase.mpr ⟨by simp,w⟩)
        change Holds p j (y+(x-y))
        rw [add_sub_cancel]
        exact hx.1.2.2 _ (mem_erase.mpr ⟨z,r⟩)
    · refine ⟨0,?_⟩
      simp only [Set.mem_iInter]
      intro j w
      cases j with
      | none => exact False.elim (n w)
      | some j =>
        change Holds p j (y+0)
        rw [add_zero]
        exact h.1.2.2 _ (by simpa [all] using sub w)
  obtain ⟨v,w⟩ := Convex.helly_theorem' (𝕜:=ℝ) (F:=family p T y)
      (s:=all) (fun i _ => convex p T y i) meet
  simp only [Set.mem_iInter] at w
  have r : y+v.val ∈ p.box ∧ p.cost (y+v.val) < p.cost y := w none (by simp [all])
  have l : Feasible p T S (y+v.val) := by
    refine ⟨r.1,fun i hi => ?_,fun i hi => w (some i) (by simp [all,hi])⟩
    rw [map_add,v.property i hi,add_zero,h.1.2.1 i hi]
  exact lt_asymm r.2 (h.2 _ l (fun eq => (ne_of_lt r.2) (congrArg p.cost eq.symm)))


/-- Uniformly remove one remaining index, recurse, test it, and only
on violation solve the forced subproblem. Correctness and independence
of the returned point make the branch indicator deterministic for a
fixed index. All recursive calls use fresh random choices. -/
def tests (T S : Finset I) : ℝ :=
  if S.Nonempty then
    (S.attach.sum fun i : ↥S => 1 + tests T (S.erase i.val) +
      if i.val ∈ essential base choose T S then tests (insert i.val T) (S.erase i.val) else 0) /
      S.card
  else 0
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.property _)

def coefficient : ℕ → ℝ
  | 0 => 1
  | d+1 => 1 + ((d:ℝ)+1)*coefficient d

theorem coefficient_pos (d : ℕ) : 0 < coefficient d := by
  induction d with
  | zero => norm_num [coefficient]
  | succ d ih => rw [coefficient]; positivity

theorem coefficient_mono : Monotone coefficient := by
  apply monotone_nat_of_le_succ
  intro d
  rw [coefficient]
  nlinarith [coefficient_pos d]

theorem prior (d : ℕ) :
    1+(d:ℝ)*coefficient (d-1) = coefficient d := by
  cases d <;> simp [coefficient]

theorem expected (T S : Finset I) (t : Fits p T) (g : Possible p T S) :
    tests base choose T S ≤ S.card*coefficient (rank p T) := by
  rw [tests]
  split
  · next h =>
    let D := rank p T
    let C := coefficient D
    let P := coefficient (D-1)
    let N := (S.card : ℝ)
    let K := essential base choose T S
    have sp := card_pos.mpr h
    have a : 0 < N := Nat.cast_pos.mpr sp
    have u : 0 < P := coefficient_pos _
    have ne : (K.card:ℝ) ≤ D := Nat.cast_le.mpr (extreme base choose t g)
    have cap := mul_le_mul_of_nonneg_right ne (show 0 ≤ N*P by positivity)
    have coef : 1+D*P = C := prior D
    rw [div_le_iff₀ a]
    calc
      _ ≤ ∑ i ∈ S.attach, (1+(N-1)*C + if i.val ∈ K then N*P else 0) := by
        apply sum_le_sum
        intro i _
        have r : Possible p T (S.erase i.val) := ⟨_,restrict g.choose_spec i.val⟩
        have eq : ((S.erase i.val).card:ℝ) = N-1 := by
          have := card_erase_add_one i.property
          unfold N
          rw [← this,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        have lo := expected T _ t r
        rw [eq] at lo
        apply add_le_add (add_le_add le_rfl lo)
        change (if i.val ∈ K then _ else _) ≤ _
        split
        · next m =>
          have e := (mem_filter.mp m).2
          have v := optimal base choose _ _ t r
          have d := drop i.property v e g.choose_spec
          have l : rank p (insert i.val T) ≤ D-1 := by unfold D; omega
          have recu := expected _ _ (fits t d) (boundary i.property v e g)
          apply recu.trans
          exact mul_le_mul (by rw [eq]; linarith) (coefficient_mono l)
            (coefficient_pos _).le a.le
        · exact le_rfl
      _ = N*(1+(N-1)*C)+K.card*(N*P) := by
        rw [sum_add_distrib,sum_const,card_attach,nsmul_eq_mul]
        have z : S.filter (· ∈ K) = K := filter_mem_eq_inter.trans
          (inter_eq_right.mpr (filter_subset _ _))
        have w : (∑ i ∈ S.attach, if i.val ∈ K then N*P else 0) =
            (∑ i ∈ S, if i ∈ K then N*P else 0) :=
          Finset.sum_attach S (fun i => if i ∈ K then N*P else 0)
        rw [w,← sum_filter,z,sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        change _ ≤ N*C*N
        linarith [congrArg (fun z => N*z) coef]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.property _)

omit [DecidableEq I] in
theorem initial (p : Problem I E R) : Fits p ∅ := by
  simp only [Fits,card_empty,zero_add,rank]
  exact Submodule.finrank_le _

theorem seidel (S : Finset I) (g : Possible p ∅ S) :
    Opt p ∅ S (solve p base choose ∅ S) ∧
      tests base choose ∅ S ≤ S.card*coefficient (finrank ℝ E) := by
  have h : rank p ∅ ≤ finrank ℝ E := Submodule.finrank_le _
  exact ⟨optimal base choose _ _ (initial p) g,
    (expected base choose _ _ (initial p) g).trans
      (mul_le_mul_of_nonneg_left (coefficient_mono h) (Nat.cast_nonneg _))⟩


omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem contour {B : Set E} (c : Convex ℝ B) (f : E → R)
    (s : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → f x ≤ f y →
      ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 → f (a • x + b • y) < f y)
    (z : E) : Convex ℝ {x | x ∈ B ∧ f x < f z} := by
  rintro x ⟨u,r⟩ y ⟨v,t⟩ a b ha hb e
  refine ⟨c u v ha hb e,?_⟩
  rcases ha.eq_or_lt with l|l
  · have m : b=1 := by linarith
    simpa [← l,m] using t
  rcases hb.eq_or_lt with k|k
  · have m : a=1 := by linarith
    simpa [← k,m] using r
  by_cases ne : x=y
  · rw [ne,← add_smul,e,one_smul]; exact t
  rcases le_total (f x) (f y) with w|w
  · exact (s x u y v ne w a b l k e).trans t
  rw [add_comm]
  exact (s y v x u (Ne.symm ne) w b a k l (by linarith)).trans r

def oracle (p : Problem I E R)
    (h : ∀ T, Fits p T → Possible p T ∅ → ∃ x, Opt p T ∅ x) : Base p := by
  classical
  exact ⟨fun T => if e : Fits p T ∧ Possible p T ∅ then (h T e.1 e.2).choose else 0,
    fun T t g => by simp only [dite_eq_left (show Fits p T ∧ Possible p T ∅ from ⟨t,g⟩)]
                    exact (h T t g).choose_spec⟩

section Linear
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
def key (c : Vec d →ₗ[ℝ] ℝ) (x : Vec d) : Fin (d+1) → ℝ := Fin.cons (c x) x
def orderBy (c : Vec d →ₗ[ℝ] ℝ) (x : Vec d) := toLex (key c x)

theorem lex_strict (c : Vec d →ₗ[ℝ] ℝ) (x y : Vec d) (ne : x ≠ y) (l : orderBy c x ≤ orderBy c y)
    (a b : ℝ) (ap : 0 < a) (ab : a+b=1) : orderBy c (a • x+b • y) < orderBy c y := by
  have q : orderBy c x ≠ orderBy c y := by
    intro e
    have u : key c x = key c y := toLex.injective e
    apply ne
    funext i
    simpa [key] using congrFun u i.succ
  have e (i) : key c (a • x+b • y) i = a * key c x i + b * key c y i := by
    cases i using Fin.cases <;> simp [key]
  obtain ⟨i,m,w⟩ := lt_of_le_of_ne l q
  refine ⟨i,fun j h => ?_,?_⟩
  · change key c _ j = key c y j
    rw [e,show key c x j = key c y j from m j h,← add_mul,ab,one_mul]
  · change key c _ i < key c y i
    rw [e]
    change key c x i < key c y i at w
    nlinarith [mul_lt_mul_of_pos_left w ap,congrArg (fun z => z*key c y i) ab]

def linear (B : Set (Vec d)) (h : Convex ℝ B) (c : Vec d →ₗ[ℝ] ℝ)
    (L : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ) : Problem I (Vec d) (Lex (Vec (d+1))) :=
  let s := fun x (_ : x∈B) y (_ : y∈B) e u a b v (_ : 0 < b) => lex_strict c x y e u a b v
  ⟨B,h,L,b,orderBy c,contour h _ s,s⟩

theorem first {c : Vec d →ₗ[ℝ] ℝ} {x y : Vec d} (e : orderBy c x < orderBy c y) :
    c x ≤ c y := by
  obtain ⟨i,u,v⟩ := e
  rcases (Fin.zero_le i).eq_or_lt with l|l
  · subst i; exact le_of_lt (show c x < c y from v)
  exact le_of_eq (u _ l)

/-- Nested compact minimization provides a canonical optimum even
in the presence of duplicate inequalities and objective ties. -/
theorem select {V : Type} [TopologicalSpace V] (n : ℕ) (f : Fin n → V → ℝ)
    (h : ∀ i, Continuous (f i)) {S : Set V} (k : IsCompact S) (u : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ toLex (fun i => f i y) < toLex (fun i => f i x) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨x,v⟩ := u
    exact ⟨x,v,fun _ _ ⟨i,_⟩ => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,v,g⟩ := k.exists_isMinOn u (h 0).continuousOn
    have w := k.inter_right (isClosed_eq (h 0) (continuous_const (y:=f 0 x)))
    obtain ⟨z,⟨a,b⟩,p⟩ := ih (fun i y => f i.succ y) (fun i => h _) w ⟨x,v,rfl⟩
    change f 0 z = f 0 x at b
    refine ⟨z,a,?_⟩
    rintro y hy ⟨i,r,l⟩
    cases i using Fin.cases with
    | zero =>
      change f 0 y < f 0 z at l
      rw [b] at l
      exact (not_lt.mpr (g hy)) l
    | succ i =>
      have e : f 0 y = f 0 z := r 0 (Fin.succ_pos _)
      exact p y ⟨hy,e.trans b⟩ ⟨i,fun j hj => r j.succ (Fin.succ_lt_succ_iff.mpr hj),l⟩


variable (B : Set (Vec d)) (hB : Convex ℝ B) (compact : IsCompact B)
    (c : Vec d →ₗ[ℝ] ℝ) (L : I → Vec d →ₗ[ℝ] ℝ) (b : I → ℝ)

omit [DecidableEq I] in
theorem compact_slice (T : Finset I) (k : IsCompact B) :
    IsCompact {x | Feasible (linear B hB c L b) T ∅ x} := by
  have e : {x | Feasible (linear B hB c L b) T ∅ x} =
      B ∩ ⋂ i ∈ T, {x | L i x = b i} := by
    ext x
    simp [Feasible,linear]
  rw [e]
  exact k.inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (L i).continuous_of_finiteDimensional continuous_const)

def linearBase (k : IsCompact B) : Base (linear B hB c L b) := by
  apply oracle
  intro T _ g
  let f := fun i x => key c x i
  have ct (i) : Continuous (f i) := by
    cases i using Fin.cases with
    | zero => exact c.continuous_of_finiteDimensional
    | succ i => simpa [f,key] using (continuous_apply i : Continuous (fun x : Vec d => x i))
  obtain ⟨x,m,h⟩ := select _ f ct (compact_slice B hB c L b T k) g
  refine ⟨x,m,fun y u ne => ?_⟩
  have l : orderBy c x ≤ orderBy c y := le_of_not_gt (h y u)
  apply lt_of_le_of_ne l
  intro e
  have w : key c x = key c y := toLex.injective e
  apply ne
  funext i
  simpa [key] using congrFun w i.succ

/-- A compact fixed domain, arbitrary real linear objective, and a
feasible list of halfspaces. Count only variable constraint tests. -/
theorem lp (k : IsCompact B) (pick : Choice I) (S : Finset I)
    (g : ∃ x ∈ B, ∀ i ∈ S, b i ≤ L i x) :
    let P := linear B hB c L b
    let o := linearBase B hB c L b k
    let x := solve P o pick ∅ S
    x ∈ B ∧ (∀ i ∈ S, b i ≤ L i x) ∧
    (∀ y ∈ B, (∀ i ∈ S, b i ≤ L i y) → c x ≤ c y) ∧
    tests o pick ∅ S ≤ S.card*coefficient d := by
  obtain ⟨z,v,l⟩ := g
  obtain ⟨o,w⟩ := seidel (linearBase B hB c L b k) pick S ⟨z,v,by simp,l⟩
  refine ⟨o.1.1,o.1.2.2,fun y a s => ?_,by simpa [Vec] using w⟩
  rcases eq_or_ne (solve _ (linearBase B hB c L b k) pick ∅ S) y with e|e
  · exact le_of_eq (congrArg c e)
  exact first (c:=c) (o.2 y ⟨a,by simp,s⟩ e)

end Linear
end
end AlgorithmAnalysis.Incremental
