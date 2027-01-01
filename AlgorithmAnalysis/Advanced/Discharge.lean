module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
/-! Generic preflow push. A relabel may choose any legal larger label, including
the minimum residual-neighbor label plus one. A scan costs the oriented degree.
We charge current-arc scans between successive relabels separately from pushes. -/
namespace AlgorithmAnalysis.Discharge
open Flow Finset
variable {n : ℕ} {s t x y : Fin n} {c : Mat n}

structure State (n : ℕ) where
  f : Mat n
  h : Fin n → ℕ

variable {z : State n}

def Live (s t : Fin n) (z : State n) (x : Fin n) :=
  x ≠ s ∧ x ≠ t ∧ div z.f x < 0
instance (s t : Fin n) (z : State n) (x : Fin n) : Decidable (Live s t z x) := by
  unfold Live; infer_instance

structure Valid (c : Mat n) (s t : Fin n) (z : State n) : Prop where
  nn : ∀ i j, 0 ≤ c i j
  skew : ∀ i j, z.f i j = -z.f j i
  cap : ∀ i j, z.f i j ≤ c i j
  pre : ∀ i, i ≠ s → div z.f i ≤ 0
  source : z.h s = n
  sink : z.h t = 0
  label : ∀ i j, z.f i j < c i j → z.h i ≤ z.h j + 1
  bound : ∀ i, z.h i ≤ 2*n

def start (c : Mat n) (s : Fin n) : State n :=
  ⟨fun i j => if i=j then 0 else if i=s then c i j else if j=s then -c j i else 0,
   fun i => if i=s then n else 0⟩

theorem init (nn : ∀ i j, 0 ≤ c i j) (st : s ≠ t) : Valid c s t (start c s) := by
  refine ⟨nn,?_,?_,?_,by simp [start],by simp [start,st.symm],?_,?_⟩
  · intro i j
    by_cases e : i=j
    · simp [start,e]
    simp only [start,ite_eq_right e,ite_eq_right (Ne.symm e)]
    split_ifs <;> simp_all
  · intro i j
    have := nn j i
    have := nn i j
    simp only [start]; split_ifs <;> omega
  · intro i hi
    exact sum_nonpos fun j _ => by
      have := nn j i
      simp only [start,ite_eq_right hi]; split_ifs <;> omega
  · intro i j
    by_cases e : i=j
    · simp [e]
    simp only [start,ite_eq_right e]; split_ifs <;> omega
  · intro i
    simp only [start]; split <;> omega

theorem gap (h : Fin n → ℕ) (k : ℕ) :
    ∃ d, k ≤ d ∧ d ≤ k+n ∧ ∀ i, h i ≠ d := by
  let im := univ.image (fun i => h i - k)
  have b : im.card ≤ n := card_image_le.trans (by simp)
  have p : ¬range (n+1) ⊆ im := by
    intro a
    have := card_le_card a
    rw [card_range] at this
    omega
  obtain ⟨d,u,v⟩ := not_subset.mp p
  rw [mem_range] at u
  refine ⟨k+d, by omega, by omega, fun i hi => v ?_⟩
  exact mem_image.mpr ⟨i,mem_univ _,by omega⟩

def side (z : State n) (d : ℕ) : Side n := fun i => decide (d < z.h i)

theorem sealed_cut (v : Valid c s t z) {d : ℕ} (miss : ∀ i, z.h i ≠ d) :
    cut z.f (side z d) = cut c (side z d) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · next h =>
      simp [side] at h
      have := v.cap i j
      have := v.label i j
      have := miss j
      omega
  · rfl

theorem balance (v : Valid c s t z) (a : Side n) :
    (∑ i, if a i then div z.f i else 0) = cut z.f a := by
  let inside (i j : Fin n) := if a i && a j then z.f i j else 0
  have canc : ∑ i, ∑ j, inside i j = 0 := by
    have e : ∑ i, ∑ j, inside i j = -(∑ i, ∑ j, inside i j) := by
      conv => lhs; rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      unfold inside
      rw [Bool.and_comm (a j) (a i)]
      split
      · exact v.skew j i
      · simp
    omega
  conv => rhs; rw [← add_zero (cut z.f a),← canc]
  unfold cut div
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  cases u : a i
  · simp [inside,u]
  · simp only [ite_true]
    apply sum_congr rfl
    intro j _
    cases w : a j <;> simp [inside,u,w]

theorem low (v : Valid c s t z) (a : Live s t z x) : z.h x < 2*n := by
  obtain ⟨d,b,k,p⟩ := gap z.h n
  by_contra! e
  have u : d < z.h x := by have := p x; omega
  have l : cut c (side z d) < 0 := by
    rw [← sealed_cut v p,← balance v]
    apply sum_neg'
    · intro i _
      split
      · next g =>
          apply v.pre
          intro h
          subst i
          simp [side,v.source,not_lt.mpr b] at g
      · exact le_rfl
    · exact ⟨x,mem_univ _,by simpa [side,u] using a.2.2⟩
  exact (not_lt_of_ge (sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split; exact v.nn i j; exact le_rfl)) l

theorem terminal (v : Valid c s t z) (done : ∀ i, ¬Live s t z i) :
    ∃ a, Optimal c s t ⟨z.f,a⟩ := by
  obtain ⟨d,b,k,p⟩ := gap z.h 0
  have hs := p s
  have ht := p t
  rw [v.source] at hs
  rw [v.sink] at ht
  have A : Sep s t (side z d) := by simp [Flow.Sep,side,v.source,v.sink]; omega
  have F : Feasible c s t z.f := by
    refine ⟨fun i j => ⟨v.skew i j,v.cap i j⟩,fun i a b => ?_⟩
    exact le_antisymm (v.pre i a) (not_lt.mp fun r => done i ⟨a,b,r⟩)
  refine ⟨side z d,verified (decide_eq_true ?_)⟩
  exact ⟨F,A,(across F A).trans (sealed_cut v p)⟩


def Ready (c : Mat n) (z : State n) (x y : Fin n) :=
  z.f x y < c x y ∧ z.h x = z.h y + 1

def raiseTo (z : State n) (x : Fin n) (k : ℕ) : State n :=
  ⟨z.f,Function.update z.h x k⟩

def Legal (c : Mat n) (z : State n) (x : Fin n) (k : ℕ) :=
  z.h x < k ∧ ∀ j, j ≠ x → z.f x j < c x j → k ≤ z.h j + 1

theorem relabel (v : Valid c s t z) (a : Live s t z x) {k : ℕ} (l : Legal c z x k) :
    Valid c s t (raiseTo z x k) := by
  let u := raiseTo z x k
  have inc (i) : z.h i ≤ u.h i := by
    have := l.1
    simp only [u,raiseTo,Function.update_apply]
    split <;> subst_vars <;> omega
  have vk : ∀ i j, u.f i j < c i j → u.h i ≤ u.h j+1 := by
    intro i j w
    by_cases e : i=x
    · subst i
      by_cases r : j=x
      · simp [r]
      simpa [u,raiseTo,r] using l.2 j r w
    exact (show u.h i = z.h i by simp [u,raiseTo,e]).le.trans
      ((v.label i j w).trans (Nat.add_le_add_right (inc j) 1))
  have outside (i) (hi : i≠x) : u.h i = z.h i := by simp [u,raiseTo,hi]
  have b : u.h x ≤ 2*n := by
    by_contra! e
    have w : Valid c s t ⟨z.f,Function.update z.h x (2*n)⟩ := by
      refine ⟨v.nn,v.skew,v.cap,v.pre,by simp [a.1.symm,v.source],
        by simp [a.2.1.symm,v.sink],?_,?_⟩
      · intro i j r
        have q := vk i j r
        have hx := v.bound x
        simp only [Function.update_apply]
        have := v.label i j r
        by_cases ei : i=x
        · by_cases ej : j=x
          · simp [ei,ej]
          rw [outside j ej,ei] at q
          simp [ei,ej]; omega
        split_ifs <;> subst_vars <;> omega
      · intro i
        simp only [Function.update_apply]
        split; exact le_rfl; exact v.bound i
    have := low w (x:=x) a
    simp at this
  refine ⟨v.nn,v.skew,v.cap,v.pre,by simp [raiseTo,a.1.symm,v.source],
    by simp [raiseTo,a.2.1.symm,v.sink],vk,fun i => ?_⟩
  by_cases e : i=x
  · exact e.symm ▸ b
  exact (outside i e).le.trans (v.bound i)

theorem available (v : Valid c s t z) (x : Fin n) (e : ∀ j, ¬Ready c z x j) :
    Legal c z x (z.h x+1) := by
  refine ⟨by omega,fun j _ r => ?_⟩
  have := v.label x j r
  have ne : z.h x ≠ z.h j + 1 := fun he => e j ⟨r,he⟩
  omega

def amount (c : Mat n) (z : State n) (x y : Fin n) :=
  min (-div z.f x) (c x y-z.f x y)

def sendTo (c : Mat n) (z : State n) (x y : Fin n) : State n :=
  ⟨push z.f x y (amount c z x y),z.h⟩

theorem send_valid (v : Valid c s t z) (a : Live s t z x) (r : Ready c z x y) :
    Valid c s t (sendTo c z x y) := by
  obtain ⟨arc,d⟩ := r
  have ne : x≠y := by intro e; subst y; omega
  have p := a.2.2
  have pos : 0 < amount c z x y := by unfold amount; omega
  have cap : z.f x y + amount c z x y ≤ c x y := by unfold amount; omega
  have lim : div z.f x + amount c z x y ≤ 0 := by unfold amount; omega
  refine ⟨v.nn,?_,?_,?_,v.source,v.sink,?_,v.bound⟩
  · intro i j
    have := v.skew i j
    simp only [sendTo,push_eq]
    split_ifs <;> subst_vars <;> omega
  · intro i j
    have := v.cap i j
    simp only [sendTo,push_eq]
    split_ifs <;> subst_vars <;> omega
  · intro i hi
    have := v.pre i hi
    simp only [sendTo,div_push _ ne]
    split_ifs <;> subst_vars <;> omega
  · intro i j
    have := v.label i j
    simp only [sendTo,push_eq]
    split_ifs <;> subst_vars <;> omega


def degree (c : Mat n) (x : Fin n) :=
  ∑ e ∈ support c, if e.1 = x then 1 else 0

theorem edge (v : Valid c s t z) (ne : x≠y) (arc : z.f x y < c x y) :
    (x,y) ∈ support c := by
  have := v.cap y x
  have := v.skew y x
  exact mem_filter.mpr ⟨mem_univ _,ne,by dsimp; omega⟩

theorem degree_pos (v : Valid c s t z) (a : Live s t z x) : 1 ≤ degree c x := by
  have p : ∃ j, z.f x j < 0 := by
    by_contra! h
    exact (not_le.mpr a.2.2) (sum_nonneg fun j _ => h j)
  obtain ⟨j,h⟩ := p
  have ne : x≠j := by intro e; subst j; have := v.skew x x; omega
  have m := edge v ne (lt_of_lt_of_le h (v.nn x j))
  unfold degree
  exact le_trans (by simp : 1 ≤ if (x,j).1=x then (1 : ℕ) else 0)
    (single_le_sum (f:=fun e => if e.1=x then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) m)

def credit (c : Mat n) (z : State n) (e : Fin n × Fin n) :=
  2*(z.h e.1 + z.h e.2) +
    if z.h e.1 = z.h e.2 + 1 ∧ z.f e.1 e.2 = c e.1 e.2 then 1 else 0

def bank (c : Mat n) (z : State n) := ∑ e ∈ support c, credit c z e
def ceiling (c : Mat n) := (support c).card * (8*n+1)

theorem cap_bank (v : Valid c s t z) : bank c z ≤ ceiling c := by
  unfold bank ceiling
  apply (sum_le_card_nsmul (support c) (credit c z) (8*n+1) ?_).trans
  · simp
  intro e _
  have := v.bound e.1
  have := v.bound e.2
  unfold credit
  split <;> omega

theorem lift_bank {k : ℕ} (l : Legal c z x k) :
    bank c z + degree c x ≤ bank c (raiseTo z x k) := by
  unfold bank degree
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have := l.1
  by_cases i : e.1=x
  · by_cases j : e.2=x <;> simp only [credit,raiseTo,Function.update_apply,i,j,
      ite_true,ite_false] <;> split_ifs <;> omega
  by_cases j : e.2=x
  · simp only [credit,raiseTo,Function.update_apply,i,j,ite_true,ite_false]
    split_ifs <;> omega
  simp [credit,raiseTo,i,j]

def saturated (c : Mat n) (z : State n) (x y : Fin n) : ℕ :=
  if (sendTo c z x y).f x y = c x y then 1 else 0

theorem send_bank (v : Valid c s t z) (r : Ready c z x y) :
    bank c z + saturated c z x y ≤ bank c (sendTo c z x y) := by
  obtain ⟨w,d⟩ := r
  have ne : x≠y := by intro e; subst y; omega
  have m := edge v ne w
  have g : (∑ e ∈ support c, if e=(x,y) then saturated c z x y else 0) =
      saturated c z x y := by simp [m]
  unfold bank
  rw [← g,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases h : (i,j)=(x,y)
  · rw [h]
    simp [credit,saturated,sendTo,d,ne_of_lt w]
    exact le_rfl
  have k : (sendTo c z x y).f i j = z.f i j ∨ (i=y ∧ j=x) := by
    simp only [sendTo,push_eq]
    simp at h
    split_ifs <;> subst_vars <;> simp_all
  rw [ite_eq_right h,add_zero]
  rcases k with k|⟨rfl,rfl⟩
  · unfold credit
    dsimp only
    rw [k]; exact le_rfl
  have nk : z.h i ≠ z.h j+1 := by omega
  simp [credit,sendTo,nk]

def mass (s t : Fin n) (z : State n) (i : Fin n) := if Live s t z i then z.h i else 0
def potential (s t : Fin n) (z : State n) := ∑ i, mass s t z i

theorem lift_mass (v : Valid c s t z) (a : Live s t z x) {k : ℕ} (l : Legal c z x k) :
    potential s t (raiseTo z x k) ≤ potential s t z + 2*n := by
  have b := (relabel v a l).bound x
  unfold potential
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ (mass s t z) (mem_univ x)]
  have e : ∀ i ∈ univ.erase x, mass s t (raiseTo z x k) i = mass s t z i := by
    intro i hi
    simp [mass,Live,raiseTo,(mem_erase.mp hi).1]
  rw [sum_congr rfl e]
  unfold mass
  split_ifs <;> omega


theorem send_mass (v : Valid c s t z) (a : Live s t z x) (r : Ready c z x y) :
    potential s t (sendTo c z x y) + (1-saturated c z x y) ≤
      potential s t z + 2*n*saturated c z x y := by
  let u := sendTo c z x y
  obtain ⟨w,d⟩ := r
  have ne : x≠y := by intro e; subst y; omega
  have m := mem_erase.mpr ⟨ne.symm,mem_univ y⟩
  have rest : ∀ i ∈ (univ.erase x).erase y, mass s t u i = mass s t z i := by
    intro i hi
    obtain ⟨b,k⟩ := mem_erase.mp hi
    simp [mass,Live,u,sendTo,div_push _ ne,(mem_erase.mp k).1,b]
  have change : potential s t u + z.h x + mass s t z y =
      potential s t z + mass s t u x + mass s t u y := by
    unfold potential
    rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ (mass s t z) (mem_univ x),
      ← add_sum_erase _ _ m,← add_sum_erase _ (mass s t z) m,sum_congr rfl rest]
    have : mass s t z x = z.h x := by simp [mass,a]
    rw [this]; ac_rfl
  have byy : mass s t u y ≤ z.h y := by unfold mass; split; exact le_rfl; exact Nat.zero_le _
  have bxx : mass s t u x ≤ z.h x := by unfold mass; split; exact le_rfl; exact Nat.zero_le _
  change potential s t u + _ ≤ _
  unfold saturated
  split
  · have := v.bound y
    rw [Nat.mul_one]
    omega
  · next h =>
      have q : div u.f x = 0 := by
        simp only [sendTo,push_eq,ite_true] at h
        simp [u,sendTo,div_push _ ne,ne]
        unfold amount at *
        omega
      have : mass s t u x = 0 := by simp [mass,Live,q]
      rw [Nat.mul_zero]; omega

/-- Scan volume, saturations, and discharges that exhaust the excess
without saturating the arc. Equality of both bottlenecks counts as saturation. -/
inductive Step (c : Mat n) (s t : Fin n) (z : State n) : State n → ℕ → ℕ → ℕ → Prop
  | lift {x : Fin n} {k : ℕ} : Live s t z x → Legal c z x k →
      Step c s t z (raiseTo z x k) (degree c x) 0 0
  | send {x y : Fin n} : Live s t z x → Ready c z x y →
      Step c s t z (sendTo c z x y) 0 (saturated c z x y) (1-saturated c z x y)

variable {u w : State n} {r b p : ℕ}

theorem progress (v : Valid c s t z) (step : Step c s t z u r b p) :
    Valid c s t u ∧ 0 < r+b+p ∧ bank c z + r+b ≤ bank c u ∧
    potential s t u + p ≤ potential s t z + 2*n*(r+b) := by
  cases step with
  | @lift i k a l =>
    have d := degree_pos v a
    have e := Nat.mul_le_mul_left (2*n) d
    rw [Nat.mul_one] at e
    have m := lift_mass v a l
    exact ⟨relabel v a l,by omega,by simpa using lift_bank l,by simp only [Nat.add_zero]; omega⟩
  | send a l =>
    exact ⟨send_valid v a l,by omega,by simpa using send_bank v l,by simpa using send_mass v a l⟩

/-- A skipped edge stays inadmissible until its tail is relabelled. -/
theorem cursor (v : Valid c s t z) (step : Step c s t z u r b p)
    (eq : u.h x = z.h x) (no : ¬Ready c z x y) : ¬Ready c u x y := by
  cases step with
  | @lift i k a l =>
    have inc : z.h y ≤ (raiseTo z i k).h y := by
      have := l.1
      simp only [raiseTo,Function.update_apply]
      split <;> subst_vars <;> omega
    rintro ⟨arc,d⟩
    have := v.label x y arc
    exact no ⟨arc,by omega⟩
  | @send i j a l =>
    rintro ⟨arc,d⟩
    have di : z.h x = z.h y+1 := d
    have dj := l.2
    have e := l.1
    have pos : 0 < amount c z i j := by have := a.2.2; unfold amount; omega
    apply no
    refine ⟨?_,di⟩
    simp only [sendTo,push_eq] at arc
    split_ifs at arc <;> subst_vars <;> omega

inductive Run (c : Mat n) (s t : Fin n) (z : State n) : State n → ℕ → ℕ → ℕ → Prop
  | empty : Run c s t z z 0 0 0
  | next {u w : State n} {r b p i j k : ℕ} : Run c s t z u r b p → Step c s t u w i j k →
      Run c s t z w (r+i) (b+j) (p+k)

theorem account (v : Valid c s t z) (h : Run c s t z u r b p) :
    Valid c s t u ∧ bank c z + r+b ≤ bank c u ∧
    potential s t u + p ≤ potential s t z + 2*n*(r+b) := by
  induction h with
  | empty => simp [v]
  | @next u w r b p i j k _ st ih =>
    obtain ⟨vu,e,f⟩ := ih
    obtain ⟨vw,_,g,a⟩ := progress vu st
    refine ⟨vw,by omega,?_⟩
    rw [show r+i+(b+j) = (r+b)+(i+j) by omega,Nat.mul_add]
    omega


def budget (c : Mat n) := (2*n+1)*ceiling c

theorem bounds (nn : ∀ i j, 0 ≤ c i j) (st : s ≠ t)
    (h : Run c s t (start c s) u r b p) :
    r+b ≤ ceiling c ∧ p ≤ 2*n*(r+b) ∧ r+b+p ≤ budget c := by
  obtain ⟨vu,a,d⟩ := account (init nn st) h
  have zero : potential s t (start c s) = 0 := by
    apply sum_eq_zero
    intro i _
    unfold mass
    split
    · next v => simp [start,v.1]
    · rfl
  rw [zero,zero_add] at d
  have k := cap_bank vu
  have e : r+b ≤ ceiling c := by omega
  refine ⟨e,by omega,?_⟩
  have := Nat.mul_le_mul_left (2*n) e
  unfold budget
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem finish (nn : ∀ i j, 0 ≤ c i j) (st : s ≠ t)
    (h : Run c s t (start c s) u r b p) :
    ∃ w i j k a, Run c s t (start c s) w i j k ∧ r+b+p ≤ i+j+k ∧
      i+j+k ≤ budget c ∧ Optimal c s t ⟨w.f,a⟩ := by
  suffices ∀ fuel, budget c ≤ r+b+p+fuel →
      ∃ w i j k a, Run c s t (start c s) w i j k ∧ r+b+p ≤ i+j+k ∧
        i+j+k ≤ budget c ∧ Optimal c s t ⟨w.f,a⟩ from this (budget c) (by omega)
  intro fuel
  induction fuel generalizing u r b p with
  | _ =>
    intro rem
    have v := (account (init nn st) h).1
    by_cases done : ∀ x, ¬Live s t u x
    · obtain ⟨a,o⟩ := terminal v done
      exact ⟨u,r,b,p,a,h,le_rfl,(bounds nn st h).2.2,o⟩
    push Not at done
    obtain ⟨x,l⟩ := done
    have more : ∃ w i j k, Step c s t u w i j k := by
      by_cases e : ∃ y, Ready c u x y
      · obtain ⟨y,arc⟩ := e
        exact ⟨_,_,_,_,.send l arc⟩
      exact ⟨_,_,_,_,.lift l (available v x (not_exists.mp e))⟩
    obtain ⟨w,i,j,k,step⟩ := more
    have inc := (progress v step).2.1
    have next := h.next step
    have lim := (bounds nn st next).2.2
    first
    | omega
    | rename_i fuel ih
      obtain ⟨w',a,b',d,f,run,lw,cost,cert⟩ := ih next (by omega)
      exact ⟨w',a,b',d,f,run,by omega,cost,cert⟩

end AlgorithmAnalysis.Discharge
