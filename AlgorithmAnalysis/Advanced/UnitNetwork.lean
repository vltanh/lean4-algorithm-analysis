module
public import AlgorithmAnalysis.Advanced.Blocking
public import AlgorithmAnalysis.Graphs.Matching.Bipartite
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Hopcroft--Karp in the unit network formulation. -/
@[expose] public section
namespace AlgorithmAnalysis.UnitNetwork
open Flow Blocking Finset
variable {n : ℕ} {c f g : Mat n} {s t : Fin n}

structure UnitNet (c : Mat n) (s t : Fin n) : Prop where
  sep : s ≠ t
  cap : ∀ i j, 0 ≤ c i j ∧ c s j ≤ 1
  out : ∀ j, c t j = 0
  one : ∀ i, i ≠ s → i ≠ t → (∑ j, c i j) ≤ 1 ∨ (∑ j, c j i) ≤ 1

def pos (f : Mat n) (i j : Fin n) := max 0 (f i j)

theorem row (u : UnitNet c s t) (F : Feasible c s t f) (i : Fin n) (l : i ≠ s) :
    (∑ j, pos f i j) ≤ 1 := by
  have z (x y) : pos f x y ≤ c x y := max_le (u.cap x y).1 (F.1 x y).2
  by_cases h : i=t
  · subst i
    exact (sum_le_sum (fun j _ => z t j)).trans (by simp [u.out])
  rcases u.one i l h with a|a
  · exact (sum_le_sum (fun j _ => z i j)).trans a
  have b : ∑ j, pos f i j - ∑ j, pos f j i = 0 := by
    rw [← sum_sub_distrib,← F.2 i l h]
    exact sum_congr rfl fun j _ => by unfold pos; have := (F.1 i j).1; omega
  have := (sum_le_sum (fun j _ => z j i)).trans a
  omega

theorem traffic (u : UnitNet c s t) (F : Feasible c s t f) :
    (∑ i, ∑ j, pos f i j) ≤ 2*n := by
  calc
    _ ≤ ∑ i : Fin n, (1 + if i=s then (n:ℤ) else 0) := by
      apply sum_le_sum
      intro i _
      split
      next h =>
        subst i
        have b := sum_le_sum (s:=univ) (fun j _ =>
          show pos f s j ≤ 1 from max_le (by decide) ((F.1 s j).2.trans (u.cap s j).2))
        simp at b
        omega
      next h => simpa using row u F i h
    _ = _ := by simp [sum_add_distrib]; ring

theorem pair (F : Feasible c s t f) (d : Fin n → ℤ) :
    ∑ i, ∑ j, f i j * (d j-d i) = 2*(d t - d s)*div f s := by
  have z : ∑ i, ∑ j, f i j * (d j-d i) = ∑ i, 2*(d t-d i)*div f i := by
    have e : ∑ i, ∑ j, f i j * (d j-d t) = ∑ i, ∑ j, f i j * (d t-d i) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [(F.1 j i).1]; ring
    have r : ∑ i, ∑ j, f i j * (d j-d i) =
        (∑ i, ∑ j, f i j * (d j-d t)) + ∑ i, ∑ j, f i j * (d t-d i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [r,e,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_mul]; unfold div; ring
  rw [z,sum_eq_single s]
  · intro i _ h
    by_cases a : i=t
    · simp [a]
    simp [F.2 i h a]
  · simp

theorem gap (u : UnitNet c s t) (F : Feasible c s t f) (G : Feasible c s t g) :
    (dist c f s t : ℤ)*(div g s-div f s) ≤ 4*n := by
  let d := fun i => (dist c f s i:ℤ)
  have edge (i j : Fin n) :
      g i j * (d j-d i) - f i j * (d j-d i) ≤
        (pos g i j + pos f j i) + (pos g j i + pos f i j) := by
    have a := (F.1 i j).1
    have b := (G.1 i j).1
    unfold pos
    by_cases e : f i j < g i j
    · have w : d j ≤ d i+1 := by
        unfold d; exact_mod_cast residual_step (s:=s) (e.trans_le (G.1 i j).2)
      have z : (g i j-f i j)*(d j-d i) ≤ g i j-f i j :=
        mul_le_of_le_one_right (by omega) (by omega)
      rw [sub_mul] at z; omega
    by_cases h : g i j < f i j
    · have w : d i ≤ d j+1 := by
        have r : f j i < c j i := lt_of_lt_of_le (by omega) (G.1 j i).2
        unfold d; exact_mod_cast residual_step (s:=s) r
      have z : (f i j-g i j)*(d i-d j) ≤ f i j-g i j :=
        mul_le_of_le_one_right (by omega) (by omega)
      rw [show (f i j-g i j)*(d i-d j)=g i j * (d j-d i)-f i j * (d j-d i) by ring] at z
      omega
    rw [show f i j=g i j by omega,sub_self]; omega
  have b := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => edge i j))
  simp only [sum_sub_distrib,sum_add_distrib,pair F,pair G,
    sum_comm (f:=fun i j => pos f j i),sum_comm (f:=fun i j => pos g j i)] at b
  have eq : d s = 0 := by simp [d,base_dist]
  rw [eq] at b
  change d t*(div g s-div f s) ≤ _
  linarith [traffic u F,traffic u G]

variable {d : Dist n} {q : Rows n} {a k : ℕ}

theorem gain (F : Feasible c s t f) (st : s ≠ t) (w : Covers c f d s q)
    (z : Block c d s t f q g a k) :
    div f s + a ≤ div g s ∧ (a=0 → f=g) := by
  induction z with
  | stop => simp
  | @more f g h q r v a b k x l _ ih =>
    have u := search F (top F st) w x
    have p := u.result.resolve_left (fun d => l.ne' d.1)
    obtain ⟨G,y,_⟩ := progress F st p
    have i := (ih G (retained F G y u.saved)).1
    have e : div g s = div f s+v := by simp [p.bal,st]
    exact ⟨by omega,by simp⟩

def bound (c : Mat n) := 4*(support c).card + 8*n + 1

theorem phase (u : UnitNet c s t) (F : Feasible c s t f) (l : dist c f s t < n)
    (z : Block c (dist c f s) s t f (support c) g a k) :
    Feasible c s t g ∧ div f s + 1 ≤ div g s ∧
    dist c f s t < dist c g s t ∧ k ≤ bound c := by
  obtain ⟨G,h,b,_⟩ := Blocking.increase F u.sep l z
  have w : Covers c f (dist c f s) s (support c) := fun _ _ _ p => supported F p
  have p := (blocking F u.sep w z).2.2.2.2
  obtain ⟨r,e⟩ := gain F u.sep w z
  have l : 0 < a := Nat.pos_of_ne_zero (fun x => h.ne (by rw [e x]))
  have q : dist c f s t * a ≤ 4*n := by
    have y := mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ div g s-div f s by omega)
      (show (0:ℤ) ≤ dist c f s t by omega)
    exact_mod_cast y.trans (gap u F G)
  refine ⟨G,by omega,h,?_⟩
  unfold bound; nlinarith

theorem stages (u : UnitNet c s t) (F : Feasible c s t f) (z : Run c s t f g a k) :
    Feasible c s t g ∧ div f s + a ≤ div g s ∧ k ≤ a*bound c := by
  induction z with
  | done => simp [F]
  | next b r _ ih =>
    obtain ⟨G,m,_,l⟩ := phase u F b r
    obtain ⟨A,e,w⟩ := ih G
    exact ⟨A,by omega,by rw [Nat.succ_mul]; omega⟩

theorem phases (u : UnitNet c s t) (F : Feasible c s t f) (z : Run c s t f g a k) :
    a + min (dist c f s t) (2*(n.sqrt+1)) ≤ 4*n.sqrt+3 := by
  induction z with
  | done => omega
  | @next f g h a b k j x p r ih =>
    obtain ⟨G,_,l,_⟩ := phase u F x p
    by_cases e : dist c f s t < 2*(n.sqrt+1)
    · specialize ih G; omega
    obtain ⟨H,m,_⟩ := stages u F (Run.next x p r)
    have w : dist c f s t * (a+1) ≤ 4*n := by
      have i := mul_le_mul_of_nonneg_left (show ((a+1:ℕ):ℤ) ≤ div h s-div f s by omega)
        (show (0:ℤ) ≤ dist c f s t by omega)
      exact_mod_cast i.trans (gap u F H)
    by_contra! z
    have v : 2*(n.sqrt+1) ≤ a+1 := by omega
    nlinarith only [Nat.mul_le_mul (le_of_not_gt e) v,w,Nat.lt_succ_sqrt n]

theorem hk (u : UnitNet c s t) (z : Run c s t (fun _ _ => 0) g a k) :
    Optimal c s t (answer c g s) ∧ a ≤ 4*n.sqrt+2 ∧
    work c a k ≤ (4*n.sqrt+3)*(n+(support c).card+bound c) := by
  have F : Feasible c s t (fun _ _ => 0) := by
    exact ⟨fun i j => ⟨by simp,(u.cap i j).1⟩,by simp [div]⟩
  obtain ⟨o,_,_⟩ := scope F u.sep z
  have m := (stages u F z).2.2
  have l := phases u F z
  have b : dist c (fun _ _ => 0) s t ≠ 0 := fun e => u.sep (zero_level e).symm
  have d : a ≤ 4*n.sqrt+2 := by omega
  rw [work,Nat.mul_add _ (n+_)]
  exact ⟨o,d,Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (m.trans (Nat.mul_le_mul_right _ (by omega)))⟩

open Bipartite
variable {m : ℕ}

theorem board (b : Board n m) : UnitNet (cap b) 0 1 := by
  refine ⟨by simp, fun i j => ⟨Network.nonneg b i j,?_⟩,Network.from_sink b,?_⟩
  · simp [cap]; split <;> omega
  intro i h l
  by_cases d : i.val < n+2
  · right
    rw [sum_eq_single 0]
    · simp [cap]; split <;> omega
    · intro j _ e
      simp [cap,e,l,Nat.not_le.mpr d]
    · simp
  left
  rw [sum_eq_single 1]
  · simp [cap,h,le_of_not_gt d]
  · intro j _ e
    simp [cap,h,e,d]
  · simp

theorem matching (b : Board n m) {f : Mat (n+m+2)}
    (z : Run (cap b) 0 1 (fun _ _ => 0) f a k) :
    Valid b (Network.picks f) ∧
    (∀ y, Valid b y → count y ≤ count (Network.picks f)) ∧
    a ≤ 4*(n+m+2).sqrt+2 ∧
    work (cap b) a k ≤ (4*(n+m+2).sqrt+3)*(n+m+2+(support (cap b)).card+bound (cap b)) := by
  obtain ⟨⟨F,S,T,_,_⟩,r,w⟩ := hk (board b) z
  have v : Valid b (Network.picks f) := Network.valid F
  have e := (Network.count_eq F).trans T
  have u := Network.covers (e.ge.trans (Int.ofNat_le.mpr (v.bound.trans (min_le_left _ _))))
  have o := Int.ofNat_inj.mp (e.trans (Network.cut_size S u))
  exact ⟨v,fun _ h => (weak h u).trans_eq o.symm,r,w⟩

end AlgorithmAnalysis.UnitNetwork
