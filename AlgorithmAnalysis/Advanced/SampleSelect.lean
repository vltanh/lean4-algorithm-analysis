module
public import AlgorithmAnalysis.Advanced.Five
public import Mathlib.Tactic.Ring

/-! Two sampled pivots for selection. The median rank is zero based.
A linear fallback protects both sample misses and short samples.
All sample and final selections use the verified five-group routine. -/
@[expose] public noncomputable section
namespace AlgorithmAnalysis.SampleSelect
open Finset Five

def select (s : Keys) (i : ℕ) (h : i < s.card) :=
  Classical.choose (Five.terminate s i h)
def price (s : Keys) (i : ℕ) (h : i < s.card) :=
  Classical.choose (Classical.choose_spec (Five.terminate s i h))

theorem spec (s : Keys) (i : ℕ) (h : i < s.card) :
    Ranked s i (select s i h) ∧ price s i h + 3 ≤ 30*s.card :=
  verified (Classical.choose_spec (Classical.choose_spec (Five.terminate s i h)))

def pos (s : Keys) (x : ℕ) := (left s x).card

variable {s v : Keys} {x y k i j q d : ℕ}

theorem order (u : x ∈ s) (l : x < y) : pos s x < pos s y := by
  apply card_lt_card
  constructor
  · intro z m; simp [left] at *; grind
  · exact fun m => (lt_irrefl x) (mem_filter.mp (m (mem_filter.mpr ⟨u,l⟩))).2

theorem order_iff (u : x ∈ s) (b : y ∈ s) : pos s x < pos s y ↔ x < y := by
  refine ⟨fun e => ?_, order u⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact h
  · omega
  · exact (e.not_ge (order b h).le).elim

def below (s : Keys) (i : ℕ) := s.filter (fun x => pos s x < i)

theorem before (s : Keys) (i : ℕ) (l : i < s.card) :
    (below s i).card = i := by
  obtain ⟨x,b,e⟩ := Five.rank s i l
  have z : below s i = left s x := by
    ext y
    simp only [below,left,mem_filter]
    exact and_congr_right fun m => by rw [←e]; exact order_iff m b
  rw [z,e]

theorem relate (m : v ⊆ s) (h : Ranked v j x) :
    pos s x < i ↔ j < (v ∩ below s i).card := by
  constructor
  · intro b
    rw [← h.2]
    apply card_lt_card
    constructor
    · intro z l
      obtain ⟨a,d⟩ := mem_filter.mp l
      exact mem_inter.mpr ⟨a,mem_filter.mpr ⟨m a,(order (m a) d).trans b⟩⟩
    exact fun u => (lt_irrefl x)
      (mem_filter.mp (u (mem_inter.mpr ⟨h.1,mem_filter.mpr ⟨m h.1,b⟩⟩))).2
  · intro e
    by_contra! b
    have z : v ∩ below s i ⊆ left v x := by
      intro y hy
      obtain ⟨r,l⟩ := mem_inter.mp hy
      obtain ⟨a,d⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨r,(order_iff a (m h.1)).mp (d.trans_le b)⟩
    exact e.not_ge ((card_le_card z).trans_eq h.2)

def middle (s : Keys) (x y : ℕ) := left (right s x) y

theorem gap (u : x ∈ s) (l : x < y) :
    pos s x + 1 + (middle s x y).card = pos s y := by
  have v : x ∈ left s y := mem_filter.mpr ⟨u,l⟩
  have p := partition v
  rw [show left (left s y) x = left s x by ext; simp [left]; grind,
    show right (left s y) x = middle s x y by ext; simp [left,right,middle]; grind] at p
  unfold pos; omega

def finish (s : Keys) (k x y : ℕ) (h : k < s.card) : ℕ × ℕ :=
  if g : pos s x < k ∧ k-pos s x-1 < (middle s x y).card then
    (select (middle s x y) (k-pos s x-1) g.2,price (middle s x y) (k-pos s x-1) g.2)
  else (select s k h,price s k h)

def sample (s v : Keys) (k i j : ℕ) (h : k < s.card) : ℕ × ℕ :=
  if m : i < v.card ∧ j < v.card then
    let a := select v i m.1
    let b := select v j m.2
    let r := finish s k a b h
    (r.1,price v i m.1 + price v j m.2 + s.card + (right s a).card + r.2)
  else (select s k h,price s k h)

theorem sound (m : v ⊆ s) (i j : ℕ) (h : k < s.card) :
    Ranked s k (sample s v k i j h).1 ∧ (sample s v k i j h).2 ≤ 92*s.card := by
  have l := card_le_card m
  have b := spec _ _ h
  rw [sample]
  split
  · next e =>
    obtain ⟨u,w⟩ := spec v i e.1
    obtain ⟨p,n⟩ := spec v j e.2
    have t := partition (m u.1)
    dsimp only
    unfold finish
    split
    · next a =>
      obtain ⟨g,f⟩ := spec _ _ a.2
      have c : (middle s (select v i e.1) (select v j e.2)).card ≤ s.card :=
        card_le_card ((filter_subset _ _).trans (filter_subset _ _))
      exact ⟨lift_right (m u.1) a.1 (lift_left g),by dsimp; omega⟩
    · exact ⟨b.1,by dsimp; omega⟩
  · exact ⟨b.1,by dsimp; omega⟩

structure Plan (n q d : ℕ) : Prop where
  many : 16 ≤ q
  big : 2*q*q ≤ d
  fit : q*(q*d) ≤ n
  concentration : n ≤ d*d

theorem choose (n q : ℕ) (l : 16 ≤ q) (h : 2*q^4 ≤ n) :
    Plan n q (n/(q*q)) := by
  let d := n/(q*q)
  have b : 0 < q*q := by positivity
  have p : 2*q*q ≤ d := (Nat.le_div_iff_mul_le b).mpr (by nlinarith)
  have m : n < (d+1)*(q*q) := (Nat.div_lt_iff_lt_mul b).mp (Nat.lt_succ_self _)
  refine ⟨l,p,by rw [←mul_assoc,mul_comm]; exact Nat.div_mul_le_self _ _,?_⟩
  change n ≤ d*d
  have e : q*q ≤ d := by nlinarith
  nlinarith [Nat.mul_le_mul_left d p]

variable {n : ℕ}

def lower (k q d : ℕ) := k/q-2*d
def upper (k q d : ℕ) := k/q+2*d
def close (q d : ℕ) (v u : Keys) :=
  q*(v ∩ u).card < u.card+q*d ∧ u.card < q*(v ∩ u).card + q*d

def good (s v : Keys) (k q d : ℕ) :=
  close q d v (below s (k-4*(q*d))) ∧ close q d v (below s k) ∧
  close q d v (below s (k+4*(q*d))) ∧ close q d v s

theorem bounds (w : Plan s.card q d) (h : k=s.card/2) (a : good s v k q d) (m : v ⊆ s) :
    lower k q d < (v ∩ below s k).card ∧
    (v ∩ below s (k-4*(q*d))).card ≤ lower k q d ∧
    (v ∩ below s k).card < upper k q d ∧
    upper k q d < (v ∩ below s (k+4*(q*d))).card ∧ q*v.card ≤ 2*s.card := by
  have l := w.many
  have b := w.big
  have z : 1 ≤ d := by nlinarith
  have p : 0 < q := by omega
  have e : q ≤ q*d := by nlinarith
  have x : 16*(q*d) ≤ s.card := (Nat.mul_le_mul_right _ l).trans w.fit
  unfold good close at a
  rw [before _ _ (by omega),before _ _ (by omega),before _ _ (by omega),
    inter_eq_left.mpr m] at a
  have r := Nat.mod_lt k p
  have y := Nat.mod_add_div k q
  have f : 2*d ≤ k/q := (Nat.le_div_iff_mul_le p).mpr (by rw [mul_assoc,mul_comm d]; omega)
  have u : q*lower k q d = q*(k/q)-2*(q*d) := by
    rw [lower,Nat.mul_sub_left_distrib]; congr 1; ring
  have j : q*upper k q d = q*(k/q)+2*(q*d) := by unfold upper; ring
  refine ⟨?_,?_,?_,?_,by omega⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le q); omega
  · exact le_of_mul_le_mul_left (by omega) p
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le q); omega
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le q); omega

def median (s v : Keys) (q d : ℕ) (h : s.card/2 < s.card) :=
  sample s v (s.card/2) (lower (s.card/2) q d) (upper (s.card/2) q d) h

theorem fast (w : Plan s.card q d) (h : k=s.card/2) (a : good s v k q d) (m : v ⊆ s)
    (p : k < s.card) :
    2*q*(sample s v k (lower k q d) (upper k q d) p).2 ≤ 3*q*s.card+728*s.card := by
  obtain ⟨r,l,b,t,z⟩ := bounds w h a m
  have c : lower k q d < v.card := r.trans_le (card_le_card inter_subset_left)
  have e : upper k q d < v.card := t.trans_le (card_le_card inter_subset_left)
  rw [sample,dite_eq_left ⟨c,e⟩]
  let x := select v (lower k q d) c
  let y := select v (upper k q d) e
  obtain ⟨i,g⟩ := spec v _ c
  obtain ⟨j,f⟩ := spec v _ e
  have h₁ : pos s x < k := (relate m i).mpr r
  have h₂ : k-4*(q*d) ≤ pos s x := le_of_not_gt (fun u => l.not_gt ((relate m i).mp u))
  have h₃ : k ≤ pos s y := le_of_not_gt (fun u => b.le.not_gt ((relate m j).mp u))
  have h₄ : pos s y < k+4*(q*d) := (relate m j).mpr t
  have h₅ := gap (m i.1) ((order_iff (m i.1) (m j.1)).mp (h₁.trans_le h₃))
  have h₆ : pos s x + (right s x).card + 1 = s.card := partition (m i.1)
  change pos s x + 1 + (middle s x y).card = pos s y at h₅
  have gt : k < pos s y := by
    by_contra! r
    have e : pos s y = k := by omega
    have z : v ∩ below s k = left v y := by
      ext z
      simp only [below,left,mem_inter,mem_filter]
      refine and_congr_right fun p => ?_
      rw [←e, and_iff_right (m p)]
      exact order_iff (m p) (m j.1)
    rw [z] at b
    exact b.not_ge j.2.ge
  have H : k-pos s x-1 < (middle s x y).card := by omega
  dsimp only
  rw [finish,dite_eq_left ⟨h₁,H⟩]
  have u := (spec _ _ H).2
  dsimp only
  have C : (middle s x y).card ≤ 8*(q*d) := by omega
  have G := Nat.mul_le_mul_left q (show 2*(price v _ c + price v _ e + s.card +
      (right s x).card + price _ _ H) ≤ 3*s.card+120*v.card+488*(q*d) by omega)
  have F := w.fit
  unfold x y at *
  nlinarith

def bit (v : Keys) (x : ℕ) : ℤ := if x ∈ v then 1 else 0
def noise (q : ℕ) (v : Keys) (x : ℕ) := (q:ℤ)*bit v x-1

variable {H : Type} [Fintype H] {draw : H → Keys}

structure Law (s : Keys) (q : ℕ) (draw : H → Keys) : Prop where
  sub : ∀ h, draw h ⊆ s
  marginal : ∀ x ∈ s, (q:ℤ)*(∑ h, bit (draw h) x) = Fintype.card H
  joint : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    (q:ℤ)^2*(∑ h, bit (draw h) x * bit (draw h) y) ≤ Fintype.card H

theorem covariance (w : Law s q draw) (a : x ∈ s) (b : y ∈ s) :
    (∑ h, noise q (draw h) x * noise q (draw h) y) ≤
    if x=y then (q:ℤ)*Fintype.card H else 0 := by
  have t (h : H) : noise q (draw h) x * noise q (draw h) y =
      (q:ℤ)^2*(bit (draw h) x * bit (draw h) y) -
        q*bit (draw h) x - q*bit (draw h) y + 1 := by unfold noise; ring
  simp only [t,sum_add_distrib,sum_sub_distrib,←mul_sum,w.marginal _ a,w.marginal _ b,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  split
  · next e =>
    subst y
    have u (h : H) : bit (draw h) x * bit (draw h) x = bit (draw h) x := by
      unfold bit; split <;> simp
    simp only [u,pow_two,mul_assoc,w.marginal x a]
    omega
  · next e => linarith [w.joint _ a _ b e]

def diff (q : ℕ) (v u : Keys) := (q:ℤ)*(v ∩ u).card - u.card

theorem variance (w : Law s q draw) {u : Keys} (m : u ⊆ s) :
    (∑ h, diff q (draw h) u ^ 2) ≤ (s.card:ℤ)*(q*Fintype.card H) := by
  have e (v : Keys) : diff q v u = ∑ x ∈ u, noise q v x := by
    simp only [noise,sum_sub_distrib,←mul_sum,bit,sum_boole,sum_const,nsmul_eq_mul,mul_one]
    have eq : u.filter (· ∈ v) = v ∩ u := by ext; simp [and_comm]
    rw [eq]; rfl
  have expand (v : Keys) : diff q v u ^ 2 = ∑ x ∈ u, ∑ y ∈ u, noise q v x * noise q v y := by
    rw [e,pow_two,sum_mul]; exact sum_congr rfl (fun i _ => mul_sum _ _ _)
  simp only [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ u, ∑ y ∈ u, if x=y then (q:ℤ)*Fintype.card H else 0 := by
      apply sum_le_sum
      intro x a
      rw [sum_comm]
      exact sum_le_sum fun y b => covariance w (m a) (m b)
    _ = (u.card:ℤ)*(q*Fintype.card H) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card m) (by positivity)

open Classical in
def bad (s v : Keys) (k q d : ℕ) : ℤ := if good s v k q d then 0 else 1

theorem markov (w : Plan s.card q d) (v : Keys) (k : ℕ) :
    (s.card:ℤ)*q^2 * bad s v k q d ≤
      (diff q v (below s (k-4*(q*d))))^2 + (diff q v (below s k))^2 +
      (diff q v (below s (k+4*(q*d))))^2 + (diff q v s)^2 := by
  have z (u : Keys) (e : ¬close q d v u) :
      (s.card:ℤ)*q^2 ≤ diff q v u ^ 2 := by
    have l : (s.card:ℤ) ≤ (d:ℤ)*d := by exact_mod_cast w.concentration
    have b : (s.card:ℤ)*q^2 ≤ ((q:ℤ)*d)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (q:ℤ))]
    apply b.trans
    unfold close at e
    unfold diff
    push Not at e
    by_cases u₁ : q*(v ∩ u).card < u.card+q*d
    · have r : (u.card:ℤ) ≥ (q:ℤ)*(v ∩ u).card+q*d := by exact_mod_cast e u₁
      rw [← neg_sq (_ - _)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · have r : (q:ℤ)*(v ∩ u).card ≥ u.card+(q:ℤ)*d := by exact_mod_cast le_of_not_gt u₁
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold bad
  split
  · simp; positivity
  · next e =>
    rw [mul_one]
    unfold good at e
    simp only [not_and_or] at e
    rcases e with e|e|e|e <;> nlinarith [z _ e]

theorem rare (p : Law s q draw) (w : Plan s.card q d) (l : 0 < s.card) (k : ℕ) :
    (q:ℤ)*(∑ h, bad s (draw h) k q d) ≤ 4*Fintype.card H := by
  have b (i : ℕ) := variance p (u:=below s i) (filter_subset _ _)
  have e := sum_le_sum (s:=univ) (fun h _ => markov w (draw h) k)
  simp only [sum_add_distrib,←mul_sum] at e
  have u := variance p (u:=s) (Finset.Subset.refl _)
  have v : 0 < q := lt_of_lt_of_le (by decide) w.many
  apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℤ)*q by positivity)
  linarith only [e,u,b (k-4*(q*d)),b k,b (k+4*(q*d))]

theorem high_probability (p : Law s q draw) (w : Plan s.card q d) (l : s.card/2 < s.card) :
    ∃ events : H → ℤ, (q:ℤ)*(∑ h, events h) ≤ 4*Fintype.card H ∧
      ∀ h, (events h=0 ∧ 2*q*(median s (draw h) q d l).2 ≤ 3*q*s.card+728*s.card) ∨
        events h=1 := by
  refine ⟨fun h => bad s (draw h) (s.card/2) q d, rare p w (by omega) _,fun h => ?_⟩
  by_cases a : good s (draw h) (s.card/2) q d
  · exact .inl ⟨by simp [bad,a],fast w rfl a (p.sub h) l⟩
  exact .inr (by simp [bad,a])

theorem expected (p : Law s q draw) (w : Plan s.card q d) (l : s.card/2 < s.card) :
    (2:ℤ)*q*(∑ h, ((median s (draw h) q d l).2:ℤ)) ≤
      (3*(q:ℤ)+1464)*s.card*Fintype.card H := by
  obtain ⟨f,b,e⟩ := high_probability p w l
  have u (h : H) : (2:ℤ)*q*(median s (draw h) q d l).2 ≤
      (3*(q:ℤ)+728)*s.card + 184*q*s.card*f h := by
    rcases e h with ⟨a,m⟩|a
    · rw [a,mul_zero,add_zero,add_mul]
      exact_mod_cast m
    have z := (sound (p.sub h) (lower (s.card/2) q d) (upper (s.card/2) q d) l).2
    change (median s (draw h) q d l).2 ≤ _ at z
    have i : (2:ℤ)*q*(median s (draw h) q d l).2 ≤ (2:ℤ)*q*(92*s.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)
    rw [a,mul_one]
    nlinarith [show (0:ℤ) ≤ (3*(q:ℤ)+728)*s.card by positivity]
  have z := sum_le_sum (s:=univ) (fun h _ => u h)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  linarith only [z,mul_le_mul_of_nonneg_left b (show (0:ℤ) ≤ 184*s.card by positivity)]

abbrev Seed (s : Keys) (q : ℕ) := s → Fin q
def retain (s : Keys) (z : Fin q) (h : Seed s q) :=
  s.filter fun x => if p : x ∈ s then h ⟨x,p⟩ = z else False

def permute (x : s) (a b : Fin q) (h : Seed s q) : Seed s q :=
  fun y => if x=y then Equiv.swap a b (h y) else h y

theorem uniform (x : s) (z : Fin q) (g : Seed s q → ℤ)
    (away : ∀ i h, g (permute x z i h) = g h) :
    (q:ℤ)*(∑ h, (if h x = z then (1:ℤ) else 0)*g h) = ∑ h, g h := by
  have r (i : Fin q) : (∑ h, (if h x = z then (1:ℤ) else 0)*g h) =
      ∑ h, (if h x = i then (1:ℤ) else 0)*g h := by
    have iv : Function.Involutive (permute x z i) := by
      intro h; funext y; by_cases e : x=y <;> simp [permute,e]
    refine Fintype.sum_equiv iv.toPerm _ _ (fun h => ?_)
    change _ = (if permute x z i h x = i then (1:ℤ) else 0)*g (permute x z i h)
    rw [away]
    have e : permute x z i h x = i ↔ h x = z := by
      simp [permute,Equiv.swap_apply_def]; grind
    simp [e]
  calc
    _ = ∑ _i : Fin q, ∑ h, (if h x = z then (1:ℤ) else 0)*g h := by simp
    _ = ∑ i : Fin q, ∑ h, (if h x = i then (1:ℤ) else 0)*g h :=
      sum_congr rfl (fun i _ => r i)
    _ = _ := by rw [sum_comm]; simp

theorem independent (s : Keys) (z : Fin q) : Law s q (retain s z) := by
  have e (x) (a : x ∈ s) (h : Seed s q) : bit (retain s z h) x =
      if h ⟨x,a⟩=z then (1:ℤ) else 0 := by simp [bit,retain,a]
  refine ⟨fun _ => filter_subset _ _,?_,?_⟩
  · intro x a
    simpa [e x a] using uniform (s:=s) ⟨x,a⟩ z (fun _ => 1) (by simp)
  intro x a y b l
  have u : (⟨x,a⟩:s) ≠ ⟨y,b⟩ := fun h => l (congrArg Subtype.val h)
  have v := uniform (s:=s) ⟨x,a⟩ z (fun h => bit (retain s z h) y) (by
    intro i h; simp [e y b,permute,u])
  simp only [e x a,pow_two,mul_assoc,v]
  exact le_of_eq (by simpa [e y b] using uniform (s:=s) ⟨y,b⟩ z (fun _ => 1) (by simp))

def scale (n : ℕ) := Nat.findGreatest (fun j => 2*j^4 ≤ n) n

theorem diverges (l : q ≤ n) (h : 2*q^4 ≤ n) : q ≤ scale n := Nat.le_findGreatest l h

theorem finite (l : 16 ≤ s.card) (h : 2*16^4 ≤ s.card) (p : s.card/2 < s.card) :
    let q := scale s.card
    let d := s.card/(q*q)
    ∃ z : Fin q,
      (∀ h : Seed s q, Ranked s (s.card/2) (median s (retain s z h) q d p).1) ∧
      (2:ℤ)*q*(∑ h, ((median s (retain s z h) q d p).2:ℤ)) ≤
        (3*(q:ℤ)+1464)*s.card*Fintype.card (Seed s q) := by
  let q := scale s.card
  have a : 16 ≤ q := diverges l h
  have b : 2*q^4 ≤ s.card := Nat.findGreatest_spec (P:=fun j => 2*j^4 ≤ s.card) l h
  let z : Fin q := ⟨0,by omega⟩
  have w := independent s z
  exact ⟨z,fun i => (sound (w.sub i) _ _ p).1,expected w (choose _ _ a b) p⟩

end AlgorithmAnalysis.SampleSelect
