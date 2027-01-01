module
public import AlgorithmAnalysis.Sequences.Radix
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! DC3 over positive symbols with zero padding. Each residue track
includes an all-zero triple, so reading into the next track cannot
decide any comparison between distinct original sampled suffixes. -/
@[expose] public section
namespace AlgorithmAnalysis.Difference
open Finset
open scoped Classical
abbrev Text := ℕ → ℕ
variable {x r : Text} {i j k l n B : ℕ}

def Input (x : Text) (n B : ℕ) := 1<B ∧ ∀ i, x i < B ∧ (0<x i ↔ i<n)
def Lt (x : Text) (i j : ℕ) :=
  ∃ k, x (i+k)<x (j+k) ∧ ∀ l<k, x (i+l)=x (j+l)

theorem trans (a : Lt x i j) (b : Lt x j k) : Lt x i k := by
  obtain ⟨p,h,t⟩ := a
  obtain ⟨q,g,u⟩ := b
  refine ⟨min p q,?_,fun l e => (t l (by omega)).trans (u l (by omega))⟩
  rcases lt_trichotomy p q with z|rfl|z
  · rw [min_eq_left z.le,← u _ z]; exact h
  · simpa using h.trans g
  rw [min_eq_right z.le,t _ z]; exact g

theorem irr : ¬Lt x i i := by rintro ⟨j,h,_⟩; exact (lt_irrefl _) h

theorem step : Lt x i j ↔ x i<x j ∨ x i=x j ∧ Lt x (i+1) (j+1) := by
  constructor
  · rintro ⟨_|k,h,b⟩
    · exact .inl h
    exact .inr ⟨b 0 (by omega),k,by simpa [Nat.add_assoc,Nat.add_comm 1] using h,
      fun l p => by simpa [Nat.add_assoc,Nat.add_comm 1] using b (l+1) (by omega)⟩
  rintro (e|⟨e,k,h,b⟩)
  · exact ⟨0,e,by simp⟩
  refine ⟨k+1,by simpa [Nat.add_assoc,Nat.add_comm 1] using h,?_⟩
  rintro (_|l) p
  · exact e
  simpa [Nat.add_assoc,Nat.add_comm 1] using b l (by omega)

theorem active (u : Input x n B) (h : Lt x i j) : j<n := by
  obtain ⟨k,p,_⟩ := h
  have := ((u.2 (j+k)).2.mp (by omega)); omega

theorem empty (u : Input x n B) (a : n≤i) (b : j<n) : Lt x i j := by
  apply step.mpr; left; have := (u.2 i).2; have := (u.2 j).2; omega

theorem total (u : Input x n B) (a : i<n) (b : j<n) :
    Lt x i j ∨ i=j ∨ Lt x j i := by
  by_cases z : i=j
  · exact .inr (.inl z)
  have e : ∃ d, x (i+d)≠x (j+d) := by
    refine ⟨n-1+1-max i j,?_⟩
    have := (u.2 (i+(n-1+1-max i j))).2
    have := (u.2 (j+(n-1+1-max i j))).2
    omega
  have h : ∀ l<Nat.find e, x (i+l)=x (j+l) := fun l f => by
    exact not_not.mp (Nat.find_min e f)
  rcases lt_or_gt_of_ne (Nat.find_spec e) with m|m
  · exact .inl ⟨_,m,h⟩
  exact .inr (.inr ⟨_,m,fun _ a => (h _ a).symm⟩)

def triple (x : Text) (B i : ℕ) := (x i*B+x (i+1))*B+x (i+2)

theorem pack {a b c d : ℕ} (v : b<B) (w : d<B) :
    (a*B+b<c*B+d ↔ a<c ∨ a=c ∧ b<d) ∧
    (a*B+b=c*B+d ↔ a=c ∧ b=d) := by
  rcases lt_trichotomy a c with l|rfl|l
  · have := Nat.mul_le_mul_right B l; rw [Nat.succ_mul] at this; omega
  · omega
  have := Nat.mul_le_mul_right B l; rw [Nat.succ_mul] at this; omega

theorem triple_bound (u : Input x n B) (i : ℕ) : triple x B i < B^3 := by
  have pair := (pack (a:=x i) (c:=B) (u.2 (i+1)).1 (d:=0) (by have := u.1; omega)).1.mpr
    (.inl (u.2 i).1)
  have r := (pack (a:=x i*B+x (i+1)) (c:=B*B+0) (u.2 (i+2)).1 (d:=0)
    (by have := u.1; omega)).1.mpr (.inl pair)
  unfold triple; convert r using 1; ring

theorem groups (u : Input x n B) (i j : ℕ) :
    Lt x i j ↔ triple x B i < triple x B j ∨
      triple x B i = triple x B j ∧ Lt x (i+3) (j+3) := by
  have a := pack (a:=x i) (c:=x j) (u.2 (i+1)).1 (u.2 (j+1)).1
  have b := pack (a:=x i*B+x (i+1)) (c:=x j*B+x (j+1)) (u.2 (i+2)).1 (u.2 (j+2)).1
  unfold triple
  rw [b.1,b.2,a.1,a.2,step,step (i:=i+1),step (i:=i+2)]
  simp only [Nat.add_assoc]; grind only

/-- Rank of the first occurrence of an equal-key run in sorted order,
one based. Out-of-text indices have rank zero. -/
noncomputable def number (R : ℕ → ℕ → Prop) (m i : ℕ) :=
  if i<m then ((range m).filter fun j => R j i).card+1 else 0

theorem range_number (R : ℕ → ℕ → Prop) (m i : ℕ) :
    number R m i ≤ m+1 ∧ (0<number R m i ↔ i<m) := by
  have h := card_le_card (filter_subset (fun j => R j i) (range m))
  rw [card_range] at h
  unfold number; split <;> omega

theorem earlier {R : ℕ → ℕ → Prop}
    (h : ∀ {a b c}, R a b → R b c → R a c) (f : ∀ a, ¬R a a)
    (l : i<n) (p : j<n) (e : R i j) : number R n i < number R n j := by
  unfold number; rw [ite_eq_left l,ite_eq_left p]
  apply Nat.succ_lt_succ
  apply card_lt_card
  refine ⟨fun k b => ?_,fun z => f i (mem_filter.mp (z (mem_filter.mpr ⟨mem_range.mpr l,e⟩))).2⟩
  exact mem_filter.mpr ⟨(mem_filter.mp b).1,h (mem_filter.mp b).2 e⟩

def stride (n : ℕ) := n/3+2
def len (n : ℕ) := 2*stride n
def code (n i : ℕ) := if i%3=1 then i/3 else stride n+i/3
def place (n k : ℕ) := if k<stride n then 3*k+1 else 3*(k-stride n)+2
def raw (x : Text) (n B k : ℕ) := triple x B (place n k)
noncomputable def reduce (x : Text) (n B : ℕ) :=
  number (fun i j => raw x n B i < raw x n B j) (len n)

theorem valid (x : Text) (n B : ℕ) : Input (reduce x n B) (len n) (len n+2) := by
  exact ⟨by omega,fun i => ⟨Nat.lt_succ_of_le (range_number _ _ i).1,(range_number _ _ i).2⟩⟩


theorem location (h : i<n+3) (l : i%3 ≠ 0) :
    code n i<len n ∧ place n (code n i)=i ∧ code n (i+3)=code n i+1 := by
  unfold len place code stride
  split_ifs <;> omega

theorem transfer {i j : ℕ} (u : Input x n B) (l : i%3≠0) (v : j%3≠0) (a : i<n+3) (z : Lt x i j) :
    Lt (reduce x n B) (code n i) (code n j) := by
  have g := active u z
  obtain ⟨e,p,h⟩ := location a l
  obtain ⟨q,r,b⟩ := location (show j<n+3 by omega) v
  apply step.mpr
  rw [groups u] at z
  rcases z with f|⟨f,t⟩
  · left
    exact earlier (R:=fun i j => raw x n B i < raw x n B j) (fun i j => i.trans j)
      (fun _ => lt_irrefl _) e q (by simp [raw,p,r,f])
  have y : i<n := by
    by_contra! d
    have := (u.2 i).2
    have := (u.2 (i+1)).2
    have := (u.2 (i+2)).2
    unfold triple at f
    rw [show x i=0 by omega,show x (i+1)=0 by omega,show x (i+2)=0 by omega] at f
    have m := (u.2 j).2.mpr g
    have w := Nat.mul_pos m (lt_trans (by decide : 0<1) u.1)
    have w' := Nat.mul_pos (Nat.add_pos_left w (x (j+1))) (lt_trans (by decide : 0<1) u.1)
    simp only [Nat.zero_mul,Nat.zero_add] at f; omega
  right
  refine ⟨?_,?_⟩
  · simp only [reduce,number,ite_eq_left e,ite_eq_left q,raw,p,r,f]
  rw [← h,← b]
  exact transfer u (by omega) (by omega) (by omega) t
termination_by n-j
decreasing_by omega

noncomputable def ranks (x : Text) (n : ℕ) := number (Lt x) n
theorem rank_lt (u : Input x n B) :
    ranks x n i < ranks x n j ↔ Lt x i j := by
  by_cases v : j<n
  · by_cases l : i<n
    · rcases total u l v with a|rfl|b
      · exact iff_of_true (earlier (R:=Lt x) trans (fun _ => irr) l v a) a
      · exact iff_of_false (lt_irrefl _) irr
      exact iff_of_false (not_lt.mpr (earlier (R:=Lt x) trans (fun _ => irr) v l b).le)
        (fun a => irr (trans a b))
    have g := (range_number (Lt x) n j).2.mpr v
    exact iff_of_true (by unfold ranks; unfold number at *; rw [ite_eq_right l]; exact g)
      (empty u (by omega) v)
  have e := (range_number (Lt x) n j).2.not.mpr v
  exact iff_of_false (by unfold ranks; omega) (fun h => v (active u h))

noncomputable def sample (r : Text) (n i : ℕ) := if i<n then r (code n i) else 0

theorem sampled (u : Input x n B) (l : i%3≠0) (v : j%3≠0) :
    sample (ranks (reduce x n B) (len n)) n i <
      sample (ranks (reduce x n B) (len n)) n j ↔ Lt x i j := by
  unfold sample
  split_ifs
  next a b =>
    rw [rank_lt (valid x n B)]
    rcases total u a b with z|rfl|z
    · exact iff_of_true (transfer u l v (by omega) z) z
    · exact iff_of_false irr irr
    exact iff_of_false (fun h => irr (trans h (transfer u v l (by omega) z)))
      (fun h => irr (trans h z))
  next _ e => exact iff_of_false (by omega) (fun h => e (active u h))
  next e f =>
    exact iff_of_true ((range_number _ _ _).2.mpr (location (show j<n+3 by omega) v).1)
      (empty u (by omega) f)
  next _ e => exact iff_of_false (by omega) (fun h => e (active u h))


noncomputable def le (x : Text) (i j : ℕ) := decide (¬Lt x j i)
theorem chain (x : Text) (i j k : ℕ) : le x i j → le x j k → le x i k := by
  simp only [le,decide_eq_true_eq]
  intro a b h
  obtain ⟨d,m,t⟩ := h
  by_cases v : ∃ s, s<d ∧ x (k+s)≠x (j+s)
  · obtain ⟨v,r⟩ := Nat.find_spec v
    have f : ∀ l<Nat.find (show ∃ s, s<d ∧ x (k+s)≠x (j+s) from by assumption),
        x (k+l)=x (j+l) := by
      intro l y; by_contra e
      exact Nat.find_min _ y ⟨by omega,e⟩
    rcases lt_or_gt_of_ne r with q|q
    · exact b ⟨_,q,f⟩
    exact a ⟨_,q.trans_eq (t _ v),fun l s => (f l s).symm.trans (t l (by omega))⟩
  push Not at v
  by_cases e : x (k+d)<x (j+d)
  · exact b ⟨_,e,v⟩
  exact a ⟨d,by omega,fun l s => (v l s).symm.trans (t l s)⟩

theorem comparable (x : Text) (i j : ℕ) : (le x i j || le x j i) = true := by
  simp only [le,Bool.or_eq_true,decide_eq_true_eq]
  exact or_iff_not_imp_left.mpr fun h z => irr (trans (not_not.mp h) z)

def Sorted (x : Text) (n : ℕ) (s : List ℕ) :=
  s.Perm (List.range n) ∧ s.Pairwise (fun i j => le x i j = true)

noncomputable def inverse (s : List ℕ) := number (fun i j => s.idxOf i<s.idxOf j) s.length

theorem invert {s : List ℕ} (u : Input x n B) (p : Sorted x n s) :
    inverse s=ranks x n := by
  have eq (i j : ℕ) (a : i<n) (b : j<n) : s.idxOf i<s.idxOf j ↔ Lt x i j := by
    have A := List.idxOf_lt_length_iff.mpr (p.1.mem_iff.mpr (List.mem_range.mpr a))
    have C := List.idxOf_lt_length_iff.mpr (p.1.mem_iff.mpr (List.mem_range.mpr b))
    have h := List.pairwise_iff_getElem.mp p.2
    constructor
    · intro l
      have e := h _ _ A C l
      rw [List.getElem_idxOf,List.getElem_idxOf,le,decide_eq_true_eq] at e
      rcases total u a b with q|rfl|q
      · exact q
      · omega
      contradiction
    intro z
    rcases lt_trichotomy (s.idxOf i) (s.idxOf j) with l|l|l
    · exact l
    · have e : i=j := by rw [← List.getElem_idxOf A,← List.getElem_idxOf C]; congr 1
      exact (irr (e ▸ z)).elim
    have e := h _ _ C A l
    rw [List.getElem_idxOf,List.getElem_idxOf,le,decide_eq_true_eq] at e
    contradiction
  funext i
  unfold inverse ranks number
  rw [p.1.length_eq,List.length_range]
  split
  next a =>
    congr 2
    ext j
    simp only [mem_filter,mem_range,and_congr_right_iff]
    exact fun h => eq _ _ h a
  rfl

def zero (i : ℕ) := decide (i%3=0)
def key (x s : Text) (D i : ℕ) := x i*D+s (i+1)
def test (x s : Text) (i j : ℕ) : Prop :=
  x j < x i ∨ x j = x i ∧
    (if j%3=1 then s (j+1)<s (i+1) else
      x (j+1)<x (i+1) ∨ x (j+1)=x (i+1) ∧ s (j+2)<s (i+2))
noncomputable def cmp (x s : Text) (i j : ℕ) := decide (¬test x s i j)

noncomputable def S (x : Text) (n B : ℕ) := sample (ranks (reduce x n B) (len n)) n

theorem cross (u : Input x n B) (l : i%3=0) (_v : j%3≠0) :
    cmp x (S x n B) i j=le x i j := by
  apply Bool.eq_iff_iff.mpr
  rw [cmp,le,decide_eq_true_eq,decide_eq_true_eq]; unfold test S
  rw [step (i:=j)]
  split
  · rw [sampled u (by omega) (by omega)]
  rw [step (i:=j+1),sampled u (by omega) (by omega)]

theorem merge_eq (l r : List ℕ) (a b : ℕ → ℕ → Bool)
    (e : ∀ i∈l, ∀ j∈r, a i j=b i j) : l.merge r a=l.merge r b := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    induction r with
    | nil => simp
    | cons j r yh =>
      rw [List.cons_merge_cons,List.cons_merge_cons,← e _ (by simp) _ (by simp),
        ih _ (fun k v => e _ (by simp [v])),yh (fun k v p g => e _ v _ (by simp [g]))]

def base (n B : ℕ) := len n+B+2
def left (n : ℕ) := (List.range n).filter zero
def right (n : ℕ) := (List.range n).filter (fun i => !zero i)
noncomputable def finish (x s : Text) (n B : ℕ) :=
  let D := base n B
  let l := (Radix.sort D (by unfold D base; omega) (key x s D) (left n) 2).value
  let r := (Radix.sort D (by unfold D base; omega) s (right n) 1).value
  l.merge r (cmp x s)

theorem lists (u : Input x n B) :
    let D := base n B
    let s := S x n B
    (Radix.sort B (by have := u.1; omega) (raw x n B) (List.range (len n)) 3).cost =
      3*(len n+B) ∧
    (Radix.sort D (by unfold D base; omega) (key x s D) (left n) 2).cost +
      (Radix.sort D (by unfold D base; omega) s (right n) 1).cost ≤ 3*(n+D) ∧
    Sorted x n (finish x s n B) := by
  intro D s
  have p : 0<D := by unfold D base; omega
  have e (i : ℕ) : s i < D := by
    have g := (range_number (Lt (reduce x n B)) (len n) (code n i)).1
    unfold s S sample ranks D base
    split <;> omega
  have y (i : ℕ) : key x s D i < D^2 := by
    have v : x i<D := by have := (u.2 i).1; unfold D base; omega
    simpa [key,pow_two] using (pack (a:=x i) (c:=D) (e (i+1)) p).1.mpr (.inl v)
  obtain ⟨c,d,f,_⟩ := Radix.sort_spec D p (key x s D) (left n) 2 (fun i _ => y i)
  obtain ⟨a,b,g,_⟩ := Radix.sort_spec D p s (right n) 1 (by simpa using fun i _ => e i)
  refine ⟨?_,?_,?_⟩
  · rw [(Radix.sort_spec B (by have := u.1; omega) (raw x n B) (List.range (len n)) 3
      (fun _ _ => triple_bound u _)).1,List.length_range]
  · rw [c,a]
    have l : (left n).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    have r : (right n).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    omega
  let l := (Radix.sort D p (key x s D) (left n) 2).value
  let r := (Radix.sort D p s (right n) 1).value
  have L (i : ℕ) (t : i∈l) : i%3=0 := of_decide_eq_true (List.mem_filter.mp (d.mem_iff.mp t)).2
  have R (i : ℕ) (t : i∈r) : i%3≠0 := by
    have := (List.mem_filter.mp (b.mem_iff.mp t)).2
    simpa [zero] using this
  change Sorted x n (l.merge r (cmp x s))
  rw [merge_eq l r _ (le x) (fun i h j k => cross u (L i h) (R j k))]
  refine ⟨(List.merge_perm_append _).trans ((d.append b).trans (List.filter_append_perm _ _)),
    List.pairwise_merge (chain x) (comparable x) _ _ ?_ ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {i j} h k z => ?_) f
    rw [le,decide_eq_true_eq]
    intro A
    have l := L i h; have r := L j k
    rw [step,← sampled u (by omega) (by omega)] at A
    exact z.not_gt ((pack (a:=x j) (c:=x i) (e (j+1)) (e (i+1))).1.mpr A)
  refine List.Pairwise.imp_of_mem (fun {i j} h k z => ?_) g
  rw [le,decide_eq_true_eq]
  exact fun t => z.not_gt ((sampled u (R j k) (R i h)).mpr t)

theorem shrink (l : 24<n) : len n<n ∧ 6*(len n)≤5*n := by
  unfold len stride; omega

noncomputable def dc (x : Text) (n B : ℕ) : List ℕ :=
  if h : 24<n then
    let r := dc (reduce x n B) (len n) (len n+2)
    finish x (sample (inverse r) n) n B
  else (List.range n).mergeSort (le x)
termination_by n
decreasing_by exact (shrink h).1

theorem suffixes (x : Text) (n B : ℕ) (u : Input x n B) : Sorted x n (dc x n B) := by
  rw [dc]
  split
  next h =>
    have p := suffixes (reduce x n B) _ _ (valid x n B)
    dsimp only; rw [invert (valid x n B) p]
    exact (lists u).2.2
  exact ⟨List.mergeSort_perm _ _,List.pairwise_mergeSort (chain x) (comparable x) _⟩
termination_by n
decreasing_by exact (shrink (by omega)).1


theorem triples (u : Input x n B) :
    let y := Radix.sort B (by have := u.1; omega) (raw x n B) (List.range (len n)) 3
    y.cost=3*(len n+B) ∧ Radix.Stable (raw x n B) (List.range (len n)) y.value := by
  obtain ⟨c,b⟩ := Radix.sort_spec B (by have := u.1; omega) (raw x n B) (List.range (len n))
    3 (fun _ _ => triple_bound u _)
  rw [List.length_range] at c
  exact ⟨c,b⟩

/-- Radix visits, five linear scans (including output merge),
and a cubic envelope for the bounded bottom case. Ranks and
names are mathematical arrays filled in one scan of sorted order. -/
def budget (n B : ℕ) :=
  if h : 24<n then
    3*(len n+B)+3*(n+base n B)+5*n + budget (len n) (len n+2)
  else n*n*n
termination_by n
decreasing_by exact (shrink h).1

theorem linear (n B : ℕ) : budget n B ≤ 576*n+6*B := by
  rw [budget]
  split
  next l =>
    have := linear (len n) (len n+2)
    have := (shrink l).2
    unfold base; omega
  next h =>
    have t : n≤24 := by omega
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul t t)
    nlinarith

termination_by n
decreasing_by exact (shrink (by omega)).1

theorem dc3 (u : Input x n B) :
    (dc x n B).Perm (List.range n) ∧ (dc x n B).Pairwise (fun i j => ¬Lt x j i) ∧
    budget n B ≤ 576*n+6*B := by
  obtain ⟨a,b⟩ := suffixes x n B u
  exact ⟨a,b.imp (fun h => of_decide_eq_true h),linear n B⟩

end AlgorithmAnalysis.Difference
