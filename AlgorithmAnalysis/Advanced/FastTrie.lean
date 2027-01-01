module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Linarith

/-! Static x-fast prefix search and y-fast indirection. Sample one
representative from each full stratum of w keys. Every possible
outcome obeys the same bounds. The dictionary model counts prefix
probes, independently of the hash implementation. -/
@[expose] public section
namespace AlgorithmAnalysis.FastTrie
open Finset
variable {n w a b i j k q : ℕ} {x r : ℕ → ℕ}

def seek (p : ℕ → Bool) (a b : ℕ) : ℕ × ℕ :=
  if a<b then
    let m := a+(b-a)/2
    let y := if p m then seek p a m else seek p (m+1) b
    (y.1,y.2+1)
  else (b,0)
termination_by b-a
decreasing_by all_goals omega

def Cut (p : ℕ → Bool) (a b k : ℕ) :=
  a≤k ∧ k≤b ∧ ∀ i, a≤i → i<b → (p i ↔ k≤i)

theorem search {a b : ℕ} (p : ℕ → Bool) (ab : a ≤ b)
    (h : ∀ i j, a≤i → i≤j → j<b → p i → p j) :
    Cut p a b (seek p a b).1 ∧ (seek p a b).2 ≤ Nat.log 2 (b-a)+1 := by
  rw [seek]
  split
  next z =>
    let m := a+(b-a)/2
    have cost (d : ℕ) (l : d≤(b-a)/2) (v : d>0) :
        Nat.log 2 d+1 ≤ Nat.log 2 (b-a) := by
      have e : 2^(Nat.log 2 d+1) ≤ b-a := by
        rw [pow_succ]; have := Nat.pow_log_le_self 2 v.ne'; omega
      exact Nat.le_log_of_pow_le (by decide) e
    dsimp only
    split
    next e =>
      obtain ⟨⟨u,v,t⟩,c⟩ := search p (show a≤m by unfold m; omega)
        (fun i j l r s => h i j l r (by unfold m at *; omega))
      refine ⟨⟨u,by unfold m at *; omega,?_⟩,?_⟩
      · intro i l r
        by_cases d : i<m
        · exact t i l d
        exact iff_of_true (h m i (by unfold m; omega) (by omega) r e) (v.trans (by omega))
      change (seek p a m).2+1 ≤ _
      by_cases d : a=m
      · rw [← d,seek,ite_eq_right (by omega)]; simp
      have := cost (m-a) (by unfold m; omega) (by omega); omega
    next e =>
      obtain ⟨⟨u,v,t⟩,c⟩ := search p (show m+1≤b by unfold m; omega)
        (fun i j l r s => h i j (by unfold m at *; omega) r s)
      refine ⟨⟨by unfold m at *; omega,v,?_⟩,?_⟩
      · intro i l r
        by_cases d : m<i
        · exact t i d r
        exact iff_of_false (fun s => e (h i m l (by omega) (by unfold m; omega) s))
          (not_le.mpr (lt_of_lt_of_le (by omega : i<m+1) u))
      change (seek p (m+1) b).2+1 ≤ _
      by_cases d : m+1=b
      · rw [d,seek,ite_eq_right (by omega)]; simp
      have := cost (b-(m+1)) (by unfold m; omega) (by omega); omega
  next z =>
    exact ⟨⟨ab,le_rfl,fun i l u => by omega⟩,Nat.zero_le _⟩
termination_by b-a
decreasing_by all_goals omega

def hit (x : ℕ → ℕ) (s : Finset ℕ) (q d : ℕ) : Bool :=
  decide (∃ i ∈ s, x i / 2^d = q / 2^d)

theorem coarser (e : a/2^i=b/2^i) (l : i≤j) : a/2^j=b/2^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,e]

def splitKey (d q : ℕ) :=
  if d=0 then true else decide (q / 2^(d-1) % 2 = 1)

theorem compare (a q d : ℕ) (h : d≠0 → a / 2^(d-1) ≠ q / 2^(d-1)) :
    a ≤ q ↔ (if splitKey d q then a / 2^d ≤ q / 2^d else a / 2^d < q / 2^d) := by
  cases d with
  | zero => simp [splitKey]
  | succ d =>
    specialize h (by omega)
    simp only [splitKey,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,decide_eq_true_eq] at *
    have m : a ≤ q ↔ a / 2^d ≤ q / 2^d := by
      exact ⟨fun z => Nat.div_le_div_right z,fun z => by
        by_contra! u
        have v : q/2^d ≤ a/2^d := Nat.div_le_div_right u.le
        omega⟩
    rw [m,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    split <;> omega


def payload (x : ℕ → ℕ) (s : Finset ℕ) (d key : ℕ) (right : Bool) :=
  (s.filter fun i => if right then x i / 2^d ≤ key else x i / 2^d < key).sup Nat.succ

def xfast (x : ℕ → ℕ) (s : Finset ℕ) (w q : ℕ) :=
  let (d,c) := seek (hit x s q) 0 w
  (payload x s d (q/2^d) (splitKey d q),c+1)

theorem longest (x : ℕ → ℕ) (s : Finset ℕ) (w q : ℕ) (v : q<2^w)
    (u : ∀ i∈s, x i < 2^w) :
    (xfast x s w q).1 = (s.filter fun i => x i ≤ q).sup Nat.succ ∧
    (xfast x s w q).2 ≤ Nat.log 2 w+2 ∧
    (s.Nonempty → hit x s q (seek (hit x s q) 0 w).1) := by
  have e := search (hit x s q) (show 0≤w by omega) (by
    simp only [hit,decide_eq_true_eq]
    rintro i j _ l _ ⟨k,r,z⟩
    exact ⟨k,r,coarser z l⟩)
  let d := (seek (hit x s q) 0 w).1
  have h : d≤w := e.1.2.1
  refine ⟨?_,Nat.succ_le_succ (by simpa using e.2),?_⟩
  · change payload x s d (q/2^d) (splitKey d q) = _
    unfold payload
    apply sup_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_filter,and_congr_right_iff]
    intro z
    apply (compare (x i) q d _).symm
    intro l f
    have m : hit x s q (d-1) := by
      simp only [hit,decide_eq_true_eq]; exact ⟨i,z,f⟩
    have g : d ≤ d-1 := (e.1.2.2 _ (by omega) (by omega)).mp m
    omega
  · rintro ⟨i,z⟩
    change hit x s q d
    by_cases l : d=w
    · rw [l]; simp only [hit,decide_eq_true_eq]
      exact ⟨i,z,by rw [Nat.div_eq_of_lt (u i z),Nat.div_eq_of_lt v]⟩
    exact (e.1.2.2 d (by omega) (by omega)).mpr le_rfl

def sample (r : ℕ → ℕ) (n w : ℕ) := (range (n/w)).image r
def Stratified (r : ℕ → ℕ) (n w : ℕ) :=
  ∀ i, i<n/w → w*i ≤ r i ∧ r i < w*(i+1)

theorem regular (n w : ℕ) : Stratified (fun i => w*i) n w := by
  intro i h
  by_cases e : w=0
  · simp [e] at h
  exact ⟨le_rfl,by rw [Nat.mul_add]; simp; omega⟩

theorem small (p : 0<w) (n : ℕ) (r : ℕ → ℕ) :
    n+(sample r n w).card*(w+1) ≤ 3*n := by
  have t : (sample r n w).card ≤ n/w := card_image_le.trans (by simp)
  have := (Nat.mul_le_mul_left w t).trans (Nat.mul_div_le _ _)
  nlinarith

theorem member (s : Stratified r n w) (e : i∈sample r n w) : i<n := by
  obtain ⟨j,l,rfl⟩ := mem_image.mp e
  have h := mem_range.mp l
  exact (s j h).2.trans_le ((Nat.mul_le_mul_left w h).trans (Nat.mul_div_le _ _))

theorem gap (s : Stratified r n w) (p : 0<w) (e : i<n) (z : 2*w≤i) :
    ∃ j∈sample r n w, j≤i ∧ i<j+2*w := by
  have v : 2≤i/w := (Nat.le_div_iff_mul_le p).mpr z
  have a : i/w-1<n/w := by have : i/w≤n/w := Nat.div_le_div_right e.le; omega
  have l := s _ a
  rw [Nat.sub_add_cancel (by omega : 1≤i/w)] at l
  have q : w*(i/w-1)+w=w*(i/w) := by rw [← Nat.mul_succ,show (i/w-1).succ=i/w by omega]
  have b := Nat.mod_lt i p
  have c := Nat.div_add_mod i w
  exact ⟨_,mem_image.mpr ⟨_,mem_range.mpr a,rfl⟩,by omega,by omega⟩

def yfast (x r : ℕ → ℕ) (n w q : ℕ) :=
  let (l,k) := xfast x (sample r n w) w q
  let (b,c) := seek (fun i => decide (q < x i)) l (min n (l+2*w))
  (b,k+c)


theorem predecessor (s : Stratified r n w) (p : 0<w) (v : q<2^w)
    (u : ∀ i<n, x i < 2^w) (o : ∀ i j, i≤j → j<n → x i ≤ x j) :
    Cut (fun i => decide (q<x i)) 0 n (yfast x r n w q).1 ∧
    (yfast x r n w q).2 ≤ Nat.log 2 w+Nat.log 2 (2*w)+3 := by
  let z := xfast x (sample r n w) w q
  let l := z.1
  let b := min n (l+2*w)
  let f := fun i => decide (q<x i)
  obtain ⟨a,c,_⟩ := longest x (sample r n w) w q v (fun i h => u i (member s h))
  change l = _ at a
  have ub : l≤n := by
    rw [a]
    exact Finset.sup_le fun i h => member s (mem_filter.mp h).1
  have left (i : ℕ) (h : i<l) : x i≤q := by
    by_contra! e
    have t : l≤i := by
      rw [a]
      apply Finset.sup_le
      intro j r
      obtain ⟨r,g⟩ := mem_filter.mp r
      by_contra! d
      exact e.not_ge ((o _ _ (by omega) (member s r)).trans g)
    omega
  have right (i : ℕ) (h : b≤i) (t : i<n) : q<x i := by
    have d : l+2*w≤i := by unfold b at h; omega
    obtain ⟨j,tj,e,g⟩ := gap s p t (by omega)
    by_contra! y
    have k : j+1 ≤ l := by
      rw [a]; exact Finset.le_sup (f:=Nat.succ) (b:=j) (s:=(sample r n w).filter fun i => x i≤q) (mem_filter.mpr ⟨tj,(o _ _ e t).trans y⟩)
    omega
  have lim : l≤b := by unfold b; omega
  obtain ⟨⟨i,j,h⟩,e⟩ := search f lim (by
    simp only [f,decide_eq_true_eq]
    intro i j _ t z c
    exact c.trans_le (o i j t (lt_of_lt_of_le z (min_le_left _ _))))
  change Cut f 0 n (seek f l b).1 ∧ z.2 + (seek f l b).2 ≤ _
  have g : b ≤ n := min_le_left _ _
  refine ⟨⟨Nat.zero_le _,j.trans g,fun y _ m => ?_⟩,?_⟩
  · by_cases d : y<l
    · simp [f,not_lt.mpr (left y d),show ¬(seek f l b).1≤y by omega]
    by_cases r : b≤y
    · simp [f,right y r m,j.trans r]
    exact h y (by omega) (by omega)
  have t := Nat.log_mono_right (b:=2) (show b-l≤2*w by unfold b; omega)
  change z.2 ≤ _ at c
  omega

end AlgorithmAnalysis.FastTrie
