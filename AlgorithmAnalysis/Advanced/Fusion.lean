module
public import AlgorithmAnalysis.Advanced.FastTrie
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

/-! Static predecessor on a word RAM with parallel bit extract (PEXT).
Wildcard sketches for all the keys in one node occupy a single word.
One packed equality locates the blind trie leaf and another finds the
two extremes of the prefix interval containing it. -/
@[expose] public section
namespace AlgorithmAnalysis.Fusion
open Finset
variable {a b c d i j k n h w q : ℕ} {x : ℕ → ℕ}

def digit (a i : ℕ) := a / 2^i % 2

theorem high (a b : ℕ) : ∃ d : ℕ, a/2^d = b/2^d := by
  have e : a+b < 2^(a+b) := Nat.lt_two_pow_self
  exact ⟨a+b,by rw [Nat.div_eq_of_lt (by omega : a<2^(a+b)),
    Nat.div_eq_of_lt (by omega : b<2^(a+b))]⟩

/-- Width of the differing suffix (zero for equality). -/
def span (a b : ℕ) := Nat.find (high a b)

theorem shared : span a b ≤ d ↔ a/2^d = b/2^d :=
  ⟨FastTrie.coarser (Nat.find_spec (high a b)),Nat.find_min' (high a b)⟩

theorem same (a b : ℕ) : a/2^(span a b) = b/2^(span a b) := shared.mp le_rfl

theorem bound (l : a<2^w) (u : b<2^w) : span a b ≤ w :=
  shared.mpr ((Nat.div_eq_of_lt l).trans (Nat.div_eq_of_lt u).symm)

theorem fork (e : span a b = i+1) : digit a i ≠ digit b i := by
  have h := same a b
  rw [e,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h
  intro z
  unfold digit at z
  have : span a b ≤ i := shared.mpr (by omega)
  omega

theorem close (h : span a b ≤ i) : digit a i = digit b i := by
  rw [digit,digit,shared.mp h]

theorem climb (h : span a b ≤ i) (v : span b c ≤ i) : span a c ≤ i :=
  shared.mpr ((shared.mp h).trans (shared.mp v))

theorem sym (a b : ℕ) : span a b = span b a :=
  le_antisymm (shared.mpr (same b a).symm) (shared.mpr (same a b).symm)

theorem branch (h : span a b < span a c) : span b c = span a c := by
  have t := climb ((sym a b) ▸ h.le : span b a ≤ span a c) (le_rfl : span a c ≤ _)
  by_contra z
  have l := climb (le_max_left (span a b) (span b c)) (le_max_right _ _)
  omega

def active (x : ℕ → ℕ) (n i t : ℕ) := ∃ j<n, span (x i) (x j) = t+1

def positions (x : ℕ → ℕ) (n : ℕ) :=
  (range n ×ˢ range n).image fun p => span (x p.1) (x p.2)-1

theorem width (x : ℕ → ℕ) (n : ℕ) : (positions x n).card ≤ n*n :=
  card_image_le.trans (by simp)

theorem included (h : i<n) (z : active x n i k) : k∈positions x n := by
  obtain ⟨j,l,e⟩ := z
  exact mem_image.mpr ⟨(i,j),by simp [h,l],by simpa using congrArg Nat.pred e⟩

/-- Field validity after masking off wildcard positions. -/
def matchRow (x : ℕ → ℕ) (n q i : ℕ) :=
  ∀ t∈positions x n, active x n i t → digit (x i) t = digit q t

theorem leaf (s : 0<n) (u : ∀ i<n, x i < 2^w) (q : ℕ) :
    ∃ i<n, matchRow x n q i := by
  have z (d : ℕ) (l : d≤w) :
      ∃ i<n, ∀ t, w-d≤t → active x n i t → digit (x i) t = digit q t := by
    induction d with
    | zero =>
      refine ⟨0,s,fun t h a => ?_⟩
      obtain ⟨j,v,e⟩ := a
      have := bound (u 0 s) (u j v); omega
    | succ d ih =>
      obtain ⟨i,h,r⟩ := ih (by omega)
      let k := w-(d+1)
      by_cases c : active x n i k ∧ digit (x i) k ≠ digit q k
      · obtain ⟨⟨j,v,e⟩,g⟩ := c
        refine ⟨j,v,fun t b f => ?_⟩
        change k≤t at b
        by_cases m : k=t
        · subst t; have := fork e; unfold digit at *; omega
        obtain ⟨a,b',f⟩ := f
        have p : active x n i t := ⟨a,b',by
          rw [branch (show span (x j) (x i) < span (x j) (x a) by rw [sym (x j) (x i)]; omega),f]⟩
        exact (close (show span (x i) (x j)≤t by omega)).symm.trans
          (r t (by unfold k at *; omega) p)
      refine ⟨i,h,fun t b f => ?_⟩
      by_cases m : k=t
      · subst t; exact by_contra fun w => c ⟨f,w⟩
      exact r _ (by unfold k at *; omega) f
  obtain ⟨i,h,r⟩ := z w le_rfl
  exact ⟨i,h,fun t _ => r t (by omega)⟩

theorem closest (l : i<n) (h : matchRow x n q i) (v : j<n) :
    span q (x i) ≤ span q (x j) := by
  by_contra! r
  have p := branch r
  rw [sym (x j) (x i)] at p
  cases e : span q (x i) with
  | zero => omega
  | succ d =>
    have z : active x n i d := ⟨j,v,p.trans e⟩
    exact fork e (h _ (included l z) z).symm

def agree (x : ℕ → ℕ) (n i d j : ℕ) :=
  ∀ t∈positions x n, d≤t → digit (x i) t = digit (x j) t

theorem interval (l : i<n) (v : j<n) :
    agree x n i d j ↔ x i/2^d=x j/2^d := by
  rw [← shared]
  refine ⟨fun z => ?_,fun h _ _ r => close (h.trans r)⟩
  by_contra! r
  cases e : span (x i) (x j) with
  | zero => omega
  | succ k => exact fork e (z k (included l ⟨j,v,e⟩) (by omega))

theorem side (l : i<n) (h : matchRow x n q i) (v : j<n)
    (m : agree x n i (span q (x i)) j) : x j ≤ q ↔ x i ≤ q := by
  let d := span q (x i)
  have a : x i / 2^d = x j / 2^d := (interval l v).mp m
  have e : q / 2^d = x i / 2^d := same _ _
  have y : d≠0 → x j/2^(d-1) ≠ q/2^(d-1) := by
    intro z b
    have c : d≤d-1 := (closest l h v).trans (shared.mpr b.symm)
    omega
  have t : d≠0 → x i/2^(d-1) ≠ q/2^(d-1) := by
    intro z b
    have c : d≤d-1 := shared.mpr b.symm
    omega
  rw [FastTrie.compare _ _ d y,FastTrie.compare _ _ d t,a]


open scoped Classical
def Sorted (x : ℕ → ℕ) (n : ℕ) := ∀ i j, i≤j → j<n → x i ≤ x j

noncomputable def node (x : ℕ → ℕ) (n q : ℕ) :=
  let candidates := (range n).filter (matchRow x n q)
  if u : candidates.Nonempty then
    let i := candidates.min' u
    let cluster := (range n).filter (agree x n i (span q (x i)))
    if z : cluster.Nonempty then
      if x i ≤ q then cluster.max' z + 1 else cluster.min' z
    else 0
  else 0

theorem route (s : Sorted x n) (u : ∀ i<n, x i < 2^w) (q : ℕ) :
    FastTrie.Cut (fun j => decide (q<x j)) 0 n (node x n q) := by
  by_cases t : n=0
  · simp [node,t,FastTrie.Cut]
  obtain ⟨j,l,r⟩ := leaf (by omega : 0<n) u q
  let candidates := (range n).filter (matchRow x n q)
  have y : candidates.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr l,r⟩⟩
  let i := candidates.min' y
  obtain ⟨v,f⟩ := mem_filter.mp (min'_mem candidates y)
  have l : i<n := mem_range.mp v
  let d := span q (x i)
  let cluster := (range n).filter (agree x n i d)
  have a : i∈cluster := mem_filter.mpr ⟨v,(interval l l).mpr rfl⟩
  have z : cluster.Nonempty := ⟨i,a⟩
  have E (k : ℕ) (e : k∈cluster) : k<n ∧ (x k≤q ↔ x i≤q) := by
    obtain ⟨p,b⟩ := mem_filter.mp e
    exact ⟨mem_range.mp p,side l f (mem_range.mp p) b⟩
  have inside (k : ℕ) (e : k<n) (m : x k/2^d = q/2^d) : k∈cluster :=
    mem_filter.mpr ⟨mem_range.mpr e,(interval l e).mpr ((same q (x i)).symm.trans m.symm)⟩
  have o : q/2^d = x i/2^d := same _ _
  unfold node
  dsimp only
  rw [dite_eq_left y,dite_eq_left z]
  split
  next b =>
    change x i≤q at b
    obtain ⟨p,m⟩ := E _ (max'_mem cluster z)
    refine ⟨Nat.zero_le _,p,fun k _ e => ?_⟩
    rw [decide_eq_true_eq]
    change q<x k ↔ cluster.max' z+1 ≤ k
    constructor
    · intro g; by_contra! w
      exact g.not_ge ((s _ _ (by omega) p).trans (m.mpr b))
    intro g
    by_contra! w
    have l := (le_max' _ _ a).trans (by omega : cluster.max' z≤k)
    have c := Nat.div_le_div_right (c:=2^d) (s _ _ l e)
    have b := Nat.div_le_div_right (c:=2^d) w
    have := le_max' _ _ (inside k e (by omega))
    omega
  next b =>
    change ¬x i≤q at b
    obtain ⟨p,m⟩ := E _ (min'_mem cluster z)
    refine ⟨Nat.zero_le _,p.le,fun k _ e => ?_⟩
    rw [decide_eq_true_eq]
    change q<x k ↔ cluster.min' z ≤ k
    constructor
    · intro g; by_contra! w
      have l := w.le.trans (min'_le _ _ a)
      have c := Nat.div_le_div_right (c:=2^d) (s _ _ l (mem_range.mp v))
      have b := Nat.div_le_div_right (c:=2^d) g.le
      exact w.not_ge (min'_le _ _ (inside k e (by omega)))
    intro g
    exact (lt_of_not_ge (mt m.mp b)).trans_le (s _ _ g e)


/-- The cache has one node per aligned subarray. Its separators are
the last keys of its children except the final child. -/
def index (a d i : ℕ) := a+d*(i+1)-1
def fan (a b d : ℕ) := (b-a-1)/d

noncomputable def descend (x : ℕ → ℕ) (q B : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,a,b => (a + node (fun i => x (a+i)) (b-a) q,1)
  | h+1,a,b =>
    let d := B^h
    let i := node (x ∘ index a d) (fan a b d) q
    let l := a+d*i
    let z := descend x q B h l (min b (l+d))
    (z.1,z.2+1)

variable {B : ℕ}

theorem subarray (s : Sorted x n) (u : ∀ i<n, x i < 2^w)
    (t : FastTrie.Cut (fun j => decide (q<x j)) 0 n k) (p : 1<B)
    (h a b : ℕ) (l : a≤k) (r : k≤b) (e : b≤n) (m : b-a≤B^h) :
    descend x q B h a b = (k,h+1) := by
  have C (i : ℕ) (v : i<n) : q<x i ↔ k≤i := by simpa using t.2.2 i (by omega) v
  induction h generalizing a b with
  | zero =>
    let y := fun i => x (a+i)
    have g : Sorted y (b-a) := fun i j v d => s _ _ (by omega) (by omega)
    obtain ⟨_,z,v⟩ := route g (w:=w) (fun i h => u _ (by omega)) q
    have E : a+node y (b-a) q=k := by
      apply le_antisymm
      · by_contra! c
        have := (v (k-a) (by omega) (by omega)).mp (by
          simp [y,Nat.add_sub_of_le l,(C k (by omega)).mpr le_rfl])
        omega
      · by_contra! c
        have d := (v _ (Nat.zero_le _) (by omega : node y (b-a) q<b-a)).mpr le_rfl
        have := (C _ (by omega : a+node y (b-a) q<n)).mp (of_decide_eq_true d)
        omega
    exact Prod.ext E rfl
  | succ h ih =>
    let d := B^h
    let f := fan a b d
    let y := x ∘ index a d
    let j := node y f q
    have P : 0<d := Nat.pow_pos (by omega)
    have L : d*f≤b-a-1 := Nat.mul_div_le _ _
    have D (i : ℕ) (z : i<f) : index a d i < b := by
      have w : d*(i+1) ≤ b-a-1 := (Nat.mul_le_mul_left d z).trans L
      have : 0<d*(i+1) := Nat.mul_pos P (by omega); unfold index; omega
    have S : Sorted y f := by
      intro i j g t
      apply s _ _ _ ((D j t).trans_le e)
      unfold index; have : d*(i+1) ≤ d*(j+1) := Nat.mul_le_mul_left d (Nat.succ_le_succ g); omega
    obtain ⟨_,J,H⟩ := route S (w:=w) (fun i h => u _ ((D i h).trans_le e)) q
    change j≤f at J
    have A : a+d*j≤k := by
      by_cases v : j=0
      · simpa [v]
      have w := D (j-1) (by omega)
      have c : ¬ k≤index a d (j-1) := by
        intro r
        have g := (C _ (w.trans_le e)).mpr r
        have : j≤j-1 := (H _ (Nat.zero_le _) (by omega : j-1<f)).mp (decide_eq_true g)
        omega
      unfold index at c
      rw [Nat.sub_add_cancel (by omega : 1≤j)] at c; omega
    have R : k≤a+d*j+d := by
      by_cases V : j=f
      · have o : b-a-1 < (f+1)*d := (Nat.div_lt_iff_lt_mul P).mp (Nat.lt_succ_self _)
        rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one] at o
        rw [V]; omega
      have w := D j (by omega)
      have g := (C _ (w.trans_le e)).mp (of_decide_eq_true ((H j (Nat.zero_le _) (by omega)).mpr le_rfl))
      unfold index at g
      rw [Nat.mul_add,Nat.mul_one] at g; omega
    have z := ih _ _ A (le_min r R) (le_trans (min_le_left _ _) e) (by change _≤d; omega)
    change ((descend x q B h (a+d*j) (min b (a+d*j+d))).1,
      (descend x q B h (a+d*j) (min b (a+d*j+d))).2+1) = _
    rw [z]


/-- Semantics of an extracted XOR field after the wildcard mask:
a zero in a position means that its required equality holds. -/
noncomputable def field (p : ℕ → Prop) : List ℕ → ℕ
  | [] => 0
  | t::s => (if p t then 0 else 1)+2*field p s

theorem extract (p : ℕ → Prop) (s : List ℕ) :
    field p s < 2^s.length ∧ (field p s=0 ↔ ∀ t∈s, p t) := by
  induction s with
  | nil => simp [field]
  | cons t s ih =>
    rw [field,List.length_cons,pow_succ,List.forall_mem_cons,← ih.2]
    split <;> constructor <;> first | omega | simp_all

def pack (D : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => x 0 + D*pack D (fun i => x (i+1)) n

theorem parallel (D : ℕ) (x y : ℕ → ℕ) (n : ℕ) :
    pack D x n + pack D y n = pack D (fun i => x i + y i) n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [add_add_add_comm,← Nat.mul_add,ih]

theorem read {D : ℕ} (h : ∀ i, x i < D) (l : i<n) :
    (pack D x n / D^i)%D=x i := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [pack,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _
        ((Nat.zero_le _).trans_lt (h 0)),Nat.div_eq_of_lt (h 0),zero_add]
      exact ih (x:=fun i => x (i+1)) (fun _ => h _) (by omega)

theorem packed (P : ℕ → ℕ → Prop) (s : Finset ℕ) (l : i<n) :
    let D := 2^s.card
    let z := pack (2*D) (fun i => field (P i) (s.sort)) n
    let ones := pack (2*D) (fun _ => D-1) n
    (z+ones)/(2*D)^i%(2*D) < D ↔ ∀ t∈s, P i t := by
  intro D z ones
  have e (j) := extract (P j) (s.sort)
  simp only [length_sort,mem_sort] at e
  have u : 0<D := Nat.two_pow_pos _
  have v (j) : field (P j) (s.sort) < D := (e j).1
  unfold z ones
  rw [parallel,read (fun j => by have := v j; omega) l,← (e i).2]; omega

theorem fits (c : n≤B) (l : B*(B*B+1) ≤ w) :
    n*((positions x n).card+1) ≤ w :=
  (Nat.mul_le_mul c (Nat.succ_le_succ ((width x n).trans (Nat.mul_le_mul c c)))).trans l

theorem fan_bound (p : 1<B) (m : b-a≤B^(h+1)) : fan a b (B^h)<B := by
  unfold fan
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
  rw [pow_succ'] at m
  have : 0<B*B^h := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  omega

def degree (w : ℕ) := 2^(Nat.log 2 w / 4)

theorem tuning (p : 16≤w) : 1<degree w ∧ degree w*(degree w*degree w+1) ≤ w ∧
    w < degree w ^ 8 := by
  let d := Nat.log 2 w / 4
  have l : 4≤Nat.log 2 w := Nat.le_log_of_pow_le (by decide) p
  have h : 1<degree w := Nat.one_lt_pow (by omega : d≠0) (by decide)
  refine ⟨h,?_,?_⟩
  · have u : degree w ^ 4 ≤ w := by
      unfold degree
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : Nat.log 2 w/4*4 ≤ Nat.log 2 w)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have m : 1 ≤ degree w*degree w := by nlinarith
    have v := Nat.mul_le_mul_right (degree w*degree w) h
    apply le_trans _ u
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by nlinarith)
  unfold degree
  rw [← pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) w).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

noncomputable def rank (x : ℕ → ℕ) (n w q : ℕ) :=
  descend x q (degree w) (Nat.log (degree w) n+1) 0 n

theorem fusion (p : 16≤w) (s : Sorted x n) (u : ∀ i<n, x i<2^w) (q : ℕ) :
    FastTrie.Cut (fun j => decide (q<x j)) 0 n (rank x n w q).1 ∧
    (rank x n w q).2 ≤ 8 * (Nat.log w n + 1)+1 := by
  obtain ⟨b,_,m⟩ := tuning p
  obtain ⟨e,_⟩ := FastTrie.search (fun i => decide (q<x i)) (show 0≤n by omega)
    (fun i j _ l h g => decide_eq_true ((of_decide_eq_true g).trans_le (s i j l h)))
  unfold rank
  rw [subarray s u e b _ _ _ e.1 e.2.1 le_rfl (by
    rw [Nat.sub_zero]; exact (Nat.lt_pow_succ_log_self b _).le)]
  refine ⟨e,?_⟩
  have h := Nat.lt_pow_succ_log_self (show 1<w by omega) n
  have l := h.trans_le (Nat.pow_le_pow_left m.le (Nat.log w n + 1))
  rw [← pow_mul] at l
  by_cases v : n=0
  · simp [v]
  have := Nat.log_lt_of_lt_pow v l
  dsimp; omega
end AlgorithmAnalysis.Fusion
