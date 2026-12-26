module
public import AlgorithmAnalysis.Graphs.Cuts.Certificates.Repair

@[expose] public section

/-! The multigraph counterpart. An edge is its later endpoint and its
zero-based rank among that vertex's backward edges, including duplicates. -/
namespace AlgorithmAnalysis.Multi
open Finset Repair
abbrev IDs := Finset Repair.Edge
structure Scan (n : ℕ) where
  d : ℕ → ℕ
  src : ℕ → ℕ → ℕ
  valid : ∀ j < n, ∀ r < d j, src j r < j
  sorted : ∀ j < n, ∀ r < d j, ∀ b ≤ r, src j b ≤ src j r
  /-- If j has more than r incoming edges before i, then i does too. -/
  best : ∀ j < n, ∀ r < d j, ∀ i < j, src j r < i → r < d i

variable {n k : ℕ} (G : Scan n)
def graph : IDs := (range n).sigma fun j => range (G.d j)
def pre (k : ℕ) : IDs := (graph G).filter fun e => e.snd < k
def cut (A : IDs) (f : ℕ → Bool) := A.filter fun e => f (G.src e.fst e.snd) ≠ f e.fst
def conn (A : IDs) (k : ℕ) :=
  (∀ f, splits n f → k ≤ (cut G A f).card) ∧ ∃ f, splits n f ∧ (cut G A f).card = k
structure Good (k : ℕ) (A : IDs) : Prop where
  lo : pre G k ⊆ A
  hi : A ⊆ graph G
  liftCut : ∀ f, (cut G A f).card ≤ k → cut G A f = cut G (graph G) f

theorem active (r : ℕ) (f : ℕ → Bool)
    (none : ∀ j < n, r < G.d j → f (G.src j r) = f j) (t : ℕ) :
    ∃ c, ∀ j < n, t ≤ j → r < G.d j → G.src j r < t → f j = c := by
  induction t with
  | zero => exact ⟨false,fun _ _ _ _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ t ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨f t,fun j hj tj d s => ?_⟩
    by_cases e : G.src j r = t
    · exact (none j hj d).symm.trans (congrArg f e)
    have ht : t < n := by omega
    have dt := G.best j hj r d t tj (by omega)
    exact (h j hj (by omega) d (by omega)).trans (h t ht le_rfl dt (G.valid _ ht _ dt)).symm

theorem enough (k : ℕ) : Good G k (pre G (k+1)) := by
  refine ⟨fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,Nat.lt_succ_of_lt
    (mem_filter.mp he).2⟩,filter_subset _ _,fun f sm => ?_⟩
  apply Subset.antisymm
  · exact fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  rintro ⟨j,r⟩ h
  obtain ⟨g,ne⟩ := mem_filter.mp h
  obtain ⟨hj,hr⟩ := mem_sigma.mp g
  change f (G.src j r) ≠ f j at ne
  replace hj : j < n := mem_range.mp hj
  replace hr : r < G.d j := mem_range.mp hr
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨g,?_⟩,ne⟩
  change r < k+1
  by_contra big
  have sub : range (k+1) ⊆ (cut G (pre G (k+1)) f).image Sigma.snd := by
    intro b hb
    have l := mem_range.mp hb
    by_contra miss
    have no (x) (hx : x < n) (dx : b < G.d x) : f (G.src x b) = f x := by
      by_contra d
      exact miss (mem_image.mpr ⟨⟨x,b⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr
        ⟨mem_range.mpr hx,mem_range.mpr dx⟩,l⟩,d⟩,rfl⟩)
    let i := G.src j r
    have ij : i < j := G.valid j hj r hr
    have le : G.src j b ≤ i := G.sorted j hj r hr b (by omega)
    by_cases e : G.src j b = i
    · exact ne ((congrArg f e).symm.trans (no j hj (by omega)))
    have di := G.best j hj b (by omega) i ij (by omega)
    obtain ⟨c,hc⟩ := active G b f no i
    exact ne ((hc i (by omega) le_rfl di (G.valid i (by omega) b di)).trans
      (hc j hj ij.le (by omega) (by omega)).symm)
  have := (card_le_card sub).trans (card_image_le.trans sm)
  rw [card_range] at this
  omega

theorem missing (C : conn G (graph G) k) :
    ∃ j < n, 0 < j ∧ G.d j ≤ k := by
  obtain ⟨_,f,sp,h⟩ := C
  let j := Nat.find sp
  obtain ⟨hj,ne⟩ := Nat.find_spec sp
  change j < n at hj
  change f j ≠ f 0 at ne
  have sub : range (G.d j) ⊆ (cut G (graph G) f).image Sigma.snd := by
    intro r hr
    have lt : G.src j r < j := G.valid j hj r (mem_range.mp hr)
    have e : f (G.src j r) = f 0 := by
      by_contra no
      exact Nat.find_min sp lt ⟨by omega,no⟩
    exact mem_image.mpr ⟨⟨j,r⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr hj,hr⟩,
      fun he => ne (he.symm.trans e)⟩,rfl⟩
  have := (card_le_card sub).trans card_image_le
  rw [card_range,h] at this
  exact ⟨j,hj,Nat.pos_of_ne_zero fun e => ne (congrArg f e),this⟩

def cost (n k a : ℕ) := if a ≤ k then n-2 else n-1

theorem upper (hn : 2 ≤ n) {l : ℕ} (C : conn G (graph G) l) :
    Good G k (pre G (k+1)) ∧ (pre G (k+1) \ pre G k).card ≤ cost n k (min l (k+1)) := by
  have data (e : Edge) (h : e ∈ pre G (k+1) \ pre G k) :
      e.fst < n ∧ e.snd = k ∧ k < G.d e.fst := by
    simp only [pre,graph,mem_sdiff,mem_filter,mem_sigma,mem_range] at h
    omega
  have inj : Set.InjOn (fun e : Edge => e.fst) ↑(pre G (k+1) \ pre G k) := by
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
    obtain rfl : x = y := e
    have uv : u = v := (data _ hx).2.1.trans (data _ hy).2.1.symm
    rw [uv]
  have ne (e) (he : e ∈ pre G (k+1) \ pre G k) : e.fst ∈ (range n).erase 0 := by
    obtain ⟨a,_,b⟩ := data e he
    have ll := G.valid _ a k b
    exact mem_erase.mpr ⟨by omega,mem_range.mpr a⟩
  have base : ((range n).erase 0).card = n-1 := by
    rw [card_erase_of_mem (mem_range.mpr (show 0 < n by omega)),card_range]
  refine ⟨enough G k,?_⟩
  unfold cost
  split
  case isFalse => exact (card_le_card_of_injOn (t := (range n).erase 0) Sigma.fst (fun {e} he => ne e he) inj).trans_eq base
  obtain ⟨j,hj,pos,d⟩ := missing G C
  have c := card_erase_of_mem (s := (range n).erase 0) (a := j)
    (mem_erase.mpr ⟨pos.ne',mem_range.mpr hj⟩)
  rw [base] at c
  refine (card_le_card_of_injOn (t := ((range n).erase 0).erase j)
    Sigma.fst ?_ inj).trans (by omega)
  intro e he
  have b := (data e he).2.2
  exact mem_erase.mpr ⟨fun h => by rw [h] at b; omega, ne e he⟩

variable {a : ℕ}
def star (n k : ℕ) (ha : a ≤ k+1) : Scan n where
  d j := if j = 0 then 0 else if j+1 = n then a else k+1
  src _ _ := 0
  valid := by intros; split_ifs at * <;> omega
  sorted := by intros; exact le_rfl
  best := by intros; split_ifs at * <;> omega

theorem starCut {ha : a ≤ k+1} {A : IDs} (_sub : A ⊆ graph (star n k ha)) {j : ℕ} (pos : 0 < j) :
    cut (star n k ha) A (one j) = A.filter (fun e => e.fst = j) := by
  ext e
  simp [cut,star,one,show 0 ≠ j by omega]

theorem starConn (hn : 2 ≤ n) (ha : a ≤ k+1) : conn (star n k ha) (graph (star n k ha)) a := by
  constructor
  · rintro f ⟨j,hj,ne⟩
    have nz : j ≠ 0 := fun e => ne (congrArg f e)
    have sub : range a ⊆ (cut (star n k ha) (graph (star n k ha)) f).image Sigma.snd := by
      intro r hr
      have rd : r < (star n k ha).d j := by
        have := mem_range.mp hr
        simp only [star,ite_eq_right nz]; split <;> omega
      exact mem_image.mpr ⟨⟨j,r⟩,mem_filter.mpr ⟨mem_sigma.mpr
        ⟨mem_range.mpr hj,mem_range.mpr rd⟩,ne.symm⟩,rfl⟩
    have := (card_le_card sub).trans card_image_le
    rwa [card_range] at this
  · let j := n-1
    have pos : 0 < j := by omega
    have jn : j < n := by omega
    have dj : (star n k ha).d j = a := by simp [star,pos.ne',show j+1=n by omega]
    refine ⟨one j,split_one _ jn pos,?_⟩
    rw [starCut (ha := ha) (by exact Subset.rfl) pos]
    have eq : ((graph (star n k ha)).filter (fun e => e.fst = j)) =
        (range a).image (fun r => (⟨j,r⟩ : Edge)) := by
      ext ⟨x,r⟩
      by_cases e : x = j
      · subst x; simp [graph,dj,jn]
      simp [graph,e,Ne.symm e]
    rw [eq,card_image_of_injective _ (by intro x y h; exact congrArg Sigma.snd h),card_range]

theorem forced {ha : a ≤ k+1} {A : IDs} (H : Good (star n k ha) k A) {j : ℕ}
    (pos : 0 < j) (jn : j < n) (heavy : j+1 ≠ n ∨ k < a) : (⟨j,k⟩ : Edge) ∈ A := by
  have dj : (star n k ha).d j = k+1 := by simp only [star]; split_ifs <;> omega
  by_contra miss
  have hs : (cut (star n k ha) A (one j)).card ≤ k := by
    rw [starCut H.hi pos]
    refine (card_le_card_of_injOn (t := range k) Sigma.snd ?_ ?_).trans_eq (card_range k)
    · rintro ⟨y,r⟩ hy
      obtain ⟨heA,e⟩ := mem_filter.mp hy
      obtain rfl : y = j := e
      have lt : r < (star n k ha).d y := mem_range.mp (mem_sigma.mp (H.hi heA)).2
      have ne : r ≠ k := fun h => miss (h ▸ heA)
      exact mem_range.mpr (by change r < k; omega)
    · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
      have eq : x = y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change u = v at e
      rw [eq,e]
  have same := H.liftCut (one j) hs
  rw [starCut H.hi pos,starCut (by exact Subset.rfl) pos] at same
  have h : (⟨j,k⟩ : Edge) ∈ (graph (star n k ha)).filter (fun e => e.fst = j) :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr (by change j < n; omega),mem_range.mpr (by simp [dj])⟩,rfl⟩
  rw [← same] at h
  exact miss (mem_filter.mp h).1

theorem sharp (hn : 2 ≤ n) (ha : a ≤ k+1) :
    (∀ (G : Scan n) l, conn G (graph G) l → min l (k+1) = a →
      ∃ A, Good G k A ∧ (A \ pre G k).card ≤ cost n k a) ∧
    ∃ G : Scan n, conn G (graph G) a ∧ ∀ A, Good G k A → cost n k a ≤ (A \ pre G k).card := by
  refine ⟨fun G l h e => ⟨pre G (k+1),by rw [← e]; exact upper G hn h⟩,
    star n k ha,starConn hn ha,fun A H => ?_⟩
  rw [← card_range (cost n k a)]
  refine card_le_card_of_injOn (fun j => (⟨j+1,k⟩ : Edge)) ?_ ?_
  · intro j hj
    have lt := mem_range.mp hj
    unfold cost at lt
    exact mem_sdiff.mpr ⟨forced H (by omega) (by split_ifs at lt <;> omega)
      (by split_ifs at lt <;> omega),fun e => (Nat.lt_irrefl k) (mem_filter.mp e).2⟩
  · intro i _ j _ h
    exact Nat.succ.inj (congrArg Sigma.fst h)

end AlgorithmAnalysis.Multi
