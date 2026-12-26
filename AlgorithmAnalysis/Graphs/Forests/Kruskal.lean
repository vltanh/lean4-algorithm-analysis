module
public import AlgorithmAnalysis.Graphs.EdgeArray
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! Kruskal with eager component relabeling. Edges are distinct positions,
even in multigraphs. The theorem compares the number above every threshold
against *any* spanning subgraph, including those with cycles. -/
namespace AlgorithmAnalysis.Forest
open Finset
variable {n m : ℕ}
abbrev Lab (n : ℕ) := Fin n → Fin n
def rank (f : Lab n) := (univ.image f).card
def Coarser (f h : Lab n) := ∀ i j, f i = f j → h i = h j
theorem rank_le {f h : Lab n} (e : Coarser f h) : rank h ≤ rank f := by
  classical
  let u (i : Fin n) := if a : ∃ j, f j = i then h a.choose else i
  apply card_le_card_of_surjOn u
  intro i hi
  change i ∈ univ.image h at hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  refine ⟨f j,?_,?_⟩
  · change f j ∈ univ.image f
    exact mem_image_of_mem _ (mem_univ j)
  have a : ∃ k, f k = f j := ⟨_,rfl⟩
  simp only [u,dite_eq_left a]
  exact e _ _ a.choose_spec

variable (G : EdgeArray n m)
@[macro_inline] def merge (f : Lab n) (e : Fin m) : Lab n :=
  cache fun i => if f i = f (G.y e) then f (G.x e) else f i
def scan : List (Fin m) → Lab n → Lab n × List (Fin m)
  | [], f => (f,[])
  | e::l, f =>
    if f (G.x e) = f (G.y e) then scan l f
    else let r := scan l (merge G f e); (r.1,e::r.2)

def Covers (l : List (Fin m)) (f : Lab n) := ∀ e ∈ l, f (G.x e) = f (G.y e)
variable {G}
theorem drop_rank {f : Lab n} {e : Fin m} (h : f (G.x e) ≠ f (G.y e)) :
    rank (merge G f e) + 1 = rank f := by
  have eq : univ.image (merge G f e) = (univ.image f).erase (f (G.y e)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      simp only [merge,cache_at]
      split
      next => exact mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ _)⟩
      next ne => exact mem_erase.mpr ⟨ne,mem_image_of_mem _ (mem_univ _)⟩
    · intro hz
      obtain ⟨ne,p⟩ := mem_erase.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp p
      exact mem_image.mpr ⟨j,mem_univ j,by simp [merge,ne]⟩
  rw [rank,eq,card_erase_add_one (mem_image_of_mem _ (mem_univ _))]
  rfl

theorem scan_spec (G : EdgeArray n m) (l : List (Fin m)) (f : Lab n) :
    let r := scan G l f
    Coarser f r.1 ∧ Covers G l r.1 ∧ r.2.Sublist l ∧
    r.2.length + rank r.1 = rank f ∧
    ∀ h, Coarser f h → Covers G r.2 h → Coarser r.1 h := by
  induction l generalizing f with
  | nil => simp [Coarser,Covers,scan]
  | cons e l ih =>
    simp only [scan]
    split
    next p =>
      obtain ⟨a,b,c,d,t⟩ := ih f
      exact ⟨a,by simpa [Covers] using And.intro (a _ _ p) b,c.cons _,d,t⟩
    next p =>
      obtain ⟨a,b,c,d,t⟩ := ih (merge G f e)
      have k : Coarser f (merge G f e) := by
        intro i j eq; simp [merge,eq]
      have j : merge G f e (G.x e) = merge G f e (G.y e) := by simp [merge]
      refine ⟨fun i y z => a _ _ (k i y z),by simpa [Covers] using And.intro (a _ _ j) b,
        c.cons_cons _,by simp only [List.length_cons]; have := drop_rank p; omega,?_⟩
      intro h v w
      apply t h _ (fun _ z => w _ (List.mem_cons_of_mem _ z))
      intro i y eq
      have edge := w e (by simp)
      simp only [merge,cache_at] at eq
      split at eq <;> split at eq
      · next e₁ e₂ => exact (v _ _ e₁).trans (v _ _ e₂).symm
      · next e₁ _ => exact (v _ _ e₁).trans (edge.symm.trans (v _ _ eq))
      · next _ e₂ => exact (v _ _ eq).trans (edge.trans (v _ _ e₂).symm)
      · exact v _ _ eq

def heavy (G : EdgeArray n m) (z : ℤ) (l : List (Fin m)) :=
  (l.filter fun e => z < G.w e).length
def light (G : EdgeArray n m) (z : ℤ) (l : List (Fin m)) := l.filter fun e => G.w e ≤ z

theorem bill (G : EdgeArray n m) (z : ℤ) (l : List (Fin m)) (f : Lab n)
    (order : l.Pairwise fun i j => G.w i ≤ G.w j) :
    heavy G z (scan G l f).2 + rank (scan G l f).1 = rank (scan G (light G z l) f).1 := by
  induction l generalizing f with
  | nil => simp [heavy,light,scan]
  | cons e l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp order
    by_cases h : G.w e ≤ z
    · simp only [light,List.filter_cons,decide_eq_true h,ite_true,scan]
      split
      · exact ih _ b
      · simp only [heavy,List.filter_cons,decide_eq_false (not_lt.mpr h),Bool.false_eq_true,
          ↓reduceIte]
        exact ih _ b
    · have empty : light G z (e::l) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i w
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp w with rfl|r
        · exact h
        · exact fun t => h ((a i r).trans t)
      have u := scan_spec G (e::l) f
      have all : ((scan G (e::l) f).2.filter fun i => decide (z < G.w i)) =
          (scan G (e::l) f).2 := by
        apply List.filter_eq_self.mpr
        intro i w
        apply decide_eq_true
        rcases List.mem_cons.mp (u.2.2.1.subset w) with rfl|r
        · omega
        · exact lt_of_lt_of_le (by omega) (a i r)
      rw [heavy,all,empty]
      exact u.2.2.2.1

def ordered (G : EdgeArray n m) :=
  (List.finRange m).mergeSort (fun i j => decide (G.w i ≤ G.w j))
def kruskal (G : EdgeArray n m) := (scan G (ordered G) id).2
def Spans (G : EdgeArray n m) (l : List (Fin m)) := Covers G (List.finRange m) (scan G l id).1
def Spanning (G : EdgeArray n m) (l : List (Fin m)) :=
  Spans G l ∧ l.length + rank (scan G l id).1 = n

theorem identity_rank (n : ℕ) : rank (id : Lab n) = n := by simp [rank]

theorem minimum (G : EdgeArray n m) :
    Spanning G (kruskal G) ∧ ∀ q, Spans G q → ∀ z, heavy G z (kruskal G) ≤ heavy G z q := by
  have perm : (ordered G).Perm (List.finRange m) := List.mergeSort_perm _ _
  have order : (ordered G).Pairwise (fun i j => G.w i ≤ G.w j) := by
    apply List.Pairwise.imp (fun h => of_decide_eq_true h)
    exact List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  have A := scan_spec G (ordered G) id
  have least (l : List (Fin m)) (h : Lab n) (w : Covers G l h) :
      Coarser (scan G l id).1 h :=
    (scan_spec G l id).2.2.2.2 h (fun _ _ e => congrArg h e)
      (fun _ e => w _ ((scan_spec G l id).2.2.1.subset e))
  have span : Spans G (kruskal G) := by
    have B := scan_spec G (kruskal G) id
    have k := A.2.2.2.2 _ (fun i j e => congrArg (scan G (kruskal G) id).1 e) B.2.1
    exact fun i e => k _ _ (A.2.1 i (perm.mem_iff.mpr e))
  have r1 (q) (s : Spans G q) :
      rank (scan G q id).1 ≤ rank (scan G (ordered G) id).1 :=
    rank_le (least _ _ (fun i _ => s i (List.mem_finRange i)))
  constructor
  · have l := rank_le (least (kruskal G) (scan G (ordered G) id).1
      (fun i _ => A.2.1 i (perm.mem_iff.mpr (List.mem_finRange i))))
    have e := A.2.2.2.1
    rw [identity_rank] at e
    exact ⟨span,by rw [le_antisymm (r1 _ span) l]; exact e⟩
  · intro q s z
    let b := (scan G (light G z (ordered G)) id).1
    let u := q.filter fun i => decide (z < G.w i)
    have v := scan_spec G u b
    have w : Covers G q (scan G u b).1 := by
      intro i hi
      by_cases t : z < G.w i
      · exact v.2.1 i (List.mem_filter.mpr ⟨hi,decide_eq_true t⟩)
      · exact v.1 _ _ ((scan_spec G (light G z (ordered G)) id).2.1 i
          (List.mem_filter.mpr ⟨perm.mem_iff.mpr (List.mem_finRange i),decide_eq_true (not_lt.mp t)⟩))
    have p := (rank_le (least _ _ w)).trans (r1 _ s)
    have e := bill G z (ordered G) id order
    have d := v.2.2.2.1
    have h : (scan G u b).2.length ≤ heavy G z q := v.2.2.1.length_le
    change heavy G z (kruskal G) + _ = rank b at e
    omega
inductive ScanEvent | compare | label

/-- A scan tests component equality for every edge and writes a full label
table when the edge joins components. Edge sorting has its own cost. -/
def measuredScan (g : EdgeArray n m) :
    List (Fin m) → Lab n → Measured ScanEvent (Lab n × List (Fin m))
  | [], f => .pure (f,[])
  | e::es, f =>
    (Measured.tick ScanEvent (decide (f (g.x e) = f (g.y e)))).bind fun same =>
      if same then measuredScan g es f else
        (Measured.materialize ScanEvent (fun i : Fin n =>
          if f i = f (g.y e) then f (g.x e) else f i)).bind fun next =>
            (measuredScan g es next).map fun r => (r.1, e::r.2)

theorem measuredScan_exact (g : EdgeArray n m) (es : List (Fin m)) (f : Lab n) :
    let r := scan g es f
    measuredScan g es f = ⟨r, es.length + r.2.length * n⟩ := by
  induction es generalizing f with
  | nil => simp [scan, measuredScan, Measured.pure]
  | cons e es ih =>
    by_cases h : f (g.x e) = f (g.y e)
    · simp [scan, measuredScan, Measured.bind, h, ih]
      omega
    · simp [scan, measuredScan, Measured.bind, h, Measured.materialize_exact,
        Measured.map, ih, merge, Nat.succ_mul]
      omega

def measuredKruskal (g : EdgeArray n m) := (measuredScan g (ordered g) id).map Prod.snd

theorem measuredKruskal_exact (g : EdgeArray n m) :
    measuredKruskal g = ⟨kruskal g, m + (kruskal g).length * n⟩ := by
  have len : (ordered g).length = m := by simp [ordered]
  simp only [measuredKruskal, measuredScan_exact, Measured.map, kruskal, len]

end AlgorithmAnalysis.Forest
