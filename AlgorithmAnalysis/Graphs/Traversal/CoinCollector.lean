module
public import AlgorithmAnalysis.Graphs.Traversal.ComponentScores

/-!
# Collecting a reward once per visited vertex

A walk may revisit vertices, so its reward is a sum over its support.
Every component can be toured from its representative and back.
A crossing arc then leads to components disjoint from the one just
toured. These facts lift a best condensation path to an original walk.
-/
@[expose] public section
namespace AlgorithmAnalysis.Condensation
open Finset Bucket Search Measured
variable {n : ℕ} {a : Row n} {x y z : V n} {S T : Finset (V n)}

inductive Trip (a : Row n) : V n → V n → Finset (V n) → Prop
  | stop (x : V n) : Trip a x x {x}
  | step {x y z : V n} {S : Finset (V n)} : y ∈ a x → Trip a y z S → Trip a x z (insert x S)

theorem Trip.source (h : Trip a x y S) : x ∈ S := by cases h <;> simp

theorem Trip.reaches (h : Trip a x y S) (e : z ∈ S) : Path a x z := by
  induction h with
  | stop => rw [mem_singleton.mp e]; exact .root
  | step p _ ih =>
    rcases mem_insert.mp e with rfl|l
    · exact .root
    · exact (Path.step .root p).append (ih l)

theorem Trip.append (h : Trip a x y S) (p : Trip a y z T) : Trip a x z (S ∪ T) := by
  induction h with
  | stop => simpa [p.source] using p
  | step e _ ih =>
    rw [insert_union]
    exact .step e (ih p)

theorem path_trip (p : Path a x y) : ∃ S, Trip a x y S := by
  induction p with
  | root => exact ⟨_,.stop _⟩
  | step _ e ih =>
    obtain ⟨S,h⟩ := ih
    exact ⟨_,h.append (.step e (.stop _))⟩

variable {es : Edges n} {q : Partition n} {d w : Weights n}

theorem Correct.tour (h : Correct es q) (v : V n) (s : Finset (V n)) (all : s ⊆ cell q v) :
    ∃ t, Trip (adj es) v v t ∧ s ⊆ t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.stop _,empty_subset _⟩
  | insert r s _ ih =>
    obtain ⟨t,p,m⟩ := ih ((subset_insert r s).trans all)
    have e := (mem_filter.mp (all (mem_insert_self _ _))).2
    obtain ⟨u,l⟩ := path_trip (h.back r)
    obtain ⟨z,b⟩ := path_trip (h.forward r)
    rw [e] at l b
    exact ⟨_,p.append (l.append b),insert_subset
      (mem_union_right _ (mem_union_right _ b.source)) (m.trans subset_union_left)⟩

def Good (es : Edges n) (q : Partition n) (w d : Weights n) :=
  ∀ v, Recurrence (adj (project q es)) (prize q w) d v

theorem Good.upper (ok : Good es q w d) (h : Trip (adj es) x y S) :
    (∑ v ∈ cell q (q.root x) ∪ S, w v) ≤ d (q.root x) := by
  have mem (x : V n) : x ∈ cell q (q.root x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  induction h with
  | stop x => simpa [mem x,prize] using (ok (q.root x)).1
  | @step x y z s e _ ih =>
    rw [union_insert,insert_eq_of_mem (mem_union_left _ (mem x))]
    by_cases eq : q.root x=q.root y
    · rw [eq]; exact ih
    have m := (project_iff q es _ _).mpr ⟨x,y,e,rfl,rfl⟩
    have l := (ok _).2.1 _ m (Ne.symm eq)
    have sub : (∑ v ∈ s, w v) ≤ d (q.root y) :=
      (sum_le_sum_of_subset subset_union_right).trans ih
    have t := sum_union_inter (s₁ := cell q (q.root x)) (s₂ := s) (f := w)
    unfold prize at l
    omega

theorem Good.attain (h : Correct es q) (ok : Good es q w d) (r : V n) :
    ∃ z S, Trip (adj es) r z S ∧ d r ≤ ∑ x ∈ S, w x := by
  have aux (k : ℕ) (r : V n) (cap : pos q r+k ≥ n) :
      ∃ z S, Trip (adj es) r z S ∧ d r ≤ ∑ x ∈ S, w x := by
    induction k generalizing r with
    | zero =>
      have b := List.idxOf_lt_length_iff.mpr (h.perm.mem_iff.mpr (List.mem_finRange r))
      rw [h.perm.length_eq,List.length_finRange] at b
      unfold pos at cap
      omega
    | succ k ih =>
      obtain ⟨t,p,sub⟩ := h.tour r (cell q r) (Finset.Subset.refl _)
      rcases (ok r).2.2 with zero|⟨v,edge,ne,up⟩
      · exact ⟨_,_,p,zero.trans_le (sum_le_sum_of_subset sub)⟩
      have lt := h.increases _ _ edge ne
      obtain ⟨z,s,f,b⟩ := ih v (by omega)
      obtain ⟨x,y,e,xr,yv⟩ := (project_iff _ _ _ _).mp edge
      obtain ⟨u,rx⟩ := path_trip (h.back x)
      obtain ⟨a,yq⟩ := path_trip (h.forward y)
      rw [xr] at rx
      rw [yv] at yq
      have dis : Disjoint (cell q r) s := by
        refine disjoint_left.mpr fun i m l => ?_
        have fix : q.root v=v := by rw [← yv,h.fixed]
        have earlier := h.monotone (f.reaches l)
        rw [fix,(mem_filter.mp m).2] at earlier
        exact lt.not_ge earlier
      refine ⟨_,_,((p.append rx).append (.step e yq)).append f,?_⟩
      have smaller : cell q r ∪ s ⊆ (t ∪ u ∪ insert x a) ∪ s :=
        union_subset (sub.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))) subset_union_right
      apply le_trans _ (sum_le_sum_of_subset smaller)
      rw [sum_union dis,up]
      exact Nat.add_le_add_left b _
  exact aux n r (by omega)

def collect (es : Edges n) (w : Weights n) :=
  (splitGraph es).bind fun q => (prepare q es w).bind fun d => peak d q.order

def Feasible (es : Edges n) (s : Finset (V n)) :=
  s=∅ ∨ ∃ x y, Trip (adj es) x y s

theorem collect_spec (es : Edges n) (w : Weights n) :
    let z := collect es w
    z.cost = 7*n+6*es.length ∧
    (∀ S, Feasible es S → (∑ x ∈ S, w x) ≤ z.value) ∧
    ∃ S, Feasible es S ∧ (∑ x ∈ S, w x) = z.value := by
  obtain ⟨c,h⟩ := splitGraph_spec es
  obtain ⟨a,b⟩ := h.prepare_spec w
  let q := (splitGraph es).value
  let d := (prepare q es w).value
  have ok : Good es q w d := b
  obtain ⟨t,all,hit⟩ := peak_spec d q.order
  have upper (s) (f : Feasible es s) : (∑ x ∈ s, w x) ≤ (peak d q.order).value := by
    rcases f with rfl|⟨x,y,m⟩
    · simp
    exact ((sum_le_sum_of_subset subset_union_right).trans (ok.upper m)).trans
      (all _ (h.perm.mem_iff.mpr (List.mem_finRange _)))
  refine ⟨?_,upper,?_⟩
  · rw [h.perm.length_eq,List.length_finRange] at t
    change (splitGraph es).cost + ((prepare q es w).cost + (peak d q.order).cost) = _
    unfold q at *
    omega
  · rcases hit with zero|⟨r,_,e⟩
    · exact ⟨∅,.inl rfl,(sum_empty).trans zero.symm⟩
    obtain ⟨z,s,f,l⟩ := ok.attain h r
    have fs : Feasible es s := .inr ⟨_,_,f⟩
    exact ⟨_,fs,le_antisymm (upper s fs) (e.trans_le l)⟩

end AlgorithmAnalysis.Condensation
