module
public import AlgorithmAnalysis.Graphs.Forests.TightComponents

/-!
# Pricing an entering arc

The least reduced cost of entering a source component is a lower
bound on every spanning solution's charge for this cut. Subtract it
from all entering arcs. A solution of the reduced problem only needs
its first entrance. Old tight arcs can connect its head to the rest of
the component at zero cost.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Measured Finset
variable {n m : ℕ}

def Nonnegative (w : Cost m) := ∀ i, 0 ≤ w i

@[macro_inline] def lower (G : EdgeArray n m) (X : Mask n) (w : Cost m) (d : ℤ) :=
  cache fun i => if enters G X i then w i - d else w i

def choose (G : EdgeArray n m) (X : Mask n) (w : Cost m) :=
  (ArcSelect.scan (enters G X) w (List.finRange m)).reprice Work 1

def Price (G : EdgeArray n m) (X : Mask n) (w : Cost m) (d : ℤ) :=
  (∃ i, enters G X i ∧ w i = d) ∧ ∀ i, enters G X i → d ≤ w i

def Choice (G : EdgeArray n m) (r : Fin n) (X : Mask n) (w : Cost m) : Option (Fin m) → Prop
  | none => ¬ ∃ P, Spans G r P
  | some i => Price G X w (w i)

def patch (G : EdgeArray n m) (X : Mask n) (w : Cost m) (P : Mask m) (a : Option (Fin m)) :=
  fun i => (some i == a) || tight w i || avoid P (enters G X) i

variable {G : EdgeArray n m} {r : Fin n} {w : Cost m} {X : Mask n}
  {d : ℤ} {P Q : Mask m} {a : Fin m}

theorem choose_spec (src : Source G r w X) :
    (choose G X w).Ensures m (Choice G r X w) := by
  obtain ⟨cost,ok⟩ := ArcSelect.scan_spec (enters G X) w (List.finRange m)
  refine ⟨by simp [choose,Measured.reprice,cost],?_⟩
  simp only [choose,Measured.reprice]
  cases e : (ArcSelect.scan (enters G X) w (List.finRange m)).value with
  | none =>
    rw [e] at ok
    rintro ⟨_,span⟩
    obtain ⟨i,_,hit,_⟩ := src.entry span
    exact ok i (List.mem_finRange i) hit
  | some i =>
    rw [e] at ok
    exact ⟨⟨i,ok.2.1,rfl⟩,fun j => ok.2.2 j (List.mem_finRange _)⟩

theorem Price.nonnegative (p : Price G X w d) (nonneg : Nonnegative w) :
    Nonnegative (lower G X w d) := by
  intro i
  simp only [lower,cache_at]
  split
  next h => exact sub_nonneg.mpr (p.2 i h)
  next => exact nonneg _

theorem Price.progress (p : Price G X w d) (src : Source G r w X) :
    potential G (tight (lower G X w d)) < potential G (tight w) := by
  have inc (i) (h : tight w i) : tight (lower G X w d) i := by
    simpa [lower,src.closed h,tight] using h
  obtain ⟨i,edge,eq⟩ := p.1
  have hit : tight (lower G X w d) i := by simp [tight,lower,edge,eq]
  obtain ⟨v,hv,_,rfl⟩ := src
  simp [enters,side] at edge
  exact decreases inc hv hit edge.1 edge.2

theorem Source.lower_bound (src : Source G r w X) (p : Price G X w d)
    (nonneg : Nonnegative w) (span : Spans G r Q) :
    bill (lower G X w d) Q + d ≤ bill w Q := by
  obtain ⟨i,hi,hit,_⟩ := src.entry span
  obtain ⟨a,_,eq⟩ := p.1
  have pos : 0 ≤ d := eq ▸ nonneg a
  have pt (j) : (if Q j then lower G X w d j else 0) + (if j = i then d else 0) ≤
      (if Q j then w j else 0) := by
    by_cases h : j = i
    · subst j
      simp [lower,hi,hit]
    · simp only [lower,cache_at,ite_eq_right h]
      split_ifs <;> omega
  have sum := sum_le_sum (s := univ) (fun j _ => pt j)
  simpa [bill,sum_add_distrib] using sum

theorem enter_inside (G : EdgeArray n m) (X : Mask n) (a : Fin m) (ha : enters G X a) :
    X (G.y a) := (Bool.and_eq_true _ _).mp ha |>.2

theorem Source.patch_spans (src : Source G r w X) (span : Spans G r P)
    (cross : enters G X a) (path : Reaches G (avoid P (enters G X)) r (G.x a)) :
    Spans G r (patch G X w P (some a)) := by
  let S := patch G X w P (some a)
  have retained (i) (hi : avoid P (enters G X) i) : S i := by simp [S,patch,hi]
  have start : Reaches G S r (G.y a) :=
    move (lift path retained) (by simp [S,patch])
  apply span.rewire
  intro i hi
  by_cases edge : enters G X i
  · have p := src.join (enter_inside _ _ _ cross) (enter_inside _ _ _ edge)
    exact .inr (start.append (lift p (fun j hj => by simp [S,patch,hj])))
  · exact .inl (retained _ (by simp [avoid,hi,edge]))

theorem Price.patch_bound (p : Price G X w d) (nonneg : Nonnegative w)
    (ha : P a) (cross : enters G X a) :
    bill w (patch G X w P (some a)) ≤ bill (lower G X w d) P + d := by
  have pt (i) : (if patch G X w P (some a) i then w i else 0) ≤
      (if P i then lower G X w d i else 0) + (if i = a then d else 0) := by
    by_cases eq : i = a
    · subst i
      simp [patch,lower,ha,cross]
    · have pos := p.nonnegative nonneg i
      simp [patch,eq,tight,avoid]
      by_cases hit : enters G X i
      · simp [hit]
        split_ifs <;> omega
      · simp [hit,lower]
        split_ifs <;> grind
  have sum := sum_le_sum (s := univ) (fun i _ => pt i)
  simpa [bill,sum_add_distrib] using sum

theorem Source.patch_spec (src : Source G r w X) (p : Price G X w d)
    (nonneg : Nonnegative w) (opt : Cheapest G r (lower G X w d) P) (ha : P a)
    (cross : enters G X a) (path : Reaches G (avoid P (enters G X)) r (G.x a)) :
    Cheapest G r w (patch G X w P (some a)) := by
  refine ⟨src.patch_spans opt.1 cross path,fun Q span => ?_⟩
  exact (p.patch_bound nonneg ha cross).trans
    ((add_le_add_left (opt.2 Q span) d).trans (src.lower_bound p nonneg span))

theorem cheapest_tight (nonneg : Nonnegative w) (span : Spans G r (tight w)) :
    Cheapest G r w (tight w) := by
  refine ⟨span,fun Q _ => ?_⟩
  apply sum_le_sum
  intro i _
  have := nonneg i
  simp only [tight,beq_iff_eq]
  split_ifs <;> omega

end AlgorithmAnalysis.Arborescence
