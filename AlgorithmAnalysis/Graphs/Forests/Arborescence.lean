module
public import AlgorithmAnalysis.Graphs.Forests.SourceRepair

/-!
# Minimum weight rooted arborescences

Translate signed weights to strictly positive costs. Recursively price
a source component of the zero cost subgraph that omits the root.
These cuts play the role of contractions. The count of components plus
the count of sources decreases on each recursive call.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Measured
variable {n m : ℕ}

def SearchResult (G : EdgeArray n m) (r : Fin n) (w : Cost m) : Option (Mask m) → Prop
  | none => ¬ ∃ P, Spans G r P
  | some P => Cheapest G r w P

def run (G : EdgeArray n m) (r : Fin n) : ℕ → Cost m → Measured Work (Option (Mask m))
  | 0, _ => Measured.pure none
  | k+1, w =>
    (select G r w).bind fun
      | none => Measured.pure (some (tight w))
      | some X =>
        (choose G X w).bind fun
          | none => Measured.pure none
          | some i =>
            (run G r k (lower G X w (w i))).bind fun
              | none => Measured.pure none
              | some P => (repair G r X w P).map some

def roundCost (n m : ℕ) := 5*n+10*m+1

theorem run_spec (G : EdgeArray n m) (r : Fin n) {k : ℕ} {w : Cost m}
    (nonneg : Nonnegative w) (fuel : potential G (tight w) ≤ k) :
    (run G r k w).Ensures (k*roundCost n m) (SearchResult G r w) := by
  induction k generalizing w with
  | zero =>
    have pos := (potential_bounds G (tight w) r).1
    omega
  | succ k ih =>
    have budget : (k+1)*roundCost n m = (5*n+5*m)+(m+(k*roundCost n m+(4*m+1))) := by
      rw [Nat.succ_mul]
      unfold roundCost
      omega
    rw [run,budget]
    apply (select_spec G r w).bind
    rintro (_|X) h
    · exact ⟨Nat.zero_le _,cheapest_tight nonneg h⟩
    change Source G r w X at h
    apply (choose_spec h).bind
    rintro (_|i) p
    · exact ⟨Nat.zero_le _,p⟩
    change Price G X w (w i) at p
    have room : potential G (tight (lower G X w (w i))) ≤ k :=
      Nat.le_of_lt_succ ((p.progress h).trans_le fuel)
    apply (ih (p.nonnegative nonneg) room).bind
    rintro (_|P) opt
    · exact ⟨Nat.zero_le _,opt⟩
    · apply (repair_spec h p nonneg opt).map
      exact fun _ ok => ok

/-- Translation by one minus the least edge weight. The empty graph
needs no shift. -/
def offset (G : EdgeArray n m) :=
  ((ArcSelect.scan (fun _ => true) G.w (List.finRange m)).reprice Work 1).map fun a =>
    a.elim 0 (fun i => 1-G.w i)

theorem offset_spec (G : EdgeArray n m) :
    (offset G).Ensures m (fun b => ∀ i, 0 < shifted G.w b i) := by
  obtain ⟨cost,ok⟩ := ArcSelect.scan_spec (fun _ => true) G.w (List.finRange m)
  refine ⟨by simp [offset,Measured.map,Measured.reprice,cost],?_⟩
  simp only [offset,Measured.reprice,Measured.map,shifted,cache_at]
  intro i
  cases e : (ArcSelect.scan (fun _ => true) G.w (List.finRange m)).value with
  | none =>
    rw [e] at ok
    exact False.elim (ok i (List.mem_finRange _) rfl)
  | some j =>
    rw [e] at ok
    have le := ok.2.2 i (List.mem_finRange _) rfl
    simp only [Option.elim_some]
    omega

def solve (G : EdgeArray n m) (r : Fin n) :=
  (offset G).bind fun b => run G r (2*n) (shifted G.w b)

def Result (G : EdgeArray n m) (r : Fin n) : Option (Mask m) → Prop
  | none => ¬ ∃ P, Spans G r P
  | some P => Minimum G r P

theorem solve_spec (G : EdgeArray n m) (r : Fin n) :
    (solve G r).Ensures (m+2*n*roundCost n m) (Result G r) := by
  apply (offset_spec G).bind
  intro b pos
  have h := run_spec G r (w := shifted G.w b) (fun i => (pos i).le)
    (potential_bounds _ _ r).2
  apply h.weaken le_rfl
  rintro (_|P) ok
  · exact ok
  · exact Cheapest.minimum ok pos

theorem exists_iff (G : EdgeArray n m) (r : Fin n) :
    (solve G r).value ≠ none ↔ ∃ P, Tree G r P := by
  have h := (solve_spec G r).2
  cases e : (solve G r).value with
  | none =>
    rw [e] at h
    exact iff_of_false (fun ne => ne rfl) (fun ⟨P,t⟩ => h ⟨P,t.paths⟩)
  | some P =>
    rw [e] at h
    exact iff_of_true (by simp) ⟨P,h.1⟩

end AlgorithmAnalysis.Arborescence
