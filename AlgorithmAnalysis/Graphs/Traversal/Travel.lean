module
public import AlgorithmAnalysis.Graphs.Traversal.Functional

/-!
# Directed distance in a successor graph

Off a cycle, the difference of the stem lengths is the only possible
distance. On a cycle, the phases determine a residue and the stem gives
a lower bound. A single binary jump tests the candidate destination.
-/
@[expose] public section
namespace AlgorithmAnalysis.Functional
open Function Measured Lifting Cycle
variable {n k i : ℕ} {p : Row n} {x y : Fin n} {a b : Label n}

theorem Decomposes.return_iff (s : Decomposes p k x a) (j : ℕ) :
    a.stem ≤ j ↔ ∃ d > 0, p^[j] x = p^[j+d] x := by
  constructor
  · intro h
    refine ⟨a.period,s.orbit.1,(repeat_iff p s.orbit (by have := s.orbit.1; omega)).mpr ?_⟩
    exact ⟨h,by simp⟩
  · rintro ⟨d,h,e⟩
    exact ((repeat_iff p s.orbit (by omega : j < j+d)).mp e).1

theorem Decomposes.shift (s : Decomposes p k x a) (t : Decomposes p k y b)
    (hit : p^[i] x = y) : b.stem = a.stem - i := by
  have law (j : ℕ) : b.stem ≤ j ↔ a.stem ≤ j+i := by
    rw [t.return_iff,s.return_iff]
    refine exists_congr fun d => ?_
    rw [show j+i+d = (j+d)+i by omega,iterate_add_apply p j i,iterate_add_apply p (j+d) i,hit]
  have := (law b.stem).mp le_rfl
  have := (law (a.stem-i)).mpr (by omega)
  omega

theorem Decomposes.component (s : Decomposes p k x a) (t : Decomposes p k y b)
    (wide : n < 2^k) (hit : p^[i] x = y) : a.anchor = b.anchor := by
  have ha := s.bound
  have hb := t.bound
  apply le_antisymm
  · rw [← t.atPhase,← hit,← iterate_add_apply]
    exact s.minimum _ (by omega)
  · obtain ⟨d,_,e⟩ := representative s.orbit
      (show a.stem ≤ 2^k+i by omega) (show a.stem ≤ 2^k+a.phase by omega)
    rw [← s.atPhase,← e,iterate_add_apply p (2^k) i,hit,← iterate_add_apply]
    exact t.minimum _ (by omega)

theorem Decomposes.phase_eq (s : Decomposes p k x a) (t : Decomposes p k y b)
    (wide : n < 2^k) (hit : p^[i] x = y) : i+b.phase ≡ a.phase [MOD a.period] := by
  have e : p^[2^k+(i+b.phase)] x = p^[2^k+a.phase] x := by
    rw [show 2^k+(i+b.phase)=2^k+b.phase+i by omega,iterate_add_apply p _ i,hit,
      t.atPhase,s.atPhase,s.component t wide hit]
  have h := s.bound
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ((periodic s.orbit
    (by omega : a.stem ≤ 2^k+(i+b.phase)) (by omega : a.stem ≤ 2^k+a.phase)).mp e)

def candidate (a b : Label n) :=
  if b.stem = 0 then a.stem + gap a.period (a.stem+b.phase) a.phase
  else a.stem - b.stem

theorem Decomposes.bound_candidate (s : Decomposes p k x a) (b : Label n) :
    candidate a b < n := by
  have := s.bound
  have := (gap_spec s.orbit.1 (a.stem+b.phase) a.phase).1
  unfold candidate
  split <;> omega

theorem Decomposes.first (s : Decomposes p k x a) (t : Decomposes p k y b)
    (wide : n < 2^k) (hit : p^[i] x = y) :
    candidate a b ≤ i ∧ p^[candidate a b] x = y := by
  have h := s.shift t hit
  rw [candidate]
  split
  next isCycle =>
    obtain ⟨u,v⟩ := gap_spec s.orbit.1 (a.stem+b.phase) a.phase
    let d := gap a.period (a.stem+b.phase) a.phase
    have e : a.stem+d+b.phase ≡ i+b.phase [MOD a.period] := by
      rw [show a.stem+d+b.phase=a.stem+b.phase+d by omega]
      exact v.trans (s.phase_eq t wide hit).symm
    have c := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e
    have dEq : d ≡ i-a.stem [MOD a.period] := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl a.stem)
      rw [Nat.add_sub_of_le (by omega : a.stem ≤ i)]
      exact c
    have w : d = (i-a.stem)%a.period := by
      unfold Nat.ModEq at dEq
      rwa [Nat.mod_eq_of_lt u] at dEq
    change a.stem+d ≤ i ∧ _
    have q := Nat.mod_le (i-a.stem) a.period
    exact ⟨by omega,((periodic s.orbit (Nat.le_add_right _ _) (by omega : a.stem ≤ i)).mpr c).trans hit⟩
  next off => rw [show a.stem - b.stem = i by omega]; exact ⟨le_rfl,hit⟩

def query (z : Index n) (x y : Fin n) : Measured Test (Option ℕ) :=
  let d := candidate (z.label x) (z.label y)
  (jump z.rows d x).bind fun u => tick Test (if u=y then some d else none)

def Shortest (p : Row n) (x y : Fin n) : Option ℕ → Prop
  | none => ∀ i, p^[i] x ≠ y
  | some d => p^[d] x = y ∧ ∀ i, p^[i] x = y → d ≤ i

theorem Ready.query_spec {z : Index n} (r : Ready p z) (x y : Fin n) :
    let q := query z x y
    q.cost = levels n + 1 ∧ Shortest p x y q.value := by
  have wide : n < 2^levels n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have s := r.labels x
  have t := r.labels y
  have b := (s.bound_candidate (z.label y)).trans wide
  simp only [query,r.rows,jump_spec _ _ _ _ b,Measured.bind,tick]
  refine ⟨trivial,?_⟩
  split
  next e => exact ⟨e,fun _ h => (s.first t wide h).1⟩
  next ne => exact fun _ h => ne (s.first t wide h).2

theorem Ready.common {z : Index n} (r : Ready p z) (x y : Fin n) :
    (z.label x).anchor = (z.label y).anchor ↔ ∃ i j, p^[i] x = p^[j] y := by
  have wide : n < 2^levels n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  constructor
  · exact fun h => ⟨_,_,(r.labels x).atPhase.trans (h.trans (r.labels y).atPhase.symm)⟩
  · rintro ⟨i,j,h⟩
    exact ((r.labels x).component (r.labels _) wide h).trans
      ((r.labels y).component (r.labels _) wide (rfl : p^[j] y = _)).symm

end AlgorithmAnalysis.Functional
