module
public import AlgorithmAnalysis.Profile.Basic

/-!
# Local certificates for attainable cost profiles

Fix the set of acceptable exits. A run can stop at such an exit, or continue
along any enabled step. Choosing every state as an exit observes every finite
prefix. Choosing the states returning a particular result observes just that
result. Edges may be silent, and branching may be infinite.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset

structure System (S I : Type) where
  accepts : S → Prop
  edge : S → (I → ℕ) → S → Prop

namespace System
variable {S I : Type} {M : System S I} {s t : S} {u v : I → ℕ} {n : ℕ}

/-- A run records both the number of transitions and the event totals. -/
inductive Run (M : System S I) : S → ℕ → (I → ℕ) → Prop
  | stop {s : S} (h : M.accepts s) : Run M s 0 0
  | step {s t : S} {a b : I → ℕ} {k : ℕ} (e : M.edge s a t) (r : Run M t k b) : Run M s (k+1) (a+b)

abbrev Table (S I : Type) := S → Finset (I → ℕ)
abbrev Rank (S I : Type) := S → (I → ℕ) → ℕ

structure Exact (M : System S I) (F : Table S I) : Prop where
  thin : ∀ s, Thin (F s)
  upper : ∀ {s : S} {n : ℕ} {v : I → ℕ}, M.Run s n v → ∃ w ∈ F s, v ≤ w
  attained : ∀ s, ∀ v ∈ F s, ∃ n, M.Run s n v

/-- Local obligations for a sound overapproximation. -/
structure Closed (M : System S I) (F : Table S I) : Prop where
  stop : ∀ s, M.accepts s → ∃ v ∈ F s, (0 : I → ℕ) ≤ v
  step : ∀ s a t, M.edge s a t → ∀ v ∈ F t, ∃ w ∈ F s, a + v ≤ w

/-- A lower witness descends even across transitions of charge zero. -/
structure Certificate (M : System S I) (F : Table S I) (r : Rank S I) : Prop where
  thin : ∀ s, Thin (F s)
  closed : M.Closed F
  justify : ∀ s, ∀ v ∈ F s, (M.accepts s ∧ v = 0) ∨
    ∃ a t w, M.edge s a t ∧ w ∈ F t ∧ v = a + w ∧ r t w < r s v

variable {F G : Table S I} {r : Rank S I}

theorem Closed.upper (h : M.Closed F) (p : M.Run s n v) : ∃ w ∈ F s, v ≤ w := by
  induction p with
  | stop ok => exact h.stop _ ok
  | step e _ ih =>
    obtain ⟨w,hw,le⟩ := ih
    obtain ⟨z,hz,high⟩ := h.step _ _ _ e _ hw
    exact ⟨z,hz,fun i => (Nat.add_le_add_left (le i) _).trans (high i)⟩

theorem Exact.closed (h : M.Exact F) : M.Closed F where
  stop _ e := h.upper (.stop e)
  step _ _ _ e _ hv := by
    obtain ⟨_,p⟩ := h.attained _ _ hv
    exact h.upper (.step e p)

theorem Exact.least (f : M.Exact F) (g : M.Closed G) (s : S) : Covered (F s) (G s) := by
  intro v hv
  obtain ⟨_,p⟩ := f.attained _ _ hv
  exact g.upper p

theorem Exact.unique (h : M.Exact F) (g : M.Exact G) : F = G := by
  funext s
  exact (h.thin s).unique (g.thin s) (h.least g.closed s) (g.least h.closed s)

/-- Every suffix of a maximal observation is maximal at the intermediate state. -/
theorem Exact.tail (h : M.Exact F) (e : M.edge s u t) (p : M.Run t n v)
    (mem : u + v ∈ F s) : v ∈ F t := by
  obtain ⟨w,hw,le⟩ := h.upper p
  obtain ⟨z,hz,hi⟩ := h.closed.step _ _ _ e _ hw
  have left : u + v ≤ u + w := fun i => Nat.add_le_add_left (le i) _
  have eq := h.thin _ _ mem _ hz (left.trans hi)
  have vw := add_left_cancel (le_antisymm left (hi.trans_eq eq.symm))
  exact vw.symm ▸ hw

/-- Select the shortest realization of each claimed point. -/
theorem Exact.ranked (h : M.Exact F) :
    ∃ r, M.Certificate F r ∧
      ∀ s, ∀ v ∈ F s, M.Run s (r s v) v ∧ ∀ k, M.Run s k v → r s v ≤ k := by
  classical
  let r (s : S) (v : I → ℕ) :=
    if hv : v ∈ F s then Nat.find (h.attained s v hv) else 0
  have best (s) (v) (hv : v ∈ F s) :
      M.Run s (r s v) v ∧ ∀ k, M.Run s k v → r s v ≤ k := by
    rw [show r s v = Nat.find (h.attained s v hv) by simp only [r,dite_eq_left hv]]
    exact ⟨Nat.find_spec (h.attained s v hv),fun _ hk => Nat.find_min' (h.attained s v hv) hk⟩
  refine ⟨r,⟨h.thin,h.closed,?_⟩,best⟩
  intro s v hv
  have p := (best s v hv).1
  generalize eq : r s v = n at p
  cases p with
  | stop endAt => exact .inl ⟨endAt,rfl⟩
  | step e q =>
    have t := h.tail e q hv
    exact .inr ⟨_,_,_,e,t,rfl,Nat.lt_succ_of_le ((best _ _ t).2 _ q)⟩

theorem Certificate.realize (h : M.Certificate F r) (hv : v ∈ F s) :
    ∃ k ≤ r s v, M.Run s k v := by
  suffices ∀ l, r s v ≤ l → ∃ k ≤ r s v, M.Run s k v from this _ le_rfl
  intro l
  induction l generalizing s v with
  | zero =>
    intro e
    rcases h.justify s v hv with ⟨ok,rfl⟩|⟨_,_,_,_,_,_,lt⟩
    · exact ⟨0,Nat.zero_le _,.stop ok⟩
    · omega
  | succ l ih =>
    intro e
    rcases h.justify s v hv with ⟨ok,rfl⟩|⟨a,t,w,edge,hw,rfl,lt⟩
    · exact ⟨0,Nat.zero_le _,.stop ok⟩
    obtain ⟨k,b,p⟩ := ih hw (by omega)
    exact ⟨k+1,by omega,.step edge p⟩

theorem Certificate.exact (h : M.Certificate F r) : M.Exact F where
  thin := h.thin
  upper := h.closed.upper
  attained _ _ hv := by
    obtain ⟨k,_,p⟩ := h.realize hv
    exact ⟨k,p⟩

theorem exact_iff (M : System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r :=
  ⟨fun e => ⟨_,e.ranked.choose_spec.1⟩,fun ⟨_,c⟩ => c.exact⟩

/-- Once a state has been used, a later residual witness in that state
would be comparable to it. Thinness and strict rank descent exclude this. -/
theorem Certificate.short_on (h : M.Certificate F r) (hv : v ∈ F s) (D : Finset S)
    (keep : ∀ t w, w ∈ F t → w ≤ v → r t w ≤ r s v → t ∈ D) :
    ∃ k < D.card, M.Run s k v := by
  classical
  induction D using Finset.strongInductionOn generalizing s v with
  | _ D ih =>
    have hs := keep s v hv le_rfl le_rfl
    rcases h.justify s v hv with ⟨ok,rfl⟩|⟨a,t,w,e,hw,rfl,lt⟩
    · exact ⟨0,card_pos.mpr ⟨_,hs⟩,.stop ok⟩
    have keep' : ∀ u z, z ∈ F u → z ≤ w → r u z ≤ r t w → u ∈ D.erase s := by
      intro u z hz le bound
      have b : z ≤ a+w := fun i => (le i).trans (Nat.le_add_left _ _)
      refine mem_erase.mpr ⟨?_,keep _ _ hz b (bound.trans lt.le)⟩
      rintro rfl
      have eq := h.thin _ z hz _ hv b
      rw [eq] at bound
      exact lt.not_ge bound
    obtain ⟨k,b,p⟩ := ih _ (erase_ssubset hs) hw keep'
    exact ⟨k+1,by rw [← card_erase_add_one hs]; omega,.step e p⟩

theorem exact_bounded_iff [Fintype S] (M : System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r ∧ ∀ s, ∀ v ∈ F s, r s v < Fintype.card S := by
  refine ⟨?_,fun ⟨_,h,_⟩ => h.exact⟩
  intro h
  obtain ⟨r,c,best⟩ := h.ranked
  refine ⟨r,c,?_⟩
  intro s v hv
  obtain ⟨k,b,p⟩ := c.short_on hv univ (fun _ _ _ _ _ => mem_univ _)
  exact lt_of_le_of_lt ((best _ _ hv).2 _ p) (by simpa using b)

end System
end AlgorithmAnalysis.Profile
