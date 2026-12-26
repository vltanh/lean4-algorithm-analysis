module
public import AlgorithmAnalysis.Profile.Systems.Pumping

/-!
# A finite stability test for a choice of counters

Only the rows reachable from a query can affect it. A selected set of
coordinates is bounded precisely when every new observation in those rows is
covered, on the selected coordinates, by a single earlier observation.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open AlgorithmAnalysis.Profile.System Finset

def ExactAt {S I : Type} (M : System S I) (s : S) (F : Finset (I → ℕ)) :=
  Thin F ∧ (∀ k v, M.Run s k v → ∃ w ∈ F, v ≤ w) ∧ ∀ w ∈ F, ∃ k, M.Run s k w

namespace Network
variable {I : Type} [Fintype I] {n : ℕ} (N : Network n I) (s : Fin n)

def Stable (J : I → Prop) :=
  ∀ t, N.system.Reaches s t → ∀ v ∈ (N.run (n+1)).value t, ∃ w ∈ (N.run n).value t,
    ∀ i, J i → v i ≤ w i

theorem Stable.upper {N : Network n I} {s : Fin n} {J : I → Prop}
    (h : N.Stable s J) {t : Fin n} {k : ℕ} {v : I → ℕ} (p : N.system.Run t k v)
    (reach : N.system.Reaches s t) :
    ∃ w ∈ (N.run n).value t, ∀ i, J i → v i ≤ w i := by
  induction p with
  | @stop t ok =>
    obtain ⟨x,hx,le⟩ := (N.through (n+1)).upper (.stop ok) (by omega)
    obtain ⟨w,hw,hi⟩ := h _ reach x hx
    exact ⟨w,hw,fun i j => (le i).trans (hi i j)⟩
  | @step t u a b k edge _ ih =>
    obtain ⟨x,hx,le⟩ := ih (reach.trans (.edge edge))
    obtain ⟨m,lt,q⟩ := (N.through n).attained _ _ hx
    obtain ⟨y,hy,mid⟩ := (N.through (n+1)).upper (.step edge q) (by omega)
    obtain ⟨w,hw,hi⟩ := h _ reach y hy
    exact ⟨w,hw,fun i j => (Nat.add_le_add_left (le i j) _).trans
      ((mid i).trans (hi i j))⟩

theorem stable_on (J : I → Prop) :
    N.Stable s J ↔ ∀ i, J i → ¬ N.system.Pump s i := by
  constructor
  · intro h i hi pump
    obtain ⟨k,v,p,gt⟩ := pump.unbounded (score (· i) ((N.run n).value s))
    obtain ⟨w,hw,le⟩ := h.upper p (.refl _ _)
    have lt : w i + 1 ≤ score (· i) ((N.run n).value s) :=
      Finset.le_sup (f := fun x => x i + 1) hw
    exact (Nat.not_succ_le_self _) (lt.trans (gt.trans (le i hi)))
  · intro safe t reach v hv
    obtain ⟨_,_,p⟩ := (N.through (n+1)).attained _ _ hv
    obtain ⟨m,lt,x,q,eq⟩ := p.inside.shorten J fun i j pump =>
      safe i j (pump.before reach)
    obtain ⟨w,hw,hi⟩ := (N.through n).upper q (by simpa using lt)
    exact ⟨w,hw,fun i j => (eq i j).le.trans (hi i)⟩

theorem stable_all :
    (∀ t, N.system.Reaches s t → (N.run n).value t = (N.run (n+1)).value t) ↔
      ∀ i, ¬ N.system.Unbounded s i := by
  simp_rw [← pump_iff]
  have e := (N.stable_on s (fun _ => True))
  simp only [forall_const] at e
  rw [← e]
  constructor
  · intro eq t reach v hv
    rw [← eq t reach] at hv
    exact ⟨v,hv,fun _ _ => le_rfl⟩
  · intro stable t reach
    apply ((N.through n).thin _).unique ((N.through (n+1)).thin _)
    · intro v hv
      obtain ⟨_,lt,p⟩ := (N.through n).attained _ _ hv
      exact (N.through (n+1)).upper p (by omega)
    · intro v hv
      obtain ⟨w,hw,le⟩ := stable _ reach v hv
      exact ⟨w,hw,fun i => le i trivial⟩

theorem stable_one (i : I) :
    (∀ t, N.system.Reaches s t →
      score (· i) ((N.run (n+1)).value t) ≤ score (· i) ((N.run n).value t)) ↔
      ¬ N.system.Unbounded s i := by
  rw [← pump_iff]
  have e := N.stable_on s (· = i)
  simp only [forall_eq] at e
  rw [← e]
  simp only [Stable,score_le_iff,forall_eq]

theorem local_exact : ExactAt N.system s ((N.run n).value s) ↔
    ∀ i, ¬ N.system.Unbounded s i := by
  constructor
  · intro h i unb
    obtain ⟨k,v,p,gt⟩ := unb (score (· i) ((N.run n).value s))
    obtain ⟨w,hw,le⟩ := h.2.1 k v p
    have lt : w i + 1 ≤ score (· i) ((N.run n).value s) :=
      Finset.le_sup (f := fun x => x i + 1) hw
    exact (Nat.not_succ_le_self _) (lt.trans (gt.trans (le i)))
  · intro safe
    refine ⟨(N.through n).thin _,fun _ _ p => ?_,?_⟩
    · obtain ⟨m,lt,q⟩ := p.short fun i pump => safe i pump.unbounded
      exact (N.through n).upper q (by simpa using lt)
    · intro w hw
      obtain ⟨_,_,p⟩ := (N.through n).attained _ _ hw
      exact ⟨_,p⟩

end Network
end AlgorithmAnalysis.Profile
