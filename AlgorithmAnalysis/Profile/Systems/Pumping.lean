module
public import AlgorithmAnalysis.Profile.Systems.Iteration

/-!
# Productive cycles and costs from a given state

A cycle matters to a query only if its entry is reachable from the start
and a successful suffix is available. The cycle test works for individual
coordinates as well as for the entire cost vector.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.System
open Finset
variable {S I : Type} {M : System S I} {s t z : S} {a b v : I → ℕ} {k : ℕ}

/-- A prefix need not end in an accepting state. -/
inductive Segment (M : System S I) : S → (I → ℕ) → S → Prop
  | nil {s : S} : Segment M s 0 s
  | step {s t z : S} {a b : I → ℕ} (e : M.edge s a t) (q : Segment M t b z) :
      Segment M s (a+b) z

theorem Segment.chain (p : M.Segment s a t) (q : M.Segment t b z) :
    M.Segment s (a+b) z := by
  induction p with
  | nil => simpa using q
  | step e _ ih => rw [add_assoc]; exact .step e (ih q)

theorem Segment.follow (p : M.Segment s a t) (q : M.Run t k b) :
    ∃ n, M.Run s n (a+b) := by
  induction p with
  | nil => rw [zero_add]; exact ⟨_,q⟩
  | step e _ ih =>
    obtain ⟨_,u⟩ := ih q
    rw [add_assoc]
    exact ⟨_,.step e u⟩

def Reaches (M : System S I) (s t : S) := ∃ a, M.Segment s a t

@[refl] theorem Reaches.refl (M : System S I) (s : S) : M.Reaches s s := ⟨_,.nil⟩

theorem Reaches.trans (p : M.Reaches s t) (q : M.Reaches t z) : M.Reaches s z :=
  ⟨_,p.choose_spec.chain q.choose_spec⟩

theorem Reaches.edge (h : M.edge s v t) : M.Reaches s t := ⟨_,.step h .nil⟩

def Pump (M : System S I) (s : S) (i : I) :=
  ∃ t, M.Reaches s t ∧ (∃ c, M.Segment t c t ∧ 0 < c i) ∧ ∃ k v, M.Run t k v

def Unbounded (M : System S I) (s : S) (i : I) :=
  ∀ m : ℕ, ∃ k v, M.Run s k v ∧ m ≤ v i

theorem Pump.before {i : I} (h : M.Pump t i) (q : M.Reaches s t) : M.Pump s i := by
  obtain ⟨z,p,r⟩ := h
  exact ⟨z,q.trans p,r⟩

theorem Pump.unbounded {i : I} (h : M.Pump s i) : M.Unbounded s i := by
  obtain ⟨t,⟨a,p⟩,⟨c,q,pos⟩,k,v,endAt⟩ := h
  have repeatAt (m : ℕ) : ∃ l b, M.Run t l b ∧ m ≤ b i := by
    induction m with
    | zero => exact ⟨_,_,endAt,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨_,b,u,le⟩ := ih
      obtain ⟨_,r⟩ := q.follow u
      exact ⟨_,_,r,by simp only [Pi.add_apply]; omega⟩
  intro m
  obtain ⟨_,b,u,le⟩ := repeatAt m
  obtain ⟨_,r⟩ := p.follow u
  exact ⟨_,_,r,le.trans (Nat.le_add_left _ _)⟩

/-- The states in `D` include every vertex of the execution. -/
inductive Inside (M : System S I) (D : Finset S) : S → ℕ → (I → ℕ) → Prop
  | stop {s : S} (mem : s ∈ D) (h : M.accepts s) : Inside M D s 0 0
  | step {s t : S} {a b : I → ℕ} {k : ℕ} (mem : s ∈ D) (e : M.edge s a t)
      (q : Inside M D t k b) : Inside M D s (k+1) (a+b)

variable {D : Finset S}

theorem Inside.run (p : M.Inside D s k v) : M.Run s k v := by
  induction p with
  | stop _ h => exact .stop h
  | step _ e _ ih => exact .step e ih

theorem Run.inside [Fintype S] (p : M.Run s k v) : M.Inside univ s k v := by
  induction p with
  | stop h => exact .stop (mem_univ _) h
  | step e _ ih => exact .step (mem_univ _) e ih

theorem Inside.split [DecidableEq S] (p : M.Inside D s k v) (z : S) :
    M.Inside (D.erase z) s k v ∨
    ∃ m ≤ k, ∃ a b, v = a+b ∧ M.Segment s a z ∧ M.Inside D z m b := by
  induction p with
  | @stop s mem h =>
    by_cases e : s = z
    · subst s
      exact .inr ⟨_,le_rfl,_,_,(zero_add _).symm,.nil,.stop mem h⟩
    · exact .inl (.stop (mem_erase.mpr ⟨e,mem⟩) h)
  | @step s t a b m mem e q ih =>
    by_cases eq : s = z
    · subst s
      exact .inr ⟨_,le_rfl,_,_,(zero_add _).symm,.nil,.step mem e q⟩
    rcases ih with rest|⟨l,le,u,w,rfl,p,r⟩
    · exact .inl (.step (mem_erase.mpr ⟨eq,mem⟩) e rest)
    · exact .inr ⟨l,le.trans (Nat.le_succ _),_,_,(add_assoc _ _ _).symm,.step e p,r⟩

/-- Simultaneously preserve any collection of coordinates with no productive cycle. -/
theorem Inside.shorten (p : M.Inside D s k v) (J : I → Prop)
    (safe : ∀ i, J i → ¬ M.Pump s i) :
    ∃ m < D.card, ∃ w, M.Run s m w ∧ ∀ i, J i → v i = w i := by
  classical
  induction k using Nat.strong_induction_on generalizing s v D with
  | ind k ih =>
    cases p with
    | stop mem ok => exact ⟨0,card_pos.mpr ⟨_,mem⟩,_,.stop ok,fun _ _ => rfl⟩
    | @step _ t a b k mem e q =>
      rcases q.split s with rest|⟨l,le,u,w,rfl,back,r⟩
      · obtain ⟨j,lt,z,p,eq⟩ := ih k (by omega) rest fun i hi pump =>
          safe i hi (pump.before (.edge e))
        refine ⟨j+1,by rw [← card_erase_add_one mem]; omega,_,.step e p,?_⟩
        intro i hi
        simp only [Pi.add_apply,eq i hi]
      · obtain ⟨j,lt,z,p,eq⟩ := ih l (by omega) r safe
        refine ⟨j,lt,_,p,?_⟩
        intro i hi
        have left : (a+u) i = 0 := by
          by_contra! ne
          exact safe i hi ⟨s,.refl _ _,⟨_,.step e back,Nat.pos_of_ne_zero ne⟩,_,_,r.run⟩
        rw [← add_assoc, Pi.add_apply, left, zero_add, eq i hi]

theorem Run.short [Fintype S] (p : M.Run s k v) (safe : ∀ i, ¬ M.Pump s i) :
    ∃ m < Fintype.card S, M.Run s m v := by
  obtain ⟨m,lt,w,q,eq⟩ := p.inside.shorten (fun _ => True) fun i _ => safe i
  exact ⟨m,lt,funext (fun i => eq i trivial) ▸ q⟩

end AlgorithmAnalysis.Profile.System

namespace AlgorithmAnalysis.Profile.Network
variable {I : Type} [Fintype I] {n : ℕ} (N : Network n I) (s : Fin n) (i : I)

/-- Every bounded coordinate has a witness within the finite horizon. -/
theorem pump_iff : N.system.Pump s i ↔ N.system.Unbounded s i := by
  refine ⟨fun h => h.unbounded,?_⟩
  intro h
  by_contra none
  obtain ⟨k,v,p,big⟩ := h (n * N.heaviest i + 1)
  obtain ⟨m,lt,w,q,eq⟩ := p.inside.shorten (· = i) (by rintro _ rfl; exact none)
  have mn : m < n := by simpa using lt
  have upper := (N.run_weight q i).trans (Nat.mul_le_mul_right _ mn.le)
  rw [eq i rfl] at big
  omega

end AlgorithmAnalysis.Profile.Network
