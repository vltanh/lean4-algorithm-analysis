module
public import AlgorithmAnalysis.Graphs.Traversal.CliqueBranches

/-!
# Bron–Kerbosch enumeration with an excluded pivot

When an excluded vertex is available, branch on one of its
nonneighbors. If no such candidate exists the excluded vertex would
extend every possible completion. A maximum-degree bound limits
the size of each recursive inclusion branch.
-/
@[expose] public section
namespace AlgorithmAnalysis.BronKerbosch
open Finset Measured
variable {n : ℕ} {g : Graph n} {P X : List (V n)} {v : V n}

def merge (v : V n) (l r : List (Finset (V n))) :=
  l.map (insert v) ++ r

theorem merge_spec (h : Simple g) (nd : P.Nodup) (mv : v ∈ P) {l r : List (Finset (V n))}
    (a : Answers g ((P.erase v).filter (g v)) (X.filter (g v)) l)
    (b : Answers g (P.erase v) (v::X) r) : Answers g P X (merge v l r) := by
  have left (S) : S ∈ l ↔ Goal g P X (insert v S) ∧ v ∉ S :=
    (a.2 _).trans (h.includeVertex nd mv _)
  have right (S) : S ∈ r ↔ Goal g P X S ∧ v ∉ S :=
    (b.2 _).trans (exclude nd mv _)
  refine ⟨List.nodup_append.mpr ⟨(List.nodup_map_iff_inj_on a.1).mpr ?_,b.1,?_⟩,?_⟩
  · intro s m t z eq
    have e := congrArg (fun x : Finset (V n) => x.erase v) eq
    simpa only [erase_insert ((left _).mp m).2,erase_insert ((left _).mp z).2] using e
  · intro x m y p e
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact ((right _).mp p).2 (e ▸ mem_insert_self _ _)
  · intro s
    rw [merge,List.mem_append,List.mem_map,right]
    constructor
    · rintro (⟨t,m,rfl⟩|⟨q,_⟩)
      · exact ((left _).mp m).1
      · exact q
    · intro q
      by_cases e : v ∈ s
      · exact .inl ⟨s.erase v,(left _).mpr ⟨by rwa [insert_erase e],notMem_erase _ _⟩,
          insert_erase e⟩
      · exact .inr ⟨q,e⟩

def neighbors (g : Graph n) (v : V n) : List (V n) → Measured Event (List (V n))
  | [] => .pure []
  | x::xs => (tick Event (g v x)).bind fun yes =>
    (neighbors g v xs).map fun ys => if yes then x::ys else ys

theorem neighbors_spec (g : Graph n) (v : V n) (xs : List (V n)) :
    neighbors g v xs = ⟨xs.filter (g v),xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [neighbors,Measured.bind,Measured.map,tick,ih,List.filter_cons,Nat.add_comm]

def enumerate (g : Graph n) : ℕ → List (V n) → List (V n) →
    Measured Event (List (Finset (V n)))
  | 0,_,X => tick Event (terminal X)
  | j+1,P,X => (tick Event ()).bind fun _ =>
    (pick g P X).bind fun
      | none => .pure (terminal X)
      | some v =>
        let ps := P.erase v
        (neighbors g v ps).bind fun l => (neighbors g v X).bind fun r =>
        (enumerate g j l r).bind fun a =>
        (enumerate g j ps (v::X)).map (merge v a)

def Degree (g : Graph n) (d : ℕ) :=
  ∀ v, (univ.filter fun x => g v x).card ≤ d

theorem degree_le {d : ℕ} (b : Degree g d) (v : V n) (h : P.Nodup) :
    (P.filter (g v)).length ≤ d := by
  rw [← List.toFinset_card_of_nodup (h.filter _)]
  exact (card_le_card (fun x m => mem_filter.mpr
    ⟨mem_univ _,(List.mem_filter.mp (List.mem_toFinset.mp m)).2⟩)).trans (b v)

def calls (d p : ℕ) := min (2^(p+1)-1) (1+p*2^(d+1))

theorem positive (d p : ℕ) : 1 ≤ calls d p := by
  unfold calls
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos p
  omega

theorem split_bound {p q d : ℕ} (a : q ≤ p) (b : q ≤ d) :
    1 + calls d q + calls d p ≤ calls d (p+1) := by
  unfold calls
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ a)
  have t := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ b)
  have := Nat.two_pow_pos (q+1)
  rw [Nat.pow_succ 2 (p+1),Nat.succ_mul]
  omega

def budget (n d p : ℕ) := calls d p * (2*n+1)

theorem enumerate_spec (h : Simple g) {d : ℕ} (b : Degree g d) (j : ℕ)
    (nd : P.Nodup) (cap : P.length+X.length ≤ n) (fuel : P.length ≤ j) :
    (enumerate g j P X).Ensures (budget n d P.length) (Answers g P X) := by
  induction j generalizing P X with
  | zero =>
    have e : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P
    exact ⟨Nat.le_trans (by omega : 1 ≤ 2*n+1) (Nat.le_mul_of_pos_left _ (positive _ _)),stop _ _⟩
  | succ j ih =>
    obtain ⟨c,m⟩ := pick_spec g P X
    simp only [enumerate,Measured.bind,tick,Ensures]
    cases eq : (pick g P X).value with
    | none =>
      rw [eq] at m
      refine ⟨?_,m⟩
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (positive d P.length))
      simp only [Measured.pure]; omega
    | some v =>
      rw [eq] at m
      have mem : v ∈ P := m
      have len := List.length_erase_of_mem mem
      have lt := List.length_pos_of_mem mem
      have np := nd.erase v
      have left := List.length_filter_le (g v) (P.erase v)
      have right := List.length_filter_le (g v) X
      obtain ⟨cx,ax⟩ := ih (X := X.filter (g v)) (np.filter (g v)) (by omega) (by omega)
      obtain ⟨cy,ay⟩ := ih (X := v::X) np (by simp only [List.length_cons]; omega) (by omega)
      simp only [neighbors_spec,Measured.map]
      refine ⟨?_,merge_spec h nd mem ax ay⟩
      have bound := split_bound left (degree_le b _ np)
      rw [show (P.erase v).length+1=P.length by omega] at bound
      have total := Nat.mul_le_mul_right (2*n+1) bound
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at total
      unfold budget at *
      omega

def solve (g : Graph n) := enumerate g n (List.finRange n) []

theorem solve_spec (h : Simple g) {d : ℕ} (b : Degree g d) :
    (solve g).Ensures (budget n d n) fun out => out.Nodup ∧ ∀ S, S ∈ out ↔ Maximal g S := by
  obtain ⟨c,z,q⟩ := enumerate_spec h b n (X := []) (List.nodup_finRange n) (by simp) (by simp)
  rw [List.length_finRange] at c
  exact ⟨c,z,fun S => (q S).trans (h.maximal S)⟩

theorem general (h : Simple g) :
    (solve g).Ensures ((2^(n+1)-1)*(2*n+1)) fun out =>
      out.Nodup ∧ ∀ S, S ∈ out ↔ Maximal g S := by
  have b : Degree g n := fun _ => (card_le_univ _).trans_eq (Fintype.card_fin n)
  exact (solve_spec h b).weaken (Nat.mul_le_mul_right _ (min_le_left _ _)) (fun _ e => e)

end AlgorithmAnalysis.BronKerbosch
