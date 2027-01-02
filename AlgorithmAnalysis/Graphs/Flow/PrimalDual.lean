module
public import AlgorithmAnalysis.Graphs.Flow.PriceSearch

/-!
# A primal and dual step

A marked vertex with surplus net outflow ends the search. Sending a
unit along its path decreases the total imbalance. A search with no
residual exit yields a cut that forbids the prescribed balances.
-/
@[expose] public section
namespace AlgorithmAnalysis.MinCost
open Measured ArcSelect Finset
variable {n m : ℕ}

def choose (G : Network n m) (f : Flow m) (T : Forest n m) :=
  scan (crossing G f T) (slack G T.price) (arcs m)

def Selection (G : Network n m) (f : Flow m) (T : Forest n m) : Option (Arc m) → Prop
  | some a => Lightest G f T a
  | none => ∀ a, live G f a → T.mark (tail G a) → T.mark (head G a)

theorem choose_spec (G : Network n m) (f : Flow m) (T : Forest n m) :
    (choose G f T).Ensures (2*m) (Selection G f T) := by
  have h := scan_spec (crossing G f T) (slack G T.price) (arcs m)
  refine ⟨(h.1.trans (arcs_size m)).le,?_⟩
  unfold choose
  have ok := h.2
  cases e : (scan (crossing G f T) (slack G T.price) (arcs m)).value with
  | none =>
    rw [e] at ok
    intro a ha inside
    by_contra out
    exact ok _ (arcs_all a) (by simp [crossing,ha,inside,out])
  | some a =>
    rw [e] at ok
    have hit := ok.2.1
    simp [crossing] at hit
    exact ⟨hit.1.1,hit.1.2,by simp [hit.2],fun b => ok.2.2 b (arcs_all b)⟩

def Progress (G : Network n m) (d : Fin n → ℤ) (f : Flow m) :
    Option (Flow m × Price n) → Prop
  | none => ¬ ∃ g, Feasible G d g
  | some (g,p) => Bounded G g ∧ Dual G g p ∧ excess G d g + 1 = excess G d f

def send (f : Flow m) (T : Forest n m) (v : Fin n) :=
  (T.path v).map (fun z => (cache (augment f z.2),T.price))

theorem Ready.send_spec {G : Network n m} {d : Fin n → ℤ} {f : Flow m} {T : Forest n m}
    (ok : Ready G d f T) (b : Bounded G f) (v : Fin n)
    (seen : T.mark v) (high : d v < net G f v) :
    Progress G d f (send f T v) := by
  obtain ⟨⟨s,es⟩,e⟩ := Option.isSome_iff_exists.mp seen
  obtain ⟨src,path,_⟩ := ok.branch _ _ _ e
  obtain ⟨bound,dual,_⟩ := path.augment_spec b ok.dual
  simp only [send,e,Option.map_some,cache_eq,Progress]
  exact ⟨bound,dual,path.improves b ok.dual src high⟩

def grow (G : Network n m) (d : Fin n → ℤ) (f : Flow m) :
    ℕ → Forest n m → Measured Inspection (Option (Flow m × Price n))
  | 0, _ => Measured.pure none
  | k+1, T =>
    (choose G f T).bind fun
      | none => Measured.pure none
      | some a =>
        let R := extend G T a
        let v := head G a
        if d v < net G f v then Measured.pure (send f R v)
        else grow G d f k R

theorem grow_spec {G : Network n m} {d : Fin n → ℤ} {f : Flow m} {T : Forest n m}
    (b : Bounded G f) (ok : Ready G d f T) (lo : Low G d f T) {k : ℕ}
    (fuel : n < T.vertices.card + k) :
    (grow G d f k T).Ensures (k*(2*m)) (Progress G d f) := by
  induction k generalizing T with
  | zero =>
    have le := T.vertices.card_le_univ
    rw [Fintype.card_fin] at le
    omega
  | succ k ih =>
    rw [grow,Nat.succ_mul,add_comm]
    apply (choose_spec G f T).bind
    intro out sel
    cases out with
    | none => exact ⟨Nat.zero_le _,obstruction _ ok.root lo sel⟩
    | some a =>
      change Lightest G f T a at sel
      have next := ok.extend_spec sel
      dsimp only
      split
      next hi => exact ⟨Nat.zero_le _,next.send_spec b _ sel.enter hi⟩
      next hi =>
        have := sel.growth
        exact ih next (lo.step (le_of_not_gt hi)) (by omega)

theorem step_spec {G : Network n m} {d : Fin n → ℤ} {f : Flow m} {p : Price n}
    (b : Bounded G f) (dual : Dual G f p) (pos : 0 < excess G d f) :
    (grow G d f n (initial G d f p)).Ensures (n*(2*m)) (Progress G d f) := by
  obtain ⟨ok,low⟩ := initial_spec dual pos
  have := ok.size
  exact grow_spec b ok low (by omega)

end AlgorithmAnalysis.MinCost
