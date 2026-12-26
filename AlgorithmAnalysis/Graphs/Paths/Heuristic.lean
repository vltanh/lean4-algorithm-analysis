module
public import AlgorithmAnalysis.Graphs.Rules.Setting
public import AlgorithmAnalysis.Graphs.Paths.Bottleneck
public import AlgorithmAnalysis.Graphs.Paths.Johnson

/-!
# Goal searches on weighted graphs

A* carries the route cost plus the current heuristic. Consistency makes
this quantity nondecreasing even when some arc costs are negative.
Minimax search carries the largest arc weight, starting at negative infinity.
-/

@[expose] public section
namespace AlgorithmAnalysis.Setting

variable {n : ℕ}

open Closure

def heuristic (g : Input n) (s : Fin n) (h : Fin n → ℤ) : System n ℤ :=
  ⟨arcs g, fun x => if x = s then (h s : WithTop ℤ) else ⊤,
    fun x y a => a + (g x y).getD 0 + h y - h x⟩

def astar (g : Input n) (s t : Fin n) (h : Fin n → ℤ) :=
  (search (heuristic g s h) (fun x => x == t)).map (fun d => (d t).map (· - h t))

def consistent (g : Input n) (h : Fin n → ℤ) :=
  ∀ x y w, g x y = some w → h x ≤ w + h y

theorem heuristic_safe {g : Input n} {h : Fin n → ℤ} (s : Fin n) (ok : consistent g h) :
    Safe (heuristic g s h) := by
  intro x y e
  obtain ⟨w, eq⟩ := Scan.edge_iff.mp e
  have le := ok _ _ _ eq
  simp only [heuristic, eq, Option.getD_some]
  constructor
  · intro a b hab
    dsimp only
    omega
  · intro a; omega

/-- The heuristic contributions telescope along any walk. This identity
does not require the consistency condition used to choose the next vertex. -/
theorem heuristic_route {g : Input n} {s t : Fin n} {a : ℤ} (h : Fin n → ℤ) :
    Route (heuristic g s h) t a ↔ Walk g s t (a - h t) := by
  constructor
  · intro p
    induction p with
    | @start x b eq =>
      by_cases hx : x = s
      · subst x
        simp [heuristic] at eq
        rw [← eq, sub_self]
        exact .nil _
      simp [heuristic, hx] at eq
    | @step x y b _ e ih =>
      obtain ⟨w, eq⟩ := Scan.edge_iff.mp e
      have cost : (heuristic g s h).extend x y b - h y = b - h x + w := by
        simp only [heuristic, eq, Option.getD_some]
        omega
      rw [cost]
      exact ih.join (.arc eq)
  · intro p
    have score {y w} (q : Walk g s y w) : Route (heuristic g s h) y (w + h y) := by
      refine Scan.along (P := fun x b => Route (heuristic g s h) x (b + h x)) ?_ ?_ q
      · exact .start (by simp [heuristic])
      intro x y b w _ prev e
      have cost : b + w + h y = (heuristic g s h).extend x y (b + h x) := by
        simp only [heuristic, e, Option.getD_some]
        omega
      rw [cost]
      exact .step prev (Scan.edge_iff.mpr ⟨w, e⟩)
    simpa using score p

theorem astar_spec (g : Input n) (s t : Fin n) (h : Fin n → ℤ) (ok : consistent g h) :
    (astar g s t h).Ensures (work (heuristic g s h))
      (fun ans => ∀ z : ℤ, ans ≤ z ↔ ∃ w ≤ z, Walk g s t w) := by
  apply (search_spec _ (heuristic_safe s ok) t).map
  intro d exactAt z
  constructor
  · intro low
    cases eq : d t using WithTop.recTopCoe with
    | top => simp [eq] at low
    | coe a =>
      rw [eq, WithTop.map_coe, WithTop.coe_le_coe] at low
      exact ⟨_, low, (heuristic_route h).mp (exactAt.1 a eq)⟩
  · rintro ⟨w, bound, p⟩
    have r : Route (heuristic g s h) t (w + h t) := (heuristic_route h).mpr (by simpa)
    obtain ⟨a, eq, le⟩ := WithTop.le_coe_iff.mp (exactAt.2 _ r)
    rw [eq, WithTop.map_coe, WithTop.coe_le_coe]
    omega

theorem dijkstra_spec (g : Input n) (s t : Fin n) (ok : ∀ x y w, g x y = some w → 0 ≤ w) :
    (astar g s t (fun _ => 0)).Ensures (work (heuristic g s (fun _ => 0)))
      (fun ans => ∀ z : ℤ, ans ≤ z ↔ ∃ w ≤ z, Walk g s t w) := by
  apply astar_spec
  intro x y w e
  simpa using ok x y w e

/-- Interpret the finite and unreachable cases as signed closure tags. -/
def tagged (d : WithTop ℤ) : Cost := d.elim Cost.inf Cost.val

theorem astar_eq_floyd (g : Input n) (s t : Fin n) (h : Fin n → ℤ)
    (ok : consistent g h) : tagged (astar g s t h).value = floyd g s t := by
  apply Cost.eq_of_tests
  intro z
  rw [verified, ← (astar_spec g s t h ok).2]
  cases (astar g s t h).value using WithTop.recTopCoe with
  | top => exact iff_of_false id (WithTop.coe_lt_top z).not_ge
  | coe a => exact WithTop.coe_le_coe.symm

/-- Negating a Johnson potential gives the heuristic sign convention. -/
theorem consistent_iff_feasible (g : Input n) (p : Fin n → ℤ) :
    consistent g (fun x => -p x) ↔ feasible g p := by
  rw [feasible_iff]
  simp only [consistent]
  constructor <;> intro ok x y w e <;> have := ok x y w e <;> omega

/-- The computed potential works for every terminal pair in a graph
without negative closed walks. Computing it is separate from goal search. -/
theorem astar_potential (g : Input n) (s t : Fin n)
    (safe : ∀ p c, Walk g p p c → 0 ≤ c) :
    tagged (astar g s t (fun x => -potential g x)).value = floyd g s t :=
  astar_eq_floyd _ _ _ _ ((consistent_iff_feasible _ _).mpr ((potential_feasible_iff g).mpr safe))

def bottleneck (g : Input n) (s : Fin n) : System n (WithBot ℤ) :=
  ⟨arcs g, fun x => if x = s then ((⊥ : WithBot ℤ) : WithTop (WithBot ℤ)) else ⊤,
    fun x y a => max a ((g x y).getD 0 : ℤ)⟩

theorem bottleneck_safe (g : Input n) (s : Fin n) : Safe (bottleneck g s) := by
  intro x y _
  exact ⟨fun _ _ le => max_le_max le le_rfl, fun _ => le_max_left _ _⟩

theorem bottleneck_route (g : Input n) (s t : Fin n) (z : ℤ) :
    (∃ a ≤ (z : WithBot ℤ), Route (bottleneck g s) t a) ↔
      Search.Path (Bottleneck.below g z) s t := by
  have below (x y : Fin n) :
      y ∈ Bottleneck.below g z x ↔ ∃ w, g x y = some w ∧ w ≤ z := by
    cases eq : g x y <;> simp [Bottleneck.below, eq]
  constructor
  · rintro ⟨a, le, p⟩
    induction p with
    | @start x b eq =>
      by_cases hx : x = s
      · subst x; exact .root
      simp [bottleneck, hx] at eq
    | @step x y b _ e ih =>
      obtain ⟨w, eq⟩ := Scan.edge_iff.mp e
      simp only [bottleneck, eq, Option.getD_some, max_le_iff, WithBot.coe_le_coe] at le
      exact .step (ih le.1) ((below _ _).mpr ⟨w, eq, le.2⟩)
  · intro p
    induction p with
    | root => exact ⟨⊥, bot_le, .start (by simp [bottleneck])⟩
    | @step x y _ e ih =>
      obtain ⟨w, eq, le⟩ := (below x y).mp e
      obtain ⟨b, bound, u⟩ := ih
      refine ⟨_, ?_, u.step (Scan.edge_iff.mpr ⟨w, eq⟩)⟩
      simp [bottleneck, eq, bound, le]

theorem bottleneck_spec (g : Input n) (s t : Fin n) :
    (search (bottleneck g s) (fun x => x == t)).Ensures (work (bottleneck g s))
      (fun d => ∀ z : ℤ, d t ≤ (z : WithBot ℤ) ↔ Search.Path (Bottleneck.below g z) s t) := by
  exact (search_spec _ (bottleneck_safe g s) t).weaken le_rfl fun _ e z =>
    (e.le_iff _).trans (bottleneck_route g s t z)

/-- Goal-directed label setting and threshold searches give the same
answer at every requested upper threshold. -/
theorem bottleneck_minimax_iff (g : Input n) (s t : Fin n) (z : ℤ) :
    (search (bottleneck g s) (fun x => x == t)).value t ≤ (z : WithBot ℤ) ↔
      Bottleneck.accepts (Bottleneck.minimax g s t) (· ≤ z) :=
  ((bottleneck_spec g s t).2 z).trans (Bottleneck.minimax_iff g s t z).symm

end AlgorithmAnalysis.Setting
