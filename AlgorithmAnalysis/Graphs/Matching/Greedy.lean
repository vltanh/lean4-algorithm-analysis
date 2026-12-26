module
public import AlgorithmAnalysis.Graphs.Matching.Certificates

/-!
# Maximal matching and vertex cover

Process an edge list from right to left. Keep an edge when both endpoints are free.
The occupied vertices form a cover, so the same pass approximates both optima.
The graph may list either orientation of an edge. Loops are ignored.
-/

@[expose] public section

namespace AlgorithmAnalysis.Matching
open Finset
variable {n : ℕ}

def Cover (g : Graph n) (u : SetV n) :=
  ∀ x y, x ≠ y → g x y = true → x ∈ u ∨ y ∈ u

def pack (g : Graph n) : List (Fin n × Fin n) → Edges n × SetV n
  | [] => (∅, ∅)
  | (x, y) :: es =>
    let (m, u) := pack g es
    if x ≠ y ∧ g x y = true ∧ x ∉ u ∧ y ∉ u then
      (insert (x, y) m, insert x (insert y u))
    else (m, u)

def greedy (g : Graph n) :=
  let vs := List.finRange n
  pack g (vs.flatMap fun x => vs.map (x, ·))

def endpoints (m : Edges n) := m.image Prod.fst ∪ m.image Prod.snd

theorem pack_spec (g : Graph n) (es : List (Fin n × Fin n)) :
    let (m, u) := pack g es
    Valid g m ∧ u = endpoints m ∧ u.card = 2 * m.card ∧
      ∀ x y, (x, y) ∈ es → x ≠ y → g x y = true → x ∈ u ∨ y ∈ u := by
  induction es with
  | nil => simp [pack, Valid, endpoints]
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    rw [pack]
    generalize pack g es = p at *
    obtain ⟨m, u⟩ := p
    obtain ⟨v, eq, size, covers⟩ := ih
    dsimp only
    split
    · next h =>
      obtain ⟨ne, edge, hx, hy⟩ := h
      have on (e) (he : e ∈ m) : e.1 ∈ u ∧ e.2 ∈ u := by
        rw [eq]
        exact ⟨mem_union_left _ (mem_image_of_mem _ he), mem_union_right _ (mem_image_of_mem _ he)⟩
      have fresh : (x, y) ∉ m := fun h => hx (on _ h).1
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | h
        · exact edge
        exact v.1 _ h
      · intro i
        rw [sum_insert fresh]
        by_cases hi : i ∈ u
        · simpa [touch, show i ≠ x from fun e => hx (e ▸ hi),
            show i ≠ y from fun e => hy (e ▸ hi)] using v.2 i
        have zero : ∑ e ∈ m, touch i e = 0 := by
          apply sum_eq_zero
          intro e he
          simp [touch, show i ≠ e.1 from fun h => hi (h.symm ▸ (on e he).1),
            show i ≠ e.2 from fun h => hi (h.symm ▸ (on e he).2)]
        rw [zero, add_zero]
        simp only [touch]
        split_ifs <;> omega
      · rw [eq]
        ext i
        simp only [endpoints, image_insert, mem_union, mem_insert]
        tauto
      · rw [card_insert_of_notMem (by simp [ne, hx]), card_insert_of_notMem hy,
          card_insert_of_notMem fresh, size]
        omega
      · intro a b hab ab gab
        rcases List.mem_cons.mp hab with h | h
        · cases h
          simp
        rcases covers a b h ab gab with e | e <;> simp [e]
    · next h =>
      refine ⟨v, eq, size, ?_⟩
      intro a b hab ab gab
      rcases List.mem_cons.mp hab with h' | e
      · cases h'
        exact or_iff_not_imp_left.mpr fun ha => by_contra fun hb => h ⟨ab, gab, ha, hb⟩
      exact covers a b e ab gab

theorem Cover.bound {g : Graph n} {m : Edges n} {u : SetV n}
    (c : Cover g u) (v : Valid g m) : m.card ≤ u.card := by
  have h : Covers g u [] := by
    intro x y ne e
    rcases c _ _ ne e with h | h <;> simp [incident, charge, touch, sum_add_distrib, h]
  simpa [price] using duality v h

/-- The output is maximal because every eligible edge touches an occupied endpoint.
Every matching and every vertex cover serve as comparison solutions. -/
theorem greedy_spec (g : Graph n) :
    let (m, u) := greedy g
    Valid g m ∧ u = endpoints m ∧ Cover g u ∧ u.card = 2 * m.card ∧
      (∀ r, Valid g r → r.card ≤ 2 * m.card) ∧
      (∀ s, Cover g s → u.card ≤ 2 * s.card) := by
  let vs := List.finRange n
  let es := vs.flatMap fun x => vs.map (x, ·)
  have h := pack_spec g es
  change let (m, u) := pack g es; _
  generalize pack g es = p at *
  obtain ⟨m, u⟩ := p
  obtain ⟨v, eq, size, covers⟩ := h
  have c : Cover g u := fun x y => covers x y (by simp [es, vs])
  exact ⟨v, eq, c, size, fun _ r => (c.bound r).trans_eq size,
    fun _ s => size.le.trans (Nat.mul_le_mul_left _ (s.bound v))⟩

inductive Test | pair

/-- Charge the decision to accept or skip each ordered pair, including loops. -/
def measuredPack (g : Graph n) : List (Fin n × Fin n) → Measured Test (Edges n × SetV n)
  | [] => .pure (∅, ∅)
  | (x,y)::es => (measuredPack g es).bind fun (m,u) =>
    Measured.tick Test (if x ≠ y ∧ g x y = true ∧ x ∉ u ∧ y ∉ u then
      (insert (x,y) m, insert x (insert y u)) else (m,u))

theorem measuredPack_exact (g : Graph n) (es : List (Fin n × Fin n)) :
    measuredPack g es = ⟨pack g es, es.length⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [measuredPack, ih, pack]
    cases pack g es
    rfl

def measuredGreedy (g : Graph n) :=
  let vs := List.finRange n
  measuredPack g (vs.flatMap fun x => vs.map (x, ·))

theorem measuredGreedy_exact (g : Graph n) :
    measuredGreedy g = ⟨greedy g, n^2⟩ := by
  simp [measuredGreedy, measuredPack_exact, greedy, List.length_flatMap, List.map_const', pow_two]

end AlgorithmAnalysis.Matching
