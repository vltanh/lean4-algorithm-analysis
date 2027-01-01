module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.Linarith

/-! Hop-limited shortest walks, with signed weights, parallel edges and
negative cycles. Each layer reads only the preceding vector. -/

@[expose] public section
namespace AlgorithmAnalysis.HopLimit
variable {n : ℕ}
abbrev Graph (n : ℕ) := Fin n → List (Fin n × ℤ)
abbrev Row (n : ℕ) := Fin n → WithTop ℤ
inductive Visit

def scan (d : Row n) (stay : WithTop ℤ) :
    List (Fin n × ℤ) → Measured Visit (WithTop ℤ)
  | [] => ⟨stay,1⟩
  | (v,w)::es =>
    let s := scan d stay es
    ⟨min ((d v).map (· + w)) s.value, s.cost + 1⟩

theorem scan_spec (d : Row n) (stay : WithTop ℤ) (es : List (Fin n × ℤ)) (z : ℤ) :
    (scan d stay es).cost = es.length+1 ∧
    ((scan d stay es).value ≤ ↑z ↔ stay ≤ ↑z ∨ ∃ e ∈ es, d e.1 ≤ ↑(z - e.2)) := by
  induction es with
  | nil => simp [scan]
  | cons e es ih =>
    rcases e with ⟨v,w⟩
    have h : (d v).map (· + w) ≤ ↑z ↔ d v ≤ ↑(z-w) := by
      cases d v using WithTop.recTopCoe with
      | top => simp
      | coe a => rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, le_sub_iff_add_le]
    simp only [scan,List.length_cons,ih.1,min_le_iff,ih.2,h,List.mem_cons]
    simp [or_and_right, exists_or]
    tauto

variable (g : Graph n) (s : Fin n)

def start : Row n := fun i => if i = s then ↑(0 : ℤ) else ⊤

def step (_ : ℕ) (d : Row n) (v : Fin n) := scan d (d v) (g v)

def solve := Measured.layers (start s) (step g)

/-- At most k arcs in the incoming adjacency representation. -/
inductive Path : ℕ → Fin n → ℤ → Prop
  | empty : Path 0 s 0
  | keep {k v z} (p : Path k v z) : Path (k+1) v z
  | extend {k u v z w} (p : Path k u z) (e : (u,w) ∈ g v) : Path (k+1) v (z+w)

theorem exact (k : ℕ) (v : Fin n) (z : ℤ) :
    (solve g s k).value v ≤ ↑z ↔ ∃ w ≤ z, Path g s k v w := by
  induction k generalizing v z with
  | zero =>
    simp only [solve, Measured.layer_zero, start]
    constructor
    · split
      · intro h
        subst v
        exact ⟨_,WithTop.coe_le_coe.mp h,.empty⟩
      · simp
    · rintro ⟨w,h,p⟩
      cases p
      simp [h]
  | succ k ih =>
    change (Measured.layers _ _ _).value _ ≤ _ ↔ _
    rw [Measured.layer_succ]
    change (scan (solve g s k).value _ _).value ≤ _ ↔ _
    rw [(scan_spec _ _ _ _).2]
    constructor
    · rintro (a | ⟨⟨u,d⟩,e,a⟩)
      · obtain ⟨w,b,p⟩ := (ih v z).mp a
        exact ⟨_,b,.keep p⟩
      · obtain ⟨w,b,p⟩ := (ih u (z-d)).mp a
        exact ⟨w+d,by omega,.extend p e⟩
    · rintro ⟨w,b,p⟩
      cases p with
      | keep q => exact .inl ((ih _ _).mpr ⟨_,b,q⟩)
      | @extend _ u _ a d q e =>
        exact .inr ⟨(u,d),e,(ih u (z-d)).mpr ⟨a,by omega,q⟩⟩

theorem cost (k : ℕ) : (solve g s k).cost = k * ((∑ v, (g v).length) + n) := by
  simp only [solve, Measured.layers_cost, step, fun d a es => (scan_spec d a es 0).1,
    Finset.sum_add_distrib]
  simp [mul_add]

end AlgorithmAnalysis.HopLimit
