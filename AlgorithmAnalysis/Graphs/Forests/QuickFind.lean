module
public import AlgorithmAnalysis.Graphs.Forests.Disjoint

/-!
# Quick-find by component labels

Each vertex stores its representative directly. A union reads the endpoint
labels and scans the array only if the labels differ. The number of such
scans is the decrease in component count. The unit is a label read, so
allocation and writes have separate costs.
-/

@[expose] public section
namespace AlgorithmAnalysis.QuickFind
open Measured Finset
variable {n : ℕ}

abbrev Labels (n : ℕ) := Vector (Fin n) n
inductive Read where | label

def initial (n : ℕ) : Labels n := .ofFn id
def label (v : Labels n) (x : Fin n) := v[x.val]
def Fixed (v : Labels n) := ∀ x, label v (label v x) = label v x
def roots (v : Labels n) := univ.filter fun x => label v x = x

def connected (v : Labels n) (x y : Fin n) : Measured Read Bool :=
  ⟨decide (label v x = label v y),2⟩

def unite (v : Labels n) (x y : Fin n) : Measured Read (Labels n) :=
  let a := label v x
  let b := label v y
  if a = b then ⟨v,2⟩ else ⟨v.map (fun i => if i = a then b else i),2+n⟩

def run (v : Labels n) : List (Fin n × Fin n) → Measured Read (Labels n)
  | [] => Measured.pure v
  | (x,y) :: es => (unite v x y).bind fun u => run u es

@[simp] theorem label_initial (x : Fin n) : label (initial n) x = x := by simp [label, initial]

theorem unite_spec (v : Labels n) (x y : Fin n) :
    label (unite v x y).value = Disjoint.relabel (label v) (label v x) (label v y) ∧
    (unite v x y).cost = 2 + if label v x = label v y then 0 else n := by
  by_cases eq : label v x = label v y
  · refine ⟨?_, by simp [unite, eq]⟩
    funext i
    simp [unite, eq, Disjoint.relabel]
  · refine ⟨?_, by simp [unite,eq]⟩
    funext i
    simp only [unite, ite_eq_right eq]
    simp only [label, Vector.getElem_map, Disjoint.relabel]
    rfl

theorem Fixed.step {v : Labels n} (ok : Fixed v) (x y : Fin n) :
    let z := unite v x y
    Fixed z.value ∧ z.cost + n * (roots z.value).card = 2 + n * (roots v).card := by
  obtain ⟨effect,cost⟩ := unite_spec v x y
  refine ⟨?_,?_⟩
  · intro i
    simp only [effect, Disjoint.relabel]
    split_ifs <;> first | rfl | simp_all [Fixed]
  · by_cases eq : label v x = label v y
    · simp [unite,eq]
    have er : roots (unite v x y).value = (roots v).erase (label v x) := by
      ext i
      simp only [roots, mem_filter, mem_univ, true_and, mem_erase, effect,
        Disjoint.relabel_fixed eq (ok y), and_comm]
    have mem : label v x ∈ roots v := by simp [roots, ok x]
    have size : (roots (unite v x y).value).card + 1 = (roots v).card := by
      rw [er,card_erase_of_mem mem]
      have := card_pos.mpr ⟨_,mem⟩
      omega
    rw [cost, ite_eq_right eq, ← size, Nat.mul_succ]
    omega

theorem run_spec {v : Labels n} (ok : Fixed v) (es : List (Fin n × Fin n)) :
    let z := run v es
    Fixed z.value ∧ Disjoint.ClosureOf (label v) (label z.value) es ∧
    z.cost + n * (roots z.value).card = 2 * es.length + n * (roots v).card := by
  induction es generalizing v with
  | nil =>
    exact ⟨ok,⟨fun _ _ h => h,by simp,fun _ _ base _ => base⟩,by simp [run, Measured.pure]⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨fixed,cost⟩ := ok.step x y
    obtain ⟨valid,closure,total⟩ := ih fixed
    refine ⟨valid,closure.cons ?_,?_⟩
    · intro i j
      rw [(unite_spec v x y).1,Disjoint.relabel_eq]
    · simp only [run, Measured.bind, List.length_cons]
      omega

def build (es : List (Fin n × Fin n)) := run (initial n) es

theorem build_spec (es : List (Fin n × Fin n)) :
    let z := build es
    Fixed z.value ∧
    (∀ x y, label z.value x = label z.value y ↔ Disjoint.Connected es x y) ∧
    z.cost = 2 * es.length + n * (n - (roots z.value).card) := by
  have ok : Fixed (initial n) := by intro x; simp
  obtain ⟨valid,closure,cost⟩ := run_spec ok es
  have iden : label (initial n) = id := funext label_initial
  rw [iden] at closure
  have root : roots (initial n) = univ := by ext; simp [roots]
  rw [root,card_fin] at cost
  refine ⟨valid,closure.connected_iff,?_⟩
  rw [Nat.mul_sub]
  unfold build
  have size := card_le_univ (roots (run (initial n) es).value)
  rw [Fintype.card_fin] at size
  have := Nat.mul_le_mul_left n size
  omega

theorem connected_spec (es : List (Fin n × Fin n)) (x y : Fin n) :
    let z := connected (build es).value x y
    (z.value = true ↔ Disjoint.Connected es x y) ∧ z.cost = 2 :=
  ⟨decide_eq_true_iff.trans ((build_spec es).2.1 x y),rfl⟩

/-- Label equality and comparison of weighted forest roots answer the same queries. -/
theorem agrees (es : List (Fin n × Fin n)) (x y : Fin n) :
    let forest := (Disjoint.stream es (Disjoint.empty (Fin n))).value
    (connected (build es).value x y).value = true ↔
      (Disjoint.find forest x).value = (Disjoint.find forest y).value :=
  (connected_spec es x y).1.trans ((Disjoint.stream_spec es).2.1 x y).symm

end AlgorithmAnalysis.QuickFind
