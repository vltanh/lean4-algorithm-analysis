module
public import AlgorithmAnalysis.DataStructures.RangeIndex
public import Mathlib.Data.List.Infix

/-!
# Maximum sum of a contiguous segment

The empty segment is admissible. Kadane's scan processes the list from
right to left. A monoid of interval summaries gives the same answer
under arbitrary parenthesization and supports point replacements.
-/

@[expose] public section
namespace AlgorithmAnalysis.MaxSegment
open List

inductive Comparison | key

def Optimum (allowed : List ℤ → Prop) (m : ℤ) :=
  (∃ ys, allowed ys ∧ ys.sum = m) ∧ ∀ ys, allowed ys → ys.sum ≤ m

def Best (xs : List ℤ) := Optimum (· <:+: xs)

private theorem extend {xs : List ℤ} {p : ℤ} (x : ℤ)
    (h : Optimum (· <+: xs) p) :
    Optimum (· <+: x :: xs) (max 0 (x+p)) := by
  obtain ⟨⟨ys,allowed,eq⟩,bound⟩ := h
  constructor
  · rcases le_total 0 (x+p) with high | low
    · exact ⟨x::ys,cons_prefix_cons.mpr ⟨rfl,allowed⟩,by simp [eq,max_eq_right high]⟩
    · exact ⟨[],nil_prefix,by simp [max_eq_left low]⟩
  · intro zs valid
    rcases prefix_cons_iff.mp valid with rfl | ⟨zs,rfl,hz⟩
    · simp
    · rw [sum_cons]
      have := bound _ hz
      omega

theorem Optimum.union {A B C : List ℤ → Prop} {p b : ℤ}
    (h : Optimum A p) (g : Optimum B b) (split : ∀ ys, C ys ↔ A ys ∨ B ys) :
    Optimum C (max p b) := by
  constructor
  · rcases le_total p b with high | low
    · obtain ⟨ys,hy,eq⟩ := g.1
      exact ⟨ys,(split _).mpr (.inr hy),eq.trans (max_eq_right high).symm⟩
    · obtain ⟨ys,hy,eq⟩ := h.1
      exact ⟨ys,(split _).mpr (.inl hy),eq.trans (max_eq_left low).symm⟩
  · intro zs hz
    rcases (split _).mp hz with left | right
    · exact (h.2 _ left).trans (le_max_left _ _)
    · exact (g.2 _ right).trans (le_max_right _ _)

private theorem combine {xs : List ℤ} {x p b : ℤ}
    (h : Optimum (· <+: x :: xs) p) (g : Best xs b) :
    Best (x :: xs) (max p b) :=
  h.union g fun _ => infix_cons_iff

def scan : List ℤ → Measured Comparison (ℤ × ℤ)
  | [] => pure (0,0)
  | x :: xs => do
    let (p,b) ← scan xs
    let lead ← Measured.tick Comparison (max 0 (x+p))
    let best ← Measured.tick Comparison (max lead b)
    return (lead,best)

def kadane (xs : List ℤ) := Prod.snd <$> scan xs

theorem scan_spec (xs : List ℤ) :
    (scan xs).cost = 2*xs.length ∧
    Optimum (· <+: xs) (scan xs).value.1 ∧ Best xs (scan xs).value.2 := by
  induction xs with
  | nil =>
    simp [scan,Best,Optimum]
  | cons x xs ih =>
    obtain ⟨cost,prev,best⟩ := ih
    have next := extend x prev
    simp only [scan,Measured.then_cost,Measured.tick_cost,Measured.then_value,
      Measured.tick_value,Measured.return_value,Measured.return_cost,List.length_cons]
    exact ⟨by omega,next,combine next best⟩

theorem kadane_spec (xs : List ℤ) :
    (kadane xs).cost = 2*xs.length ∧ Best xs (kadane xs).value :=
  ⟨(scan_spec xs).1,(scan_spec xs).2.2⟩

/-- The optimum when the application requires at least one entry. -/
def Required (xs : List ℤ) := Optimum (fun ys => ys ≠ [] ∧ ys <:+: xs)

private def Head (xs : List ℤ) := Optimum (fun ys => ys ≠ [] ∧ ys <+: xs)

def start : ℤ → List ℤ → Measured Comparison (ℤ × ℤ)
  | x, [] => pure (x,x)
  | x, y :: ys => do
    let (p,b) ← start y ys
    let lead ← Measured.tick Comparison (max x (x+p))
    let best ← Measured.tick Comparison (max lead b)
    return (lead,best)

private theorem head_step {xs : List ℤ} {p : ℤ} (x : ℤ) (h : Head xs p) :
    Head (x::xs) (max x (x+p)) := by
  obtain ⟨⟨ys,⟨_,allowed⟩,eq⟩,bound⟩ := h
  constructor
  · rcases le_total x (x+p) with high | low
    · exact ⟨x::ys,⟨by simp,cons_prefix_cons.mpr ⟨rfl,allowed⟩⟩,by simp [eq,max_eq_right high]⟩
    · exact ⟨[x],⟨by simp,cons_prefix_cons.mpr ⟨rfl,nil_prefix⟩⟩,by simp [max_eq_left low]⟩
  · rintro zs ⟨nonempty,valid⟩
    rcases prefix_cons_iff.mp valid with rfl | ⟨zs,rfl,hz⟩
    · contradiction
    · by_cases e : zs = []
      · simp [e]
      · have := bound zs ⟨e,hz⟩
        rw [sum_cons]
        omega

private theorem best_step {xs : List ℤ} {x p b : ℤ} (h : Head (x :: xs) p)
    (g : Required xs b) : Required (x :: xs) (max p b) := by
  apply Optimum.union h g
  intro ys
  rw [infix_cons_iff]
  tauto

private theorem start_spec (x : ℤ) (xs : List ℤ) :
    (start x xs).cost = 2*xs.length ∧
    Head (x::xs) (start x xs).value.1 ∧ Required (x::xs) (start x xs).value.2 := by
  induction xs generalizing x with
  | nil =>
    simp [start,Head,Required,Optimum,infix_cons_iff,prefix_cons_iff]
    constructor <;> refine ⟨⟨[x], by simp⟩, ?_⟩
    all_goals
      intro ys ne h
      have : ys = [x] := by tauto
      simp [this]
  | cons y ys ih =>
    obtain ⟨cost,prev,best⟩ := ih y
    have next := head_step x prev
    simp only [start,Measured.then_cost,Measured.tick_cost,Measured.then_value,
      Measured.tick_value,Measured.return_value,Measured.return_cost,List.length_cons]
    exact ⟨by omega,next,best_step next best⟩

def nonempty : List ℤ → Measured Comparison (Option ℤ)
  | [] => pure none
  | x::xs => (fun r => some r.2) <$> start x xs

theorem nonempty_spec (xs : List ℤ) :
    (nonempty xs).cost = 2*(xs.length-1) ∧
    match (nonempty xs).value with
    | none => xs = []
    | some b => Required xs b := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs => exact ⟨(start_spec x xs).1,(start_spec x xs).2.2⟩

theorem conventions (xs : List ℤ) :
    (kadane xs).value = max 0 ((nonempty xs).value.getD 0) := by
  rcases xs with _|⟨x,xs⟩
  · decide
  change (kadane (x::xs)).value = max 0 (start x xs).value.2
  obtain ⟨⟨ys,hy,eq⟩,upper⟩ := (kadane_spec (x::xs)).2
  obtain ⟨⟨zs,⟨_,hz⟩,eq'⟩,bound⟩ := (start_spec x xs).2.2
  have zero := upper [] nil_infix
  have attained := upper zs hz
  simp only [sum_nil] at zero
  by_cases e : ys = []
  · rw [e,sum_nil] at eq
    omega
  · have := bound ys ⟨e,hy⟩
    omega

/-- The inequalities express the empty segment and the inclusion of
the entire block among both its prefixes and its suffixes. -/
structure Block where
  total : ℤ
  lead : ℤ
  trail : ℤ
  best : ℤ
  ok : 0 ≤ lead ∧ 0 ≤ trail ∧ total ≤ lead ∧ total ≤ trail ∧ lead ≤ best ∧ trail ≤ best

namespace Block

def empty : Block := ⟨0,0,0,0,by simp⟩

def item (x : ℤ) : Block :=
  let p := max 0 x
  ⟨x,p,p,p,by dsimp [p]; omega⟩

def join (a b : Block) : Block :=
  ⟨a.total + b.total, max a.lead (a.total+b.lead), max b.trail (a.trail+b.total),
    max (max a.best b.best) (a.trail+b.lead), by
      have left := a.ok
      have right := b.ok
      omega⟩

theorem ext {a b : Block} (t : a.total = b.total) (p : a.lead = b.lead)
    (s : a.trail = b.trail) (m : a.best = b.best) : a = b := by
  cases a; cases b
  simp_all

private theorem distribute_left (x y z : ℤ) :
    x + max y z = max (x+y) (x+z) := by omega

private theorem distribute_right (x y z : ℤ) :
    max x y + z = max (x+z) (y+z) := by omega

instance : Monoid Block where
  one := empty
  mul := join
  one_mul a := by
    have := a.ok
    change join empty a = a
    apply ext <;> simp only [empty,join] <;> omega
  mul_one a := by
    have := a.ok
    change join a empty = a
    apply ext <;> simp only [empty,join] <;> omega
  mul_assoc a b c := by
    change join (join a b) c = join a (join b c)
    apply ext <;> simp only [join, distribute_left, distribute_right, Int.add_assoc,
      max_left_comm, max_comm]

theorem step (x : ℤ) (a : Block) :
    (item x * a).lead = max 0 (x+a.lead) ∧
    (item x * a).best = max (max 0 (x+a.lead)) a.best := by
  have := a.ok
  change (join (item x) a).lead = _ ∧ (join (item x) a).best = _
  simp only [item,join]
  omega

theorem agrees (xs : List ℤ) :
    (xs.map item).prod.lead = (scan xs).value.1 ∧
    (xs.map item).prod.best = (scan xs).value.2 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [map_cons,prod_cons]
    simp only [scan,Measured.then_value,Measured.tick_value,Measured.return_value,
      (step x _).1,(step x _).2,ih.1,ih.2,and_self]

theorem best_spec (xs : List ℤ) : Best xs (xs.map item).prod.best := by
  rw [(agrees xs).2]
  exact (kadane_spec xs).2

end Block

abbrev Index := RangeIndex Block

def Indexed (xs : List ℤ) (t : Index) := t.Represents (xs.map Block.item)

/-- One comparison per item to encode the leaves, four per internal join. -/
def build (xs : List ℤ) : Measured Comparison Index := do
  Measured.pay Comparison xs.length
  (RangeIndex.build (xs.map Block.item)).reprice Comparison 4

def query (t : Index) (i j : ℕ) : Measured Comparison ℤ :=
  Block.best <$> (t.query i j).reprice Comparison 4

def replace (t : Index) (k : ℕ) (x : ℤ) : Measured Comparison Index := do
  if k < t.size then
    Measured.pay Comparison 1
    (t.set k (Block.item x)).reprice Comparison 4
  else return t

def setup (n : ℕ) := n + 4 * (2 ^ Nat.clog 2 n - 1)
def budget (n : ℕ) := 4 * (2 * Nat.clog 2 n - 1)

theorem build_spec (xs : List ℤ) :
    Indexed xs (build xs).value ∧ (build xs).cost = setup xs.length := by
  obtain ⟨valid,cost⟩ := RangeIndex.build_spec (xs.map Block.item)
  refine ⟨valid,?_⟩
  simp only [build,Measured.then_cost,Measured.pay_cost,Measured.reprice,cost,length_map,setup]

theorem query_spec {xs : List ℤ} {t : Index} (ok : Indexed xs t) (i j : ℕ) :
    (query t i j).value = (kadane ((xs.take j).drop i)).value ∧
    (query t i j).Ensures (budget xs.length) (Best ((xs.take j).drop i)) := by
  obtain ⟨eq,cost⟩ := RangeIndex.read_map ok i j
  have same : (query t i j).value = (kadane ((xs.take j).drop i)).value := by
    change (t.query i j).value.best = (scan _).value.2
    rw [eq,(Block.agrees _).2]
  exact ⟨same, Nat.mul_le_mul_left 4 cost, same.symm ▸ (kadane_spec _).2⟩

theorem replace_spec {xs : List ℤ} {t : Index} (ok : Indexed xs t) (k : ℕ) (x : ℤ) :
    Indexed (xs.set k x) (replace t k x).value ∧
    (replace t k x).cost = if k < xs.length then 1 + 4 * Nat.clog 2 xs.length else 0 := by
  have len : t.size = xs.length := ok.1.trans (length_map _)
  by_cases hk : k < xs.length
  · obtain ⟨valid,cost⟩ := RangeIndex.update_map ok k x
    simp only [replace,len,hk,↓reduceIte,Measured.then_value,Measured.then_cost,
      Measured.reprice,Measured.pay_cost,cost]
    exact ⟨valid,trivial⟩
  · simp only [replace,len,hk,↓reduceIte,Measured.return_value,Measured.return_cost,
      set_eq_of_length_le (not_lt.mp hk)]
    exact ⟨ok,trivial⟩

end AlgorithmAnalysis.MaxSegment
