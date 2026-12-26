module
public import AlgorithmAnalysis.Graphs.Traversal.Rank

@[expose] public section
namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ}

/-- A directed implication graph, with complementary literal map inv.
Insert both implications of every binary clause. -/
def Model (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) :=
  (∀ i, p (inv i) = !(p i)) ∧ (∀ i, ∀ j ∈ a i, p i = true → p j = true)
instance (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) :
    Decidable (Model a inv p) := by unfold Model; infer_instance

theorem propagate {a : Row n} {inv p} (h : Model a inv p) {i j} (w : Path a i j) :
    p i = true → p j = true := by
  induction w with
  | root => exact id
  | step _ e ih => exact fun t => h.2 _ _ e (ih t)

theorem conflict {a : Row n} {inv : Fin n → Fin n} {i} (c : strong a i (inv i)) :
    ¬ ∃ p, Model a inv p := by
  rintro ⟨p,h⟩
  obtain ⟨u,v⟩ := (strong_iff _ _ _).mp c
  have k : p i = true ↔ p (inv i) = true := ⟨propagate h u,propagate h v⟩
  rw [h.1] at k
  cases p i <;> simp at k

/-- In reverse finishing order, the last of a complementary pair wins.
On failure, independent reachability provides a contradiction certificate. -/
def twoSAT (a : Row n) (inv : Fin n → Fin n) :
    Option (Sum {p // Model a inv p} {i // strong a i (inv i) = true}) :=
  let l := topological a
  let f := kosaraju a
  let pos := cache (fun i => l.idxOf i)
  let rank := cache (fun i => (List.finRange n).foldl
    (fun k j => if f i = f j then min k (pos j) else k) n)
  let p := cache (fun i => decide (rank (inv i) < rank i))
  if h : Model a inv p then some (.inl ⟨p,h⟩)
  else
    let r := strong a
    ((List.finRange n).find? (fun i => r i (inv i))).bind fun i =>
      if e : r i (inv i) then some (.inr ⟨i,e⟩) else none

def bit (c : Fin n → Bool) (i : Fin (n+n)) :=
  if h : i.val < n then c ⟨i.val,h⟩ else !(c ⟨i.val-n,by omega⟩)

theorem same {a : Row n} {c : Fin n → Bool} (h : Proper a c) {i j : Fin (n+n)}
    (e : j ∈ liftParity a i) : bit c i = bit c j := by
  have ne (x y : Fin n) (p : y ∈ a x ∨ x ∈ a y) : c x ≠ c y :=
    p.elim (h _ _) (fun u => (h _ _ u).symm)
  simp only [liftParity,cache_at] at e
  split at e
  next hi =>
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp e
    simp at p
    have k := ne ⟨i.val,hi⟩ x p
    simp [bit,hi]
    cases u : c ⟨i.val,hi⟩ <;> cases v : c x <;> simp_all
  next hi =>
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp e
    simp at p
    have k := ne ⟨i.val-n,by omega⟩ x p
    simp [bit,hi]
    cases u : c ⟨i.val-n,by omega⟩ <;> cases v : c x <;> simp_all

def doubled (a : Row n) (x : Fin n) :=
  reach (liftParity a) ⟨x.val,by omega⟩ ⟨n+x.val,by omega⟩

theorem odd {a : Row n} {x : Fin n} (h : doubled a x) : ¬ ∃ c, Proper a c := by
  rintro ⟨c,p⟩
  have eql {i j} (w : Path (liftParity a) i j) : bit c i = bit c j := by
    induction w with
    | root => rfl
    | step _ e ih => exact ih.trans (same p e)
  have k := eql ((reach_iff _ _ _).mp h)
  simp [bit] at k

def bipartite (a : Row n) :
    Option (Sum {c // Proper a c} {x // doubled a x = true}) :=
  let c := colors a
  if h : Proper a c then some (.inl ⟨c,h⟩)
  else ((List.finRange n).find? (doubled a)).bind fun x =>
    if e : doubled a x then some (.inr ⟨x,e⟩) else none

variable {a : Row n} {x y z : Fin n}

def paired (a : Row n) (inv : Fin n → Fin n) :=
  (∀ i, inv (inv i) = i) ∧ (∀ i, ∀ j ∈ a i, inv i ∈ a (inv j))
instance (a : Row n) (inv : Fin n → Fin n) : Decidable (paired a inv) := by
  unfold paired; infer_instance

@[macro_inline] def valuation (a : Row n) (inv : Fin n → Fin n) :=
  let k := number a
  cache fun i => decide (k (inv i) < k i)

theorem valuation_model {inv} (dual : paired a inv) (ok : ∀ i, ¬ strong a i (inv i)) :
    Model a inv (valuation a inv) := by
  constructor
  · intro i
    have ne : number a i ≠ number a (inv i) :=
      fun e => ok _ ((strong_iff _ _ _).mpr (number_iff.mp e))
    apply Bool.eq_iff_iff.mpr
    simp [valuation,cache_at,dual.1]
    omega
  · intro i j e
    have t := number_mono (a := a) (x := i) (.step .root e)
    have u := number_mono (a := a) (x := inv j) (.step .root (dual.2 i j e))
    simp only [valuation,cache_at,decide_eq_true_eq]
    omega


theorem model_iff {inv} (dual : paired a inv) :
    (∃ p, Model a inv p) ↔ ∀ i, ¬ strong a i (inv i) :=
  ⟨fun m _ e => conflict e m,fun ok => ⟨_,valuation_model dual ok⟩⟩

def lo (x : Fin n) : Fin (n+n) := ⟨x.val,by omega⟩
def hi (x : Fin n) : Fin (n+n) := ⟨n+x.val,by omega⟩

theorem flip_edge (e : y ∈ a x ∨ x ∈ a y) :
    number (liftParity a) (lo x) = number (liftParity a) (hi y) := by
  apply number_iff.mpr
  constructor
  · apply Path.step Path.root
    simp only [liftParity,cache_at,lo,dite_eq_left x.isLt]
    exact List.mem_map.mpr ⟨y,by simpa using e,rfl⟩
  · apply Path.step Path.root
    simp only [liftParity,cache_at,hi,dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n y.val))]
    exact List.mem_map.mpr ⟨x,by simpa using e.symm,rfl⟩

@[macro_inline] def paint (a : Row n) :=
  let k := number (liftParity a)
  cache fun i => decide (k (lo i) < k (hi i))

theorem paint_proper (ok : ∀ i, ¬ doubled a i) : Proper a (paint a) := by
  intro i j e
  have ne : number (liftParity a) (lo i) ≠ number (liftParity a) (hi i) :=
    fun u => ok i (reach_iff _ _ _ |>.mpr (number_iff.mp u).1)
  have l := flip_edge (a := a) (x := i) (y := j) (Or.inl e)
  have r := flip_edge (a := a) (x := j) (y := i) (Or.inr e)
  simp only [paint,cache_at]
  intro he
  have iff := Bool.eq_iff_iff.mp he
  simp only [decide_eq_true_eq] at iff
  omega

theorem proper_iff : (∃ p, Proper a p) ↔ ∀ i, ¬ doubled a i :=
  ⟨fun m _ e => odd e m,fun ok => ⟨_,paint_proper ok⟩⟩
end AlgorithmAnalysis.Search
