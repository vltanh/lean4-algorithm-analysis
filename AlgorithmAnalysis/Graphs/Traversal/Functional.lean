module
public import AlgorithmAnalysis.Graphs.Traversal.OrbitMin

/-!
# Functional graph decomposition

Two walkers a period apart first agree at the entrance to a cycle.
Joint binary lifting recovers this distance. The least cycle label
identifies the component, and its first occurrence in the second
window gives the phase of the starting vertex.
-/
@[expose] public section
namespace AlgorithmAnalysis.Functional
open Function Measured Lifting Cycle
variable {n : ℕ} {p : Row n} {x : Fin n}

def apart : List (Row n) → Fin n → Fin n → Measured Test (ℕ × Fin n × Fin n)
  | [],x,y => .pure (0,x,y)
  | f::fs,x,y => (apart fs x y).bind fun (d,a,b) =>
    let u := f a
    let v := f b
    tick Test (if u=v then (2*d,a,b) else (2*d+1,u,v))

theorem apart_spec (p : Row n) (k j : ℕ) (x y : Fin n) (h : j < 2^k)
    (dif : p^[j] x ≠ p^[j] y) (same : p^[j+1] x = p^[j+1] y) :
    apart (Lifting.build p k).value x y = ⟨(j,p^[j] x,p^[j] y),k⟩ := by
  induction k generalizing p j with
  | zero =>
    rw [show j=0 by simpa using h]
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have sep : (p ∘ p)^[j/2] x ≠ (p ∘ p)^[j/2] y := by
      rw [square]
      exact fun e => dif (coalesced e (by omega))
    have meet : (p ∘ p)^[j/2+1] x = (p ∘ p)^[j/2+1] y := by
      rw [square]
      exact coalesced same (by omega)
    have result := ih (p ∘ p) (j/2) (by omega) sep meet
    simp only [build_succ,apart,Measured.bind,tick,result,square]
    by_cases even : 2 * (j/2) = j
    · rw [even,← iterate_succ_apply' p,← iterate_succ_apply' p,ite_eq_left same]
    · have odd : (2 * (j/2)).succ = j := by omega
      rw [← iterate_succ_apply' p,← iterate_succ_apply' p,odd,ite_eq_right dif]
      rw [show 2 * (j/2) + 1 = j from odd]

def depth (rows : List (Row n)) (x y : Fin n) : Measured Test ℕ :=
  if x=y then .pure 0 else (apart rows x y).map fun z => z.1+1

theorem depth_spec {m t k : ℕ} (h : Orbit p x m t) (b : m+t < 2^k) :
    (depth (Lifting.build p k).value x (p^[t] x)).Ensures k (· = m) := by
  have pos := h.1
  cases m with
  | zero =>
    have e : x = p^[t] x := by simpa using h.2.1
    exact by rw [depth,ite_eq_left e]; exact ⟨Nat.zero_le _,rfl⟩
  | succ j =>
    have ne : x ≠ p^[t] x := by
      intro e
      have := ((repeat_iff p h pos).mp e).1
      omega
    have dif : p^[j] x ≠ p^[j] (p^[t] x) := by
      rw [← iterate_add_apply]
      exact h.2.2 _ _ (by omega) (by omega)
    have same : p^[j+1] x = p^[j+1] (p^[t] x) := by
      rw [← iterate_add_apply]
      exact h.2.1
    rw [depth,ite_eq_right ne,apart_spec _ _ _ _ _ (by omega) dif same]
    exact ⟨Nat.le_refl _,rfl⟩

structure Label (n : ℕ) where
  stem : ℕ
  period : ℕ
  anchor : Fin n
  phase : ℕ
  deriving Repr

structure Decomposes (p : Row n) (k : ℕ) (x : Fin n) (a : Label n) : Prop where
  orbit : Orbit p x a.stem a.period
  bound : a.stem + a.period ≤ n
  phase : a.phase < a.period
  atPhase : p^[2^k + a.phase] x = a.anchor
  minimum : ∀ j, a.stem ≤ j → a.anchor ≤ p^[j] x

def classify (p : Row n) (rows : List (Row n)) (w : Fin n → Window n)
    (x : Fin n) : Measured Test (Label n) :=
  let a := w (w x).next
  let t := (w (p a.least)).offset+1
  (jump rows t x).bind fun y => (depth rows x y).map fun d =>
    ⟨d,t,a.least,a.offset⟩

theorem classify_spec {k : ℕ} (wide : n < 2^k) (p : Row n) (w : Fin n → Window n)
    (ok : ∀ i, First p k i (w i)) (x : Fin n) :
    (classify p (Lifting.build p k).value w x).Ensures (2*k) (Decomposes p k x) := by
  obtain ⟨m,t,h,b⟩ := orbit_exists p x
  rw [Fintype.card_fin] at b
  obtain ⟨lt,e,q,r⟩ := period_spec h (b.trans wide.le) w ok
  obtain ⟨c,d⟩ := depth_spec h (b.trans_lt wide)
  simp only [classify,r,jump_spec p k t x (by omega),Measured.bind,Measured.map,d,Ensures]
  exact ⟨by omega,h,b,lt,e,q⟩

structure Index (n : ℕ) where
  rows : List (Row n)
  label : Fin n → Label n

inductive Event | write | test

def chargeCells {α : Type} (c : Measured Cell α) : Measured Event α := ⟨c.value,c.cost⟩

def index (p : Row n) (k : ℕ) : Measured Event (Index n) :=
  (chargeCells (Lifting.build p k)).bind fun rows =>
  (chargeCells (windows p k)).bind fun w =>
    (tabulate (fun x =>
      let z := classify p rows w x
      (⟨z.value,z.cost + 1⟩ : Measured Event (Label n)))).map (Index.mk rows)

def levels (n : ℕ) := Nat.log 2 n + 1

def build (p : Row n) := index p (levels n)

structure Ready (p : Row n) (z : Index n) : Prop where
  rows : z.rows = (Lifting.build p (levels n)).value
  labels : ∀ x, Decomposes p (levels n) x (z.label x)

theorem build_spec (p : Row n) : (build p).Ensures ((4 * levels n + 1)*n) (Ready p) := by
  let k := levels n
  obtain ⟨c,ok⟩ := windows_spec p k
  obtain ⟨b,_⟩ := Lifting.build_spec p k
  have q := classify_spec (show n < 2^k from Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    p _ ok
  simp only [build,index,Measured.bind,Measured.map,chargeCells,tabulate_value,tabulate_cost,Ensures]
  refine ⟨?_,rfl,fun x => (q x).2⟩
  have t := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
    Nat.add_le_add_right (q x).1 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at t
  change (Lifting.build p k).cost + ((windows p k).cost + _) ≤ (4*k+1)*n
  rw [b,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [Nat.mul_comm n,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at t
  dsimp only [k] at *
  omega

end AlgorithmAnalysis.Functional
