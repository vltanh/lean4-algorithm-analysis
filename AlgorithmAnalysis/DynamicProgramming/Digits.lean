module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Range

/-! Digit DP for any deterministic automaton. Fixed-width strings retain
leading zeros. A started flag, if required, belongs to the state. -/
@[expose] public section
namespace AlgorithmAnalysis.Digits
open Measured

structure Machine (q : ℕ) where
  next : Fin q → ℕ → Fin q
  final : Fin q → Bool

variable {q : ℕ}
abbrev Word := List ℕ
abbrev Row (q : ℕ) := Vector (ℕ × ℕ) q
inductive Work | transition

/-- Explicit enumeration for the independent specification. -/
def words (b : ℕ) : ℕ → List Word
  | 0 => [[]]
  | k+1 => (List.range b).flatMap fun d => (words b k).map (d::·)

def within : Word → Word → Bool
  | [],_ => true
  | _::_,[] => false
  | d::w,e::u => if d=e then within w u else decide (d<e)

def accept (m : Machine q) (s : Fin q) (w : Word) :=
  if m.final (w.foldl m.next s) then 1 else 0

def brute (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :=
  let ws := words b u.length
  ((ws.map (accept m s)).sum,
    (ws.map (fun w => if within w u then accept m s w else 0)).sum)

def collect (m : Machine q) (s : Fin q) (e : ℕ) (v : Row q) :
    List ℕ → ℕ × ℕ
  | [] => (0,0)
  | d::ds =>
    let p := v[m.next s d]
    let r := collect m s e v ds
    (p.1+r.1,(if d=e then p.2 else if d<e then p.1 else 0)+r.2)

def table (m : Machine q) (b : ℕ) : Word → Measured Work (Row q)
  | [] => .pure (Vector.ofFn fun s => let k := accept m s []; (k,k))
  | e::u => (table m b u).bind fun v =>
    let ds := List.range b
    ⟨Vector.ofFn (fun s => collect m s e v ds),q*ds.length⟩

private theorem collect_spec (m : Machine q) (b : ℕ) (s : Fin q) (u : Word)
    (v : Row q) (h : ∀ i : Fin q, v[i] = brute m b i u) (e : ℕ) (ds : List ℕ) :
    let ws := ds.flatMap fun d => (words b u.length).map (d::·)
    collect m s e v ds = ((ws.map (accept m s)).sum,
      (ws.map (fun w => if within w (e::u) then accept m s w else 0)).sum) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have a : ∀ w, accept m s (d::w) = accept m (m.next s d) w := fun _ => rfl
    simp only [collect,ih,h,brute,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,a,within]
    by_cases eq : d=e
    · simp [eq]
    · by_cases lt : d<e <;> simp [eq,lt]

theorem table_spec (m : Machine q) (b : ℕ) (u : Word) :
    (table m b u).cost = u.length * (q*b) ∧
    ∀ i : Fin q, (table m b u).value[i] = brute m b i u := by
  induction u with
  | nil =>
    simp [table,Measured.pure,brute,words,within]
  | cons e u ih =>
    obtain ⟨c,v⟩ := ih
    simp only [table,Measured.bind,c,List.length_range,List.length_cons,Nat.succ_mul]
    refine ⟨trivial,fun s => ?_⟩
    simpa [brute,words] using collect_spec m b s u _ v e (List.range b)

def count (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :=
  (table m b u).map (fun v => v[s].2)

theorem count_spec (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :
    (count m b s u).value = ((words b u.length).map
      (fun w => if within w u then accept m s w else 0)).sum ∧
    (count m b s u).cost = u.length * (q*b) := by
  obtain ⟨c,v⟩ := table_spec m b u
  simp [count,Measured.map,c,v,brute]

/-- Most significant digit first, with exactly d places when x < b^d. -/
def encode (b : ℕ) : ℕ → ℕ → Word
  | 0,_ => []
  | d+1,x => x / b^d :: encode b d (x % b^d)

@[simp] theorem encode_length (b d x : ℕ) : (encode b d x).length = d := by
  induction d generalizing x <;> simp_all [encode]

private theorem blocks (b n : ℕ) :
    List.range (n*b) = (List.range b).flatMap fun i =>
      (List.range n).map fun j => n*i+j := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,List.range_add,ih,List.range_succ,List.flatMap_append]; simp

theorem enumerate (b d : ℕ) :
    words b d = (List.range (b^d)).map (encode b d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [words,pow_succ,blocks,List.map_flatMap]
    congr 1
    funext i
    rw [ih,List.map_map,List.map_map]
    apply List.map_congr_left
    intro j hj
    have le := List.mem_range.mp hj
    simp [encode,Nat.mul_add_div (show 0 < b^d by omega),
      Nat.div_eq_of_lt le,Nat.mod_eq_of_lt le]

theorem within_spec {b : ℕ} (hb : 1 < b) (d : ℕ) {x u : ℕ}
    (hx : x < b^d) (hu : u < b^d) :
    within (encode b d x) (encode b d u) = true ↔ x ≤ u := by
  induction d generalizing x u with
  | zero => simp [encode,within]; simp at hx hu; omega
  | succ d ih =>
    have pos : 0 < b^d := Nat.pow_pos (by omega)
    simp only [encode,within]
    split
    next e =>
      rw [ih (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)]
      have a := Nat.div_add_mod x (b^d)
      have c := Nat.div_add_mod u (b^d)
      rw [e] at a
      omega
    next e =>
      rw [decide_eq_true_eq]
      constructor
      · intro h
        by_contra bad
        have := Nat.div_le_div_right (show u ≤ x by omega) (c:=b^d)
        omega
      · intro h
        have := Nat.div_le_div_right h (c:=b^d)
        omega

/-- Do not run the original machine until the first significant digit.
The all-zero word feeds one zero to the original start state. -/
def padded (m : Machine q) (s : Fin q) : Machine (q+1) where
  next i d := Fin.cases (if d = 0 then 0 else (m.next s d).succ)
    (fun t => (m.next t d).succ) i
  final := Fin.cases (m.final (m.next s 0)) m.final

def strip : Word → Word
  | [] => [0]
  | d::w => if d = 0 then strip w else d::w

theorem started (m : Machine q) (s t : Fin q) (w : Word) :
    accept (padded m s) t.succ w = accept m t w := by
  induction w generalizing t with
  | nil => simp [accept,padded]; rfl
  | cons d w ih =>
    change accept (padded m s) ((padded m s).next t.succ d) w = accept m (m.next t d) w
    have e : (padded m s).next t.succ d = (m.next t d).succ := by simp [padded]
    rw [e,ih]

theorem leading (m : Machine q) (s : Fin q) (w : Word) :
    accept (padded m s) 0 w = accept m s (strip w) := by
  induction w with
  | nil => simp [accept,padded,strip]; rfl
  | cons d w ih =>
    change accept (padded m s) ((padded m s).next 0 d) w = _
    have e : (padded m s).next 0 d = if d=0 then 0 else (m.next s d).succ := by simp [padded]
    rw [e,strip]
    split
    · exact ih
    · exact started m s (m.next s d) w

def canonical (b x : ℕ) := strip (encode b (Nat.log b x+1) x)

theorem strip_eq {b : ℕ} (hb : 1 < b) (x d : ℕ) (hd : x < b^d) :
    strip (encode b d x) = canonical b x := by
  by_cases z : x = 0
  · subst x
    have zero : ∀ n, strip (encode b n 0) = [0] := by
      intro n
      induction n <;> simp_all [encode,strip]
    unfold canonical
    rw [zero,zero]
  have h : Nat.log b x + 1 ≤ d := by
    have := (Nat.log_lt_iff_lt_pow hb z).mpr hd
    omega
  induction d, h using Nat.le_induction with
  | base => rfl
  | succ d h ih =>
    have lt := (Nat.log_lt_iff_lt_pow hb z).mp (show Nat.log b x < d by omega)
    rw [encode,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,strip,ite_eq_left rfl]
    exact ih lt

def upto (m : Machine q) (b : ℕ) (s : Fin q) (u : ℕ) :=
  count (padded m s) b 0 (encode b (Nat.log b u + 1) u)

theorem upto_spec (m : Machine q) {b : ℕ} (hb : 1 < b) (s : Fin q) (u : ℕ) :
    (upto m b s u).value =
      ∑ x ∈ Finset.range (u+1), accept m s (canonical b x) ∧
    (upto m b s u).cost = (Nat.log b u+1)*((q+1)*b) := by
  let d := Nat.log b u + 1
  have hu : u < b^d := Nat.lt_pow_succ_log_self hb u
  obtain ⟨a,c⟩ := count_spec (padded m s) b 0 (encode b d u)
  rw [encode_length] at a c
  refine ⟨a.trans ?_,c⟩
  rw [enumerate,List.map_map,← List.sum_toFinset _ List.nodup_range]
  have r : (List.range (b^d)).toFinset = Finset.range (b^d) := by ext; simp
  have f : (Finset.range (b^d)).filter (fun x => x ≤ u) = Finset.range (u+1) := by
    ext; simp; omega
  rw [r,← f,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have li := Finset.mem_range.mp hi
  simp only [Function.comp_def,leading,strip_eq hb i d li,within_spec hb d li hu]

/-- Count an inclusive integer interval. Skip both passes for an empty
interval and the lower pass when it would have a negative cutoff. -/
def interval (m : Machine q) (b : ℕ) (s : Fin q) (l u : ℕ) : Measured Work ℕ :=
  if u < l then .pure 0 else
  if l = 0 then upto m b s u else
    (upto m b s u).bind fun hi => (upto m b s (l-1)).map (hi-·)

def places (b l u : ℕ) :=
  if u < l then 0 else Nat.log b u + 1 + if l = 0 then 0 else Nat.log b (l-1) + 1

theorem interval_spec (m : Machine q) {b : ℕ} (hb : 1 < b) (s : Fin q) (l u : ℕ) :
    (interval m b s l u).value =
      ∑ x ∈ Finset.Ico l (u+1), accept m s (canonical b x) ∧
    (interval m b s l u).cost = places b l u * ((q+1)*b) := by
  unfold interval places
  split
  next e =>
    have z : Finset.Ico l (u+1) = ∅ := by ext; simp; omega
    simp [Measured.pure,z]
  next e =>
    obtain ⟨a,c⟩ := upto_spec m hb s u
    split
    next h =>
      subst l
      have eq : Finset.Ico 0 (u+1) = Finset.range (u+1) := by ext; simp
      simp [eq,a,c]
    next h =>
      obtain ⟨g,t⟩ := upto_spec m hb s (l-1)
      have sum := Finset.sum_range_add_sum_Ico (fun x => accept m s (canonical b x))
        (show l ≤ u+1 by omega)
      rw [show l-1+1=l by omega] at g
      simp only [Measured.bind,Measured.map,a,c,g,t,← Nat.add_mul]
      exact ⟨by omega,trivial⟩

def decode (b : ℕ) : Word → ℕ
  | [] => 0
  | x::xs => b^xs.length*x + decode b xs

theorem encode_spec {b : ℕ} (hb : 1 < b) (d x : ℕ) (lt : x < b^d) :
    decode b (encode b d x) = x ∧ ∀ e ∈ encode b d x, e < b := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero] at lt
    simp [encode,decode,show x=0 by omega]
  | succ d ih =>
    have pos : 0 < b^d := Nat.pow_pos (by omega)
    obtain ⟨a,c⟩ := ih _ (Nat.mod_lt x pos)
    rw [pow_succ',← Nat.div_lt_iff_lt_mul pos] at lt
    simp only [encode,decode,encode_length,a,Nat.div_add_mod]
    exact ⟨trivial,fun e h => (List.mem_cons.mp h).elim (fun g => g.symm ▸ lt) (c e)⟩

theorem canonical_spec {b : ℕ} (hb : 1 < b) (x : ℕ) :
    decode b (canonical b x) = x ∧ (∀ e ∈ canonical b x, e < b) ∧
      (if x = 0 then canonical b x = [0] else
        (canonical b x).length = Nat.log b x + 1 ∧ (canonical b x).head? ≠ some 0) := by
  by_cases z : x = 0
  · subst x
    rw [← strip_eq hb 0 0 (by simp)]
    simp [encode,strip,decode,show 0 < b by omega]
  have pos : 0 < b^(Nat.log b x) := Nat.pow_pos (by omega)
  have nz : x / b^(Nat.log b x) ≠ 0 :=
    (Nat.div_pos (Nat.pow_log_le_self b z) pos).ne'
  have e : canonical b x = encode b (Nat.log b x+1) x := by
    rw [canonical,encode,strip,ite_eq_right nz]
  obtain ⟨a,c⟩ := encode_spec hb _ _ (Nat.lt_pow_succ_log_self hb x)
  rw [e,ite_eq_right z]
  refine ⟨a,c,encode_length _ _ _,?_⟩
  simp [encode,nz]

end AlgorithmAnalysis.Digits
