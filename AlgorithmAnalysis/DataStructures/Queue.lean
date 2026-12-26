module
public import AlgorithmAnalysis.Core.Ledger

/-!
# Amortized costs of a FIFO queue and a binary counter

The queue charges one event for each request and one for each element
transferred between stacks. Its output records every pop, including an
empty pop. The binary counter charges one event per bit flip.
-/

@[expose] public section
namespace AlgorithmAnalysis.Queue
variable {α : Type}

inductive Event | request | transfer
inductive Op (α : Type) | push (x : α) | pop
  deriving Repr

structure State (α : Type) where
  front : List α
  back : List α
  out : List (Option α)
  deriving Repr

def contents (s : State α) := s.front ++ s.back.reverse
def view (s : State α) := (contents s,s.out)

def reference (s : List α × List (Option α)) : Op α → List α × List (Option α)
  | .push a => (s.1 ++ [a],s.2)
  | .pop => (s.1.tail,s.1.head?::s.2)

def step (s : State α) (op : Op α) : Measured Event (State α) :=
  (Measured.mk () 1).bind fun _ =>
    match op with
    | .push a => .pure {s with back := a::s.back}
    | .pop =>
        match s.front with
        | x::l => .pure ⟨l,s.back,some x::s.out⟩
        | [] => (Measured.count Event (fun l x => x :: l) [] s.back).map
            fun l => ⟨l.tail,[],l.head?::s.out⟩

def charge : Op α → Nat | .push _ => 2 | .pop => 1

def run (ops : List (Op α)) :=
  (Measured.fold step ⟨[],[],[]⟩ ops).map fun t => (contents t,t.out.reverse)

theorem step_spec (s : State α) (op : Op α) :
    view (step s op).value = reference (view s) op ∧
    (step s op).cost + (step s op).value.back.length = s.back.length + charge op ∧
    (step s op).cost ≤ s.back.length + 1 := by
  obtain ⟨f,b,o⟩ := s
  cases op <;> cases f <;>
    simp [step, Measured.bind, Measured.pure, Measured.map, Measured.count_exact,
      reference, view, contents, charge, Nat.add_comm] <;> omega

theorem simulate (s : State α) (ops : List (Op α)) :
    let z := Measured.fold step s ops
    view z.value = ops.foldl reference (view s) ∧
    z.cost + z.value.back.length = s.back.length + (ops.map charge).sum := by
  obtain ⟨same,_,cost⟩ := Measured.simulate_exact_list step view reference (fun _ => True)
    (fun t => t.back.length) charge
    (fun t op _ => ⟨(step_spec t op).1, trivial, (step_spec t op).2.1⟩) s trivial ops
  exact ⟨same,cost⟩

private theorem charge_bound (ops : List (Op α)) :
    (ops.map charge).sum ≤ 2 * ops.length := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    cases op <;> simp only [List.map_cons,List.sum_cons,List.length_cons,charge] <;> omega

/-- The last request costs at most one plus the available potential. -/
theorem final_bound (ops : List (Op α)) (op : Op α) :
    (run (ops ++ [op])).cost ≤ (ops.map charge).sum + 1 := by
  let t := Measured.fold step ⟨[],[],[]⟩ ops
  have paid : t.cost + t.value.back.length = 0 + (ops.map charge).sum :=
    (simulate ⟨[],[],[]⟩ ops).2
  have last := (step_spec t.value op).2.2
  simp only [run, Measured.map, Measured.fold_append, Measured.bind, Measured.fold, Measured.pure]
  change t.cost + ((step t.value op).cost + 0) ≤ _
  omega

theorem run_bound (ops : List (Op α)) : (run ops).cost ≤ 2 * ops.length - 1 := by
  rcases List.eq_nil_or_concat ops with rfl | ⟨ops,op,rfl⟩
  · exact Nat.le_refl _
  rw [List.concat_eq_append,List.length_append,List.length_singleton]
  have final := final_bound ops op
  have paid := charge_bound ops
  omega

theorem run_spec (ops : List (Op α)) :
    (run ops).Ensures (2 * ops.length)
      (fun p => (p.1,p.2.reverse) = ops.foldl reference ([],[])) := by
  refine ⟨Nat.le_trans (run_bound ops) (Nat.sub_le _ _),?_⟩
  simp only [run, Measured.map, List.reverse_reverse]
  exact (simulate ⟨[],[],[]⟩ ops).1

theorem pushes (s : State α) (xs : List α) :
    Measured.fold step s (xs.map Op.push) =
      ⟨{s with back := xs.reverse ++ s.back},xs.length⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp [Measured.fold, step, Measured.bind, Measured.pure, ih, Nat.add_comm]

theorem burst (xs : List α) :
    let ops := xs.map Op.push ++ [Op.pop]
    run ops = ⟨(xs.tail,[xs.head?]), 2*xs.length+1⟩ := by
  simp [run, Measured.fold_append, pushes, Measured.fold, step, Measured.bind,
    Measured.pure, Measured.map, Measured.count_exact, contents]
  omega

theorem worst [Inhabited α] (n : Nat) :
    (∀ ops : List (Op α), ops.length = n → (run ops).cost ≤ 2*n-1) ∧
    ∃ ops : List (Op α), ops.length = n ∧ (run ops).cost = 2*n-1 := by
  refine ⟨fun ops eq => eq ▸ run_bound ops, ?_⟩
  cases n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n =>
    let xs := List.replicate n (default : α)
    refine ⟨xs.map Op.push ++ [.pop], by simp [xs], ?_⟩
    rw [burst]
    simp only [xs, List.length_replicate]
    omega

private theorem all_pushes (ops : List (Op α)) (h : (ops.map charge).sum = 2 * ops.length) :
    ∃ xs : List α, ops = xs.map Op.push := by
  induction ops with
  | nil => exact ⟨[],rfl⟩
  | cons op ops ih =>
    have bound := charge_bound ops
    cases op with
    | pop =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,charge] at h
      omega
    | push x =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,charge] at h
      obtain ⟨xs,rfl⟩ := ih (by omega)
      exact ⟨x::xs,rfl⟩

/-- Beyond a single request the worst streams are exactly a batch of pushes and a final pop. -/
theorem worst_iff (ops : List (Op α)) (long : 1 < ops.length) :
    (run ops).cost = 2 * ops.length - 1 ↔ ∃ xs : List α, ops = xs.map Op.push ++ [Op.pop] := by
  constructor
  · intro h
    rcases List.eq_nil_or_concat ops with rfl | ⟨ops,op,rfl⟩
    · simp at long
    rw [List.concat_eq_append] at h long ⊢
    simp only [List.length_append,List.length_singleton] at h long
    have final := final_bound ops op
    have paid := charge_bound ops
    obtain ⟨xs,rfl⟩ := all_pushes ops (by omega)
    cases op with
    | pop => exact ⟨xs,rfl⟩
    | push x =>
      rw [show xs.map Op.push ++ [Op.push x] = (xs ++ [x]).map Op.push by simp] at h
      simp only [run, Measured.map, pushes, List.length_map, List.length_append,
        List.length_singleton] at h long
      omega
  · rintro ⟨xs,rfl⟩
    rw [burst]
    simp only [List.length_map, List.length_append, List.length_singleton]
    omega

end AlgorithmAnalysis.Queue

namespace AlgorithmAnalysis.BinaryCounter

inductive Event | flip

/-- Bits are stored least significant first. Omitted high bits read as zero. -/
def value : List Bool → Nat
  | [] => 0
  | false::bs => 2 * value bs
  | true::bs => 2 * value bs + 1

def popcount (bs : List Bool) := bs.count true

def increment : List Bool → Measured Event (List Bool)
  | [] => ⟨[true],1⟩
  | false::bs => ⟨true::bs,1⟩
  | true::bs => (Measured.mk false 1).bind fun bit =>
      (increment bs).map (bit :: ·)

def run (bs : List Bool) (n : Nat) :=
  Measured.fold (fun bits _ => increment bits) bs (List.replicate n ())

theorem increment_spec (bs : List Bool) :
    let z := increment bs
    value z.value = value bs + 1 ∧ z.cost + popcount z.value = popcount bs + 2 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨eq,flips⟩ := ih
    cases b <;> simp only [increment, Measured.bind, Measured.map, value, popcount,
      List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)] at eq flips ⊢ <;>
      constructor <;> first | trivial | omega

private theorem unit_stream (n m : Nat) :
    (List.replicate n ()).foldl (fun x _ => x + 1) m = m + n ∧
    ((List.replicate n ()).map (fun _ => 2)).sum = 2 * n := by
  induction n generalizing m with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,count⟩ := ih (m+1)
    simp only [List.replicate_succ, List.foldl_cons, List.map_cons, List.sum_cons, eq, count]
    constructor <;> omega

theorem run_spec (bs : List Bool) (n : Nat) :
    let z := run bs n
    value z.value = value bs + n ∧ z.cost + popcount z.value = popcount bs + 2*n := by
  obtain ⟨eq,_,cost⟩ := Measured.simulate_exact_list (fun bits _ => increment bits)
    value (fun v _ => v+1) (fun _ => True) popcount (fun _ => 2)
    (fun bits _ _ => ⟨(increment_spec bits).1, trivial, (increment_spec bits).2⟩)
    bs trivial (List.replicate n ())
  rw [(unit_stream n (value bs)).1] at eq
  rw [(unit_stream n (value bs)).2] at cost
  exact ⟨eq,cost⟩

theorem from_zero (n : Nat) :
    let z := run [] n
    value z.value = n ∧ z.cost + popcount z.value = 2*n := by
  simpa only [value, popcount, List.count_nil, Nat.zero_add] using run_spec [] n

theorem popcount_zero (bs : List Bool) : popcount bs = 0 ↔ value bs = 0 := by
  induction bs with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    cases b <;> simp only [value, popcount, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true)] at ih ⊢ <;> omega

theorem popcount_one (bs : List Bool) :
    popcount bs = 1 ↔ ∃ d : Nat, value bs = 2 ^ d := by
  induction bs with
  | nil =>
    refine ⟨by simp [popcount], ?_⟩
    rintro ⟨d,h⟩
    have := Nat.pow_pos (by decide : 0 < 2) (n := d)
    simp only [value] at h
    omega
  | cons b bs ih =>
    have zero := popcount_zero bs
    cases b <;> simp only [value, popcount, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true)] at zero ih ⊢
    · rw [ih]
      constructor
      · rintro ⟨d,hd⟩
        exact ⟨d+1,by rw [Nat.pow_succ,hd,Nat.mul_comm]⟩
      · rintro ⟨d,hd⟩
        cases d with
        | zero => simp only [Nat.pow_zero] at hd; omega
        | succ d =>
          rw [Nat.pow_succ] at hd
          exact ⟨d,by omega⟩
    · constructor
      · intro h; exact ⟨0,by rw [Nat.pow_zero]; omega⟩
      · rintro ⟨d,hd⟩
        cases d with
        | zero => rw [Nat.pow_zero] at hd; omega
        | succ d => rw [Nat.pow_succ] at hd; omega

theorem from_zero_bound (n : Nat) : (run [] n).cost ≤ 2*n - 1 := by
  obtain ⟨eq,balance⟩ := from_zero n
  have := popcount_zero (run [] n).value
  omega

/-- Among positive endpoints, counting to a power of two leaves the least possible potential. -/
theorem from_zero_sharp (n : Nat) (pos : 0 < n) :
    (run [] n).cost = 2*n - 1 ↔ ∃ d : Nat, n = 2 ^ d := by
  obtain ⟨eq,balance⟩ := from_zero n
  have count := popcount_one (run [] n).value
  rw [eq] at count
  rw [← count]
  omega

end AlgorithmAnalysis.BinaryCounter
