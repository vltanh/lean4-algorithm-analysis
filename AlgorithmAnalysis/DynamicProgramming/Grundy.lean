module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Batteries.Data.Nat.Bitwise

/-! Normal play in impartial games. A position is losing exactly when no
legal move reaches a losing position. Components change one at a time. -/
@[expose] public section
namespace AlgorithmAnalysis.Grundy
open Measured
inductive Probe | membership
inductive Op | xor

def seek (xs : List ℕ) (i : ℕ) : ℕ → Measured Probe ℕ
  | 0 => .pure i
  | fuel+1 =>
    if i ∈ xs then
      let z := seek xs (i+1) fuel
      ⟨z.value,z.cost+1⟩
    else ⟨i,1⟩

def mex (xs : List ℕ) := seek xs 0 (xs.length+1)

theorem seek_spec (xs : List ℕ) (i fuel : ℕ) :
    let z := seek xs i fuel
    i ≤ z.value ∧ (∀ j, i ≤ j → j < z.value → j ∈ xs) ∧
    (z.value = i+fuel ∧ z.cost = fuel ∨ z.value ∉ xs ∧ z.cost+i = z.value+1) := by
  induction fuel generalizing i with
  | zero => simp [seek,Measured.pure]; omega
  | succ k ih =>
    rw [seek]
    split
    next h =>
      obtain ⟨b,m,e⟩ := ih (i+1)
      dsimp only
      refine ⟨by omega,fun j le lt => ?_,?_⟩
      · by_cases eq : j=i
        · rwa [eq]
        · exact m j (by omega) lt
      · rcases e with e|e
        · exact .inl ⟨by omega,by omega⟩
        · exact .inr ⟨e.1,by omega⟩
    next h => exact ⟨le_rfl,fun j a b => False.elim (Nat.not_lt_of_ge a b),.inr ⟨h,Nat.add_comm _ _⟩⟩

theorem mex_spec (xs : List ℕ) :
    let z := mex xs
    z.value ∉ xs ∧ (∀ j < z.value, j ∈ xs) ∧ z.cost = z.value+1 ∧ z.cost ≤ xs.length+1 := by
  obtain ⟨_,m,e⟩ := seek_spec xs 0 (xs.length+1)
  have sub : Finset.range (mex xs).value ⊆ xs.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (m i (Nat.zero_le _) (Finset.mem_range.mp hi))
  have b := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_range,mex] at b
  unfold mex
  dsimp only
  rcases e with e|e
  · omega
  · exact ⟨e.1,fun j => m j (Nat.zero_le _),by omega,by omega⟩

theorem mex_sharp (n : ℕ) : (mex (List.range n)).cost = n+1 := by
  obtain ⟨p,_,c,b⟩ := mex_spec (List.range n)
  rw [List.length_range] at b
  rw [List.mem_range] at p
  omega

variable {α β : Type}

/-- The two defining properties uniquely determining the least excluded value. -/
structure Values (move : α → α → Prop) (g : α → ℕ) : Prop where
  avoid : ∀ p q, move p q → g q ≠ g p
  reach : ∀ p i, i < g p → ∃ q, move p q ∧ g q = i

theorem from_mex (moves : α → List α) (g : α → ℕ)
    (eq : ∀ p, g p = (mex ((moves p).map g)).value) :
    Values (fun p q => q ∈ moves p) g := by
  constructor
  · intro p q h e
    exact (mex_spec _).1 (List.mem_map.mpr ⟨q,h,e.trans (eq p)⟩)
  · intro p i hi
    rw [eq p] at hi
    exact List.mem_map.mp ((mex_spec _).2.1 i hi)

inductive SumMove (r : α → α → Prop) (s : β → β → Prop) : α × β → α × β → Prop
  | left {x y z} : r x y → SumMove r s (x,z) (y,z)
  | right {x y z} : s y z → SumMove r s (x,y) (x,z)

theorem compose {r : α → α → Prop} {s : β → β → Prop} {g : α → ℕ} {f : β → ℕ}
    (u : Values r g) (v : Values s f) :
    Values (SumMove r s) (fun p => g p.1 ^^^ f p.2) := by
  constructor
  · intro p q h
    cases h with
    | left e => exact fun eq => u.avoid _ _ e (Nat.xor_left_inj.mp eq)
    | right e => exact fun eq => v.avoid _ _ e (Nat.xor_right_inj.mp eq)
  · rintro ⟨x,y⟩ i hi
    rcases Nat.lt_xor_cases hi with a|a
    · obtain ⟨x',m,e⟩ := u.reach x _ a
      exact ⟨(x',y),.left m,by simp [e]⟩
    · obtain ⟨y',m,e⟩ := v.reach y _ a
      exact ⟨(x,y'),.right m,by dsimp; rw [e,Nat.xor_comm (g x),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩

/-- Any normal-play classification on a well-founded move relation agrees. -/
theorem outcome {r : α → α → Prop} {g : α → ℕ} (u : Values r g)
    (wf : WellFounded (fun x y => r y x)) (losing : α → Prop)
    (rule : ∀ p, losing p ↔ ∀ q, r p q → ¬ losing q) (p : α) :
    losing p ↔ g p = 0 := by
  induction p using wf.induction with
  | h p ih =>
    rw [rule]
    constructor
    · intro h
      by_contra! nz
      obtain ⟨q,m,e⟩ := u.reach p 0 (by omega)
      exact h q m ((ih q m).mpr e)
    · exact fun e q m l => u.avoid p q m (((ih q m).mp l).trans e.symm)

inductive Take : List ℕ → List ℕ → Prop
  | first {x y xs} : y < x → Take (x::xs) (y::xs)
  | later {x xs ys} : Take xs ys → Take (x::xs) (x::ys)

def nim : List ℕ → Measured Op ℕ
  | [] => .pure 0
  | x::xs => (nim xs).bind fun v => tick Op (x ^^^ v)

theorem nim_cost (xs : List ℕ) : (nim xs).cost = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [nim,Measured.bind,tick,ih]

theorem nim_spec : Values Take (fun p => (nim p).value) := by
  constructor
  · intro p q h
    induction h with
    | first e => exact fun eq => Nat.ne_of_lt e (Nat.xor_left_inj.mp eq)
    | later _ ih => exact fun eq => ih (Nat.xor_right_inj.mp eq)
  · intro p i hi
    induction p generalizing i with
    | nil => exact False.elim (Nat.not_lt_zero i hi)
    | cons x xs ih =>
      change i < x ^^^ (nim xs).value at hi
      rcases Nat.lt_xor_cases hi with a|a
      · exact ⟨_,.first a,by simp [nim,Measured.bind,tick]⟩
      · obtain ⟨q,m,e⟩ := ih _ a
        exact ⟨_,.later m,by change x ^^^ (nim q).value = i; rw [e,Nat.xor_comm x,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩

theorem decreasing (xs ys : List ℕ) (h : Take xs ys) : ys.sum < xs.sum := by
  induction h with
  | first e => simp [e]
  | later _ ih => simp [ih]

theorem nim_outcome (losing : List ℕ → Prop)
    (rule : ∀ p, losing p ↔ ∀ q, Take p q → ¬ losing q) (xs : List ℕ) :
    losing xs ↔ (nim xs).value = 0 :=
  outcome nim_spec (Subrelation.wf (fun h => decreasing _ _ h)
    (measure (fun s : List ℕ => s.sum)).wf) losing rule xs

/-- Search for the first heap that can be reduced by XOR with d. -/
def reduceBy (d : ℕ) : List ℕ → Measured Op (Option (List ℕ))
  | [] => .pure none
  | x::xs =>
    let y := x ^^^ d
    if y < x then ⟨some (y::xs),1⟩ else
      let z := reduceBy d xs
      ⟨z.value.map (x::·),z.cost+1⟩

theorem reduction (d : ℕ) (xs : List ℕ) :
    let z := reduceBy d xs
    z.cost ≤ xs.length ∧
    match z.value with
    | some ys => Take xs ys ∧ (nim ys).value = (nim xs).value ^^^ d
    | none => z.cost = xs.length ∧
        ∀ ys, Take xs ys → (nim ys).value ≠ (nim xs).value ^^^ d := by
  induction xs with
  | nil => exact ⟨le_rfl,rfl,by intro ys h; cases h⟩
  | cons x xs ih =>
    obtain ⟨b,p⟩ := ih
    simp only [reduceBy]
    split
    next h =>
      refine ⟨by simp, .first h, ?_⟩
      change x ^^^ d ^^^ (nim xs).value = x ^^^ (nim xs).value ^^^ d
      rw [Nat.xor_assoc,Nat.xor_comm d,Nat.xor_assoc]
    next h =>
      cases e : (reduceBy d xs).value with
      | some ys =>
        rw [e] at p
        obtain ⟨m,v⟩ := p
        refine ⟨Nat.succ_le_succ b,.later m,?_⟩
        change x ^^^ (nim ys).value = x ^^^ (nim xs).value ^^^ d
        rw [v,Nat.xor_assoc]
      | none =>
        rw [e] at p
        obtain ⟨c,avoid⟩ := p
        refine ⟨Nat.succ_le_succ b,congrArg Nat.succ c,?_⟩
        intro ys m bad
        cases m with
        | @first _ y _ lt =>
          change y ^^^ (nim xs).value = x ^^^ (nim xs).value ^^^ d at bad
          rw [Nat.xor_assoc x,Nat.xor_comm (nim xs).value,← Nat.xor_assoc] at bad
          exact h ((Nat.xor_left_inj.mp bad) ▸ lt)
        | @later _ _ zs a =>
          change x ^^^ (nim zs).value = x ^^^ (nim xs).value ^^^ d at bad
          rw [Nat.xor_assoc] at bad
          exact avoid _ a (Nat.xor_right_inj.mp bad)

def strategy (xs : List ℕ) := (nim xs).bind (fun d => reduceBy d xs)

theorem strategy_spec (xs : List ℕ) :
    let z := strategy xs
    z.cost ≤ 2*xs.length ∧
    match z.value with
    | none => (nim xs).value = 0 ∧ z.cost = 2*xs.length
    | some ys => Take xs ys ∧ (nim ys).value = 0 := by
  obtain ⟨b,v⟩ := reduction (nim xs).value xs
  simp only [strategy,Measured.bind,nim_cost]
  refine ⟨by omega,?_⟩
  cases e : (reduceBy (nim xs).value xs).value with
  | some ys =>
    rw [e] at v
    simpa only [Nat.xor_self] using v
  | none =>
    rw [e] at v
    obtain ⟨c,a⟩ := v
    refine ⟨?_,by omega⟩
    by_contra! nz
    obtain ⟨q,m,f⟩ := nim_spec.reach xs 0 (by omega)
    exact a q m (f.trans (Nat.xor_self _).symm)

theorem strategy_sharp (n : ℕ) :
    (strategy (List.replicate n 0)).cost = 2*n := by
  have e : ∀ d, (reduceBy d (List.replicate n 0)).cost = n := by
    intro d
    induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,reduceBy,ih]
  simp [strategy,Measured.bind,nim_cost,e,Nat.two_mul]

end AlgorithmAnalysis.Grundy
