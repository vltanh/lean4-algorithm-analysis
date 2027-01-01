module
public import AlgorithmAnalysis.Advanced.Freivalds
public import Mathlib.Tactic.Linarith

/-! Weighted cuts with a vertex order. Each edge is stored once, in
the adjacency list of its later endpoint. -/

@[expose] public section
namespace AlgorithmAnalysis.MaxCut

variable {V : Type} [DecidableEq V]
abbrev Row (V : Type) := List (V × ℕ)
abbrev Graph (V : Type) := List (V × Row V)
inductive Inspections

def gain (c : V → Bool) (b : Bool) : Row V → ℕ
  | [] => 0
  | (v,w)::xs => (if c v = b then 0 else w) + gain c b xs

def cut (c : V → Bool) : Graph V → ℕ
  | [] => 0
  | (v,r)::g => gain c (c v) r + cut c g

def mass : Graph V → ℕ
  | [] => 0
  | (_,r)::g => (r.map Prod.snd).sum + mass g

def edges : Graph V → ℕ
  | [] => 0
  | (_,r)::g => r.length + edges g

def fresh (v : V) : Graph V → Prop
  | [] => True
  | (u,r)::g => v ≠ u ∧ (∀ e ∈ r, e.1 ≠ v) ∧ fresh v g

def ordered : Graph V → Prop
  | [] => True
  | (v,r)::g => (∀ e ∈ r, e.1 ≠ v) ∧ fresh v g ∧ ordered g

theorem unaffected (c : V → Bool) (v : V) (b a : Bool) (r : Row V) (h : ∀ e ∈ r, e.1 ≠ v) :
    gain (Function.update c v b) a r = gain c a r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rcases x with ⟨u,w⟩
    simp only [List.forall_mem_cons] at h
    simp [gain,Function.update_of_ne h.1,ih h.2]

theorem prior (c : V → Bool) (v : V) (b : Bool) (g : Graph V) (h : fresh v g) :
    cut (Function.update c v b) g = cut c g := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rcases x with ⟨u,r⟩
    obtain ⟨a,f,z⟩ := h
    simp only [cut,Function.update_of_ne a.symm,unaffected c v b _ r f,ih z]

omit [DecidableEq V] in
theorem partition (c : V → Bool) (r : Row V) :
    gain c false r + gain c true r = (r.map Prod.snd).sum := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rcases x with ⟨u,w⟩
    cases e : c u <;> simp [gain,e] <;> omega

def greedy : Graph V → Measured Inspections (V → Bool)
  | [] => ⟨fun _ => false,0⟩
  | (v,r)::g =>
    let s := greedy g
    let b := decide (gain s.value false r ≤ gain s.value true r)
    ⟨Function.update s.value v b,s.cost+r.length+r.length⟩

theorem guarantee (g : Graph V) (h : ordered g) :
    mass g ≤ 2 * cut (greedy g).value g ∧ (greedy g).cost = 2 * edges g := by
  induction g with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons x g ih =>
    rcases x with ⟨v,r⟩
    obtain ⟨no,f,o⟩ := h
    obtain ⟨bound,eq⟩ := ih o
    simp only [greedy,mass,edges,cut,Function.update_self,unaffected _ _ _ _ _ no,prior _ _ _ _ f]
    have := partition (greedy g).value r
    by_cases b : gain (greedy g).value false r ≤ gain (greedy g).value true r <;>
      simp [b] <;> omega

variable [Fintype V]

theorem random_row (v : V) (r : Row V) (h : ∀ e ∈ r, e.1 ≠ v) :
    2 * (∑ c : V → Bool, gain c (c v) r) =
      Fintype.card (V → Bool) * (r.map Prod.snd).sum := by
  let f := Freivalds.flip v
  have inv := Freivalds.flip_twice v
  let e : (V → Bool) ≃ (V → Bool) := ⟨f,f,inv,inv⟩
  let w (c : V → Bool) := gain c (c v) r
  have same := Fintype.sum_equiv e (fun c => w (e c)) w (fun _ => rfl)
  have pair (c : V → Bool) : w c + w (e c) = (r.map Prod.snd).sum := by
    have eq : e c = Function.update c v (!(c v)) := by
      funext i
      change Freivalds.flip v c i = _
      by_cases a : i = v <;> simp [Freivalds.flip,a]
    unfold w
    rw [eq, Function.update_self, unaffected _ _ _ _ _ h]
    cases c v
    · exact partition _ _
    · rw [add_comm]; exact partition _ _
  change 2 * (∑ c, w c) = _
  rw [two_mul]
  exact (congrArg (fun t => (∑ c, w c) + t) same.symm).trans (by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_const_nat fun c _ => pair c)

theorem expectation (g : Graph V) (h : ordered g) :
    2 * (∑ c : V → Bool, cut c g) = Fintype.card (V → Bool) * mass g := by
  induction g with
  | nil => simp [cut,mass]
  | cons x g ih =>
    rcases x with ⟨v,r⟩
    obtain ⟨no,_,o⟩ := h
    simp only [cut,mass,Finset.sum_add_distrib,mul_add,random_row v r no,ih o]

end AlgorithmAnalysis.MaxCut
