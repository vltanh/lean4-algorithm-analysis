module
public import AlgorithmAnalysis.Graphs.Tours.Check
public import AlgorithmAnalysis.Graphs.Matching.Augment
public import AlgorithmAnalysis.Graphs.Matching.Assignment
public import AlgorithmAnalysis.Graphs.Constraints.Clauses
public import AlgorithmAnalysis.Graphs.Traversal.Lowlink
public import AlgorithmAnalysis.Graphs.Paths.DAG
public import AlgorithmAnalysis.Graphs.Forests.Boruvka
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import AlgorithmAnalysis.Graphs.Flow.CutTree
public import Mathlib.Data.List.Permutation

@[expose] public section

/-! Total interfaces. The finite reference searches in this file are deliberately
separate from the fast candidates. They are expensive and are invoked only on
certificate failure. No time claim about a generator follows from this adapter. -/
namespace AlgorithmAnalysis.Total
open Search Bucket
variable {n m : ℕ}

inductive Decision {α : Type} (p : α → Prop)
  | yes (w : α) (proof : p w)
  | no (proof : ¬ ∃ w, p w)

def decideBy {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α)
    (complete : ∀ x, p x → x ∈ xs) : Decision p :=
  match e : xs.find? (fun x => decide (p x)) with
  | some x => .yes x (of_decide_eq_true (by have h := List.find?_some e; exact h))
  | none => .no (by
    rintro ⟨x,h⟩
    exact List.find?_eq_none.mp e x (complete x h) (decide_eq_true h))

def words {α : Type} (pool : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => pool.flatMap fun x => (words pool k).map (x :: ·)

theorem contains {α : Type} {pool : List α} (h : ∀ x, x ∈ pool) (f : Fin n → α) :
    List.ofFn f ∈ words pool n := by
  induction n with
  | zero => simp [words]
  | succ k ih =>
    rw [List.ofFn_succ,words]
    exact List.mem_flatMap.mpr ⟨_,h (f 0),List.mem_map.mpr ⟨_,ih _,rfl⟩⟩

def functions {α : Type} (pool : List α) (fallback : Fin n → α) :=
  (words pool n).map fun l i => l[i.val]?.getD (fallback i)
theorem all_functions {α : Type} {pool : List α} (h : ∀ x, x ∈ pool)
    (d f : Fin n → α) : f ∈ functions pool d := by
  apply List.mem_map.mpr
  exact ⟨_,contains h f,by funext i; simp⟩

def color (a : Row n) : Decision (Proper a) :=
  match bipartite a with
  | some (.inl z) => .yes _ z.property
  | some (.inr z) => .no (odd z.property)
  | none =>
    if ok : ∀ i, ¬ doubled a i then .yes _ (paint_proper ok)
    else .no (fun w => ok (proper_iff.mp w))

def clauses (f : Formula n) : Decision (Holds f) :=
  let a := implication f
  match twoSAT a opposite with
  | some (.inl z) => .yes _ (restrict_model z.property)
  | some (.inr z) => .no (fun h => (satisfiable_iff f).mp h z.val z.property)
  | none =>
    if ok : ∀ i, ¬ strong a i (opposite i) then
      .yes _ (restrict_model (valuation_model (dual_edges f) ok))
    else .no (fun h => ok ((satisfiable_iff f).mp h))

def sat (a : Row n) (inv : Fin n → Fin n) : Decision (Model a inv) :=
  match twoSAT a inv with
  | some (.inl z) => .yes _ z.property
  | some (.inr z) => .no (conflict z.property)
  | none =>
    if h : paired a inv then
      if ok : ∀ i, ¬ strong a i (inv i) then .yes _ (valuation_model h ok)
      else .no (fun w => ok ((model_iff h).mp w))
    else
      match clauses (encode a inv) with
      | .yes p hp => .yes p ((encode_iff a inv p).mp hp)
      | .no hp => .no (by rintro ⟨p,w⟩; exact hp ⟨p,(encode_iff a inv p).mpr w⟩)

def topo (a : Row n) : Decision (Topo a) :=
  match order a with
  | some z => .yes _ z.property
  | none =>
    if e : cycle a then .no (by rintro ⟨_,h⟩; exact h.acyclic e)
    else .yes _ ((sorted_iff a).mpr e)

def euler (g : EdgeArray n m) (s : Fin n) : Decision (Euler g s) :=
  match trail g s with
  | some z => .yes _ z.property
  | none => decideBy _ (List.finRange m).permutations (fun _ h => List.mem_permutations.mpr h.1)

def best {α : Type} (p : α → Prop) [DecidablePred p] (score : α → ℤ) :
    List α → α → α
  | [], b => b
  | x::l,b => best p score l (if p x ∧ score b ≤ score x then x else b)

theorem best_spec {α : Type} (p : α → Prop) [DecidablePred p] (score : α → ℤ)
    (l : List α) (b : α) (hb : p b) :
    let a := best p score l b
    p a ∧ score b ≤ score a ∧ ∀ x ∈ l, p x → score x ≤ score a := by
  induction l generalizing b with
  | nil => simp [best,hb]
  | cons x l ih =>
    simp only [best]
    split
    next e =>
      obtain ⟨h,t,q⟩ := ih x e.1
      refine ⟨h,e.2.trans t,?_⟩
      intro y hy u
      rcases List.mem_cons.mp hy with rfl|v
      · exact t
      · exact q y v u
    next e =>
      obtain ⟨h,t,q⟩ := ih b hb
      refine ⟨h,t,?_⟩
      intro y hy u
      rcases List.mem_cons.mp hy with rfl|v
      · exact (le_of_not_ge (fun r => e ⟨u,r⟩)).trans t
      · exact q y v u

def assignment (c : Assignment.Cost n) :
    {a : Assignment.Answer n // Assignment.Optimal c a} :=
  match Assignment.solve c with
  | some a => a
  | none =>
    let l := functions (List.finRange n) id
    let score := fun r => -(Assignment.total c r)
    let p := fun r : Fin n → Fin n => ∀ i j, r i = r j → i = j
    let out := best p score l id
    have h := best_spec p score l id (by exact fun _ _ e => e)
    ⟨⟨out,fun _ => 0,fun _ => 0⟩,h.1,fun r hr =>
      neg_le_neg_iff.mp (h.2.2 r (all_functions List.mem_finRange _ r) hr)⟩

def matching (g : Matching.Graph n) (r : Matching.Result n) :
    {e : Matching.Edges n // Matching.Optimal g e} :=
  match Matching.solve g r with
  | some a => a
  | none =>
    let pool := (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => g i j).map fun j => (i,j)
    let p := Matching.Valid g
    letI : DecidablePred p := fun x => by unfold p Matching.Valid; infer_instance
    let f := fun e : Matching.Edges n => (e.card : ℤ)
    let xs := pool.sublists.map List.toFinset
    have h := best_spec p f xs ∅ (by simp [p,Matching.Valid])
    ⟨best p f xs ∅,h.1,by
      intro a v
      have e : a ∈ xs := by
        apply List.mem_map.mpr
        refine ⟨pool.filter (fun i => decide (i ∈ a)),List.mem_sublists.mpr List.filter_sublist,?_⟩
        ext ⟨i,j⟩
        simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
        intro z
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
          ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,v.1 _ z⟩,rfl⟩⟩
      exact Int.ofNat_le.mp (h.2.2 _ e v)⟩

def blossom (g : Matching.Graph n) := matching g (Matching.blossom g)
def hopcroftKarp (g : Matching.Graph n) (side : Fin n → Bool) :=
  matching g (Matching.hopcroftKarp g side)

def bellmanFord (g : Closure.Input n) (s : Fin n) :=
  Closure.signedRow g s
def dag (g : Closure.Input n) (s : Fin n) := Closure.certify g (Closure.dag g s) s
def johnson (g : Closure.Input n) := Closure.apsp g
def tarjan (a : Row n) := checkedSCC a (Search.tarjan a)
def kosaraju (a : Row n) := checkedSCC a (Search.kosaraju a)
def components (g : EdgeArray n m) :=
  let a := Lowlink.full g
  checkedSCC a (Search.components a)

def pairCut (c : Flow.Mat n) (a : Flow.Tree n) (b : List (Flow.Bond c))
    (s t : Fin n) (h : ∀ i j, 0 ≤ c i j) (st : s ≠ t) :
    {r // Flow.MinSide c s t r} :=
  match Flow.certified c a b s t with
  | some r => r
  | none =>
    let r := Flow.shortestFlow c s t
    have p := (Flow.edmonds_karp h st).1
    ⟨(Flow.cut c r.1.side,r.1.side),p.2.1,rfl,p.2.2.2.2⟩
end AlgorithmAnalysis.Total
