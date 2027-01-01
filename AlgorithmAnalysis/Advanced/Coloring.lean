module
public import AlgorithmAnalysis.Advanced.Clauses
public import Mathlib.Tactic.FinCases

/-! A graph for three-literal satisfiability. The edge list contains
three base edges, three per variable and ten per clause. -/

@[expose] public section
namespace AlgorithmAnalysis.ClauseGraph
open Clauses
variable {n m : ℕ}

abbrev Node (n m : ℕ) := Color ⊕ (Fin n × Bool) ⊕ (Fin m × Fin 5)
abbrev Edges (n m : ℕ) := List (Node n m × Node n m)
def base (i : Color) : Node n m := .inl i
def lit (x : Fin n × Bool) : Node n m := .inr (.inl x)
def aux (i : Fin m) (j : Fin 5) : Node n m := .inr (.inr (i,j))

def triangle (a b c : Node n m) : Edges n m := [(a,b),(a,c),(b,c)]
def wire (x y z a b : Node n m) : Edges n m := [(a,x),(b,y),(a,b),(a,z),(b,z)]

variable (f : Vertex m → Fin n × Bool)
def row (i : Fin m) :=
  wire (lit (f (i,0))) (lit (f (i,1))) (aux i 0) (aux i 1) (aux i 2) ++
  wire (aux i 0) (lit (f (i,2))) (base 1) (aux i 3) (aux i 4)

def graph : Edges n m := triangle (base 0) (base 1) (base 2) ++
  (List.finRange n).flatMap (fun i => triangle (lit (i,false)) (lit (i,true)) (base 2)) ++
  (List.finRange m).flatMap (row f)

def proper (c : Node n m → Color) (l : Edges n m) := ∀ e ∈ l, c e.1 ≠ c e.2

theorem size : Fintype.card (Node n m) = 3 + 2*n + 5*m ∧
    (graph f).length = 3 + 3*n + 10*m := by
  constructor
  · simp [Node, Color]; omega
  · have len {α β : Type} (l : List α) (a : α → List β) (k : ℕ)
        (h : ∀ i, (a i).length = k) : (l.flatMap a).length = k*l.length := by
      induction l with
      | nil => simp
      | cons i xs ih => simp [h,ih,Nat.mul_succ,add_comm]
    unfold graph
    rw [List.length_append,List.length_append,len _ _ 3 (fun _ => rfl),
      len _ _ 10 (fun _ => rfl)]
    simp [triangle]

theorem graph_iff (c : Node n m → Color) :
    proper c (graph f) ↔
      (c (base 0) ≠ c (base 1) ∧ c (base 0) ≠ c (base 2) ∧ c (base 1) ≠ c (base 2)) ∧
      (∀ i, c (lit (i,false)) ≠ c (lit (i,true)) ∧
        c (lit (i,false)) ≠ c (base 2) ∧ c (lit (i,true)) ≠ c (base 2)) ∧
      (∀ i, proper c (row f i)) := by
  simp only [proper, graph, List.forall_mem_append, List.forall_mem_flatMap,
    triangle, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, List.mem_finRange, and_assoc]

theorem normalize {c : Node n m → Color} (h : proper c (graph f)) :
    ∃ d, proper d (graph f) ∧ ∀ i, d (base i) = i := by
  let g := fun i => c (base i)
  obtain ⟨⟨a,b,e⟩,_⟩ := (graph_iff f c).mp h
  have inj : Function.Injective g := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [g] at eq ⊢ <;> grind
  let p := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨fun v => p.symm (c v),fun v hv eq => h v hv (p.symm.injective eq),
    fun i => p.symm_apply_apply i⟩

theorem colors : ∀ x y : Color, x ≠ y → x ≠ 2 → y ≠ 2 →
    ∃ a : Bool, ∀ b : Bool, (if b then y else x) = color (decide (a = b)) := by
  decide

theorem sound (c : Node n m → Color) (h : proper c (graph f)) : Sat f := by
  obtain ⟨d,ok,fix⟩ := normalize f h
  obtain ⟨_,pairs,clauses⟩ := (graph_iff f d).mp ok
  simp only [fix] at pairs
  choose a ha using fun i => colors _ _ (pairs i).1 (pairs i).2.1 (pairs i).2.2
  have eq (p : Fin n × Bool) : color (decide (a p.1 = p.2)) = d (lit p) := by
    rcases p with ⟨i,b⟩
    cases b <;> exact (ha i _).symm
  apply (color_reduction f).mp
  refine ⟨a,?_⟩
  intro i
  dsimp only
  rw [eq,eq,eq]
  have z := clauses i
  simp only [proper,row,wire,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,forall_const,and_true,fix] at z
  exact ⟨d (aux i 0),⟨d (aux i 1),d (aux i 2),z.1⟩,⟨d (aux i 3),d (aux i 4),z.2⟩⟩

theorem complete (h : Sat f) : ∃ c, proper c (graph f) := by
  obtain ⟨a,p⟩ := (color_reduction f).mpr h
  choose z hz using p
  choose u v huv using fun i => (hz i).1
  choose x y hxy using fun i => (hz i).2
  let val := fun l : Fin n × Bool => color (decide (a l.1 = l.2))
  let values (i : Fin m) (j : Fin 5) :=
    if j = 0 then z i else if j = 1 then u i else if j = 2 then v i
    else if j = 3 then x i else y i
  let c : Node n m → Color := Sum.elim id (Sum.elim val fun e => values e.1 e.2)
  refine ⟨c,(graph_iff f c).mpr ⟨by change (0 : Color) ≠ 1 ∧ (0 : Color) ≠ 2 ∧ (1 : Color) ≠ 2; decide,?_,?_⟩⟩
  · intro i
    change val (i,false) ≠ val (i,true) ∧ val (i,false) ≠ 2 ∧ val (i,true) ≠ 2
    cases e : a i <;> simp [val,color,e]
  · intro i
    have l := huv i
    have r := hxy i
    unfold proper row
    rw [List.forall_mem_append]
    simp [wire,c,lit,aux,base,values,val] at l r ⊢
    exact ⟨l,r⟩

end AlgorithmAnalysis.ClauseGraph
