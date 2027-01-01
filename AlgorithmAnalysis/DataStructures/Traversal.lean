module
public import AlgorithmAnalysis.DataStructures.SearchTree

/-!
# Traversing binary trees

All orders use `SearchTree.Tree` without a search-order assumption.
Depth-first traversal builds the output by consing onto a supplied tail.
Breadth-first traversal consumes one frontier at a time. Each occupied
node incurs a visit. Empty subtrees and output allocation are free.
-/

@[expose] public section
namespace AlgorithmAnalysis.Traversal
open SearchTree Measured
variable {α : Type}

inductive Order where | pre | inside | post
  deriving Repr

def Order.join (x : α) (l r : List α) : Order → List α
  | .pre => x :: (l ++ r)
  | .inside => l ++ (x :: r)
  | .post => l ++ (r ++ [x])

def listing (o : Order) : Tree α → List α
  | .empty => []
  | .node l x r => o.join x (listing o l) (listing o r)

theorem listing_perm (o : Order) (t : Tree α) : (listing o t).Perm (values t) := by
  induction t with
  | empty => exact .refl _
  | node l x r hl hr =>
    cases o with
    | pre => exact ((hl.append hr).cons x).trans List.perm_middle.symm
    | inside => exact hl.append (hr.cons x)
    | post => exact hl.append ((hr.append_right [x]).trans List.perm_append_comm)

def walk (o : Order) : Tree α → Measured Visit (List α → List α)
  | .empty => Measured.pure id
  | .node l x r =>
    (walk o l).bind fun a => (walk o r).bind fun b =>
      tick Visit (match o with
        | .pre => fun tail => x :: a (b tail)
        | .inside => fun tail => a (x :: b tail)
        | .post => fun tail => a (b (x :: tail)))

theorem walk_spec (o : Order) (t : Tree α) :
    (∀ tail, (walk o t).value tail = listing o t ++ tail) ∧
    (walk o t).cost = (values t).length := by
  induction t with
  | empty => exact ⟨fun _ => rfl,rfl⟩
  | node l x r hl hr =>
    refine ⟨?_,?_⟩
    · intro tail
      cases o <;> simp [walk, Measured.bind, tick, hl.1, hr.1, listing, Order.join]
    · simp [walk, Measured.bind, tick, hl.2, hr.2, values]

def visit (o : Order) (t : Tree α) := (walk o t).map (fun f => f [])
def preorder (t : Tree α) := visit .pre t
def inorder (t : Tree α) := visit .inside t
def postorder (t : Tree α) := visit .post t

theorem visit_spec (o : Order) (t : Tree α) :
    (visit o t).value = listing o t ∧ (visit o t).value.Perm (values t) ∧
    (visit o t).cost = (values t).length := by
  obtain ⟨v,c⟩ := walk_spec o t
  simp [visit, Measured.map, v, c, listing_perm]

theorem inorder_spec (t : Tree α) :
    (inorder t).value = values t ∧ (inorder t).cost = (values t).length := by
  have eq : listing .inside t = values t := by
    induction t <;> simp_all [listing, Order.join, values]
  exact ⟨(visit_spec .inside t).1.trans eq, (visit_spec .inside t).2.2⟩

/-- The independent depth-indexed specification reads left to right. -/
def row : Tree α → ℕ → List α
  | .empty, _ => []
  | .node _ x _, 0 => [x]
  | .node l _ r, k+1 => row l k ++ row r k

def split : List (Tree α) → Measured Visit (List α × List (Tree α))
  | [] => Measured.pure ([],[])
  | .empty :: ts => split ts
  | .node l x r :: ts => (split ts).bind fun (keys,children) =>
    tick Visit (x :: keys, l :: r :: children)

theorem split_spec (ts : List (Tree α)) :
    let u := split ts
    u.cost = u.value.1.length ∧
    (u.value.1 ++ u.value.2.flatMap values).Perm (ts.flatMap values) ∧
    (u.value.1 = [] → u.value.2 = []) ∧
    u.value.1 = ts.flatMap (row · 0) ∧
    ∀ k, u.value.2.flatMap (row · k) = ts.flatMap (row · (k+1)) := by
  induction ts with
  | nil => exact ⟨rfl, .refl _, fun _ => rfl, rfl, fun _ => rfl⟩
  | cons t ts ih =>
    cases t with
    | empty => simpa [split, values, row] using ih
    | node l x r =>
      obtain ⟨c,p,_,first,next⟩ := ih
      simp only [split, Measured.bind, tick, List.flatMap_cons, List.cons_append,
        values, row, List.nil_append]
      refine ⟨by simp [c], ?_, by simp, by rw [first], ?_⟩
      · rw [List.append_assoc, List.cons_append]
        apply List.Perm.trans _ List.perm_middle.symm
        apply List.Perm.cons
        exact (List.perm_append_comm_assoc _ _ _).trans ((List.perm_append_comm_assoc _ _ _).trans
          (p.append_left (values r)) |>.append_left (values l))
      · intro k
        rw [next,List.append_assoc]

private theorem fewer (ts : List (Tree α)) (h : ¬ (split ts).value.1.isEmpty) :
    ((split ts).value.2.flatMap values).length < (ts.flatMap values).length := by
  have len := (split_spec ts).2.1.length_eq
  rw [List.length_append] at len
  have pos : (split ts).value.1.length ≠ 0 := fun e => h (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp e))
  omega

def layers (ts : List (Tree α)) : Measured Visit (List (List α)) :=
  let u := split ts
  if _h : u.value.1.isEmpty then Measured.pure []
  else
    let rest := layers u.value.2
    ⟨u.value.1 :: rest.value, u.cost + rest.cost⟩
termination_by (ts.flatMap values).length
decreasing_by exact fewer _ (by assumption)

theorem layers_spec (ts : List (Tree α)) :
    (∀ k, (layers ts).value[k]?.getD [] = ts.flatMap (row · k)) ∧
    (layers ts).value.flatten.Perm (ts.flatMap values) ∧
    (layers ts).cost = (ts.flatMap values).length := by
  rw [layers]
  dsimp only
  obtain ⟨c,p,empty,first,next⟩ := split_spec ts
  split
  next h =>
    have z := List.isEmpty_iff.mp h
    have t := empty z
    refine ⟨?_,?_,?_⟩
    · intro k
      cases k with
      | zero => rw [← first, z]; simp [Measured.pure]
      | succ k => rw [← next k, t]; simp [Measured.pure]
    · simpa [Measured.pure, z,t] using p
    · have len := p.length_eq
      simpa [Measured.pure, z,t] using len
  next h =>
    obtain ⟨rows,perm,cost⟩ := layers_spec (split ts).value.2
    refine ⟨?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero => exact first
      | succ k => exact (rows k).trans (next k)
    · exact (perm.append_left _).trans p
    · simpa only [c,cost,List.length_append] using p.length_eq
termination_by (ts.flatMap values).length
decreasing_by exact fewer _ (by assumption)

def levelOrder (t : Tree α) := layers [t]

theorem levelOrder_spec (t : Tree α) :
    (∀ k, (levelOrder t).value[k]?.getD [] = row t k) ∧
    (levelOrder t).value.flatten.Perm (values t) ∧
    (levelOrder t).cost = (values t).length := by
  simpa [levelOrder] using layers_spec [t]

end AlgorithmAnalysis.Traversal
