module
public import AlgorithmAnalysis.DataStructures.Reroot

/-!
# Ordered products for every root of a tree

The cyclic order at a vertex lists its children, then its parent. An
outgoing message combines all other incoming messages starting just
after its destination. The two directed messages on an edge may use
different functions. No commutation, inverse or division is needed.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot.Product
open Forest Measured
variable {α β : Type} [Monoid α]
variable (send : ℕ → ℕ → α → α) (answer : ℕ → α → β)

/-- The direct product of messages from a list of children. -/
def incoming : Forest → ℕ → ℕ → α
  | nil,_,_ => 1
  | cons l r,p,i => send i p (incoming l i (i+1)) * incoming r p (i+1+size l)

/-- Direct evaluation at a chosen root by following its address. `u` is
the message from the parent's parent, `a` the preceding siblings. -/
def atPath : Forest → ℕ → ℕ → α → α → Path → β
  | nil,p,_,u,a,_ => answer p (a*u)
  | cons l r,p,i,u,a,[] => answer p (a * incoming send (cons l r) p i * u)
  | cons l r,p,i,u,a,false::q =>
    let m := send p i (incoming send r p (i+1+size l) * u * a)
    atPath l i (i+1) m 1 q
  | cons l r,p,i,u,a,true::q =>
    let b := a * send i p (incoming send l i (i+1))
    atPath r p (i+1+size l) u b q

inductive Table (α : Type)
  | nil
  | cons (id : ℕ) (msg prod : α) (kids rest : Table α)

def aggregate : Table α → α
  | .nil => 1
  | .cons _ _ v _ _ => v

def table : Forest → ℕ → ℕ → Table α
  | nil,_,_ => .nil
  | cons l r,p,i => .cons i (send i p (incoming send l i (i+1)))
    (incoming send (cons l r) p i) (table l i (i+1)) (table r p (i+1+size l))

theorem aggregate_table (t : Forest) (p i : ℕ) :
    aggregate (table send t p i) = incoming send t p i := by
  cases t <;> rfl

inductive Step | send | product | output

def prepare : Forest → ℕ → ℕ → Measured Step (ℕ × Table α)
  | nil,_,i => .pure (i,.nil)
  | cons l r,p,i =>
    (prepare l i (i+1)).bind fun x => (prepare r p x.1).bind fun y =>
    (tick Step (send i p (aggregate x.2))).bind fun m =>
    tick Step (y.1,.cons i m (m * aggregate y.2) x.2 y.2)

theorem prepare_spec (t : Forest) (p i : ℕ) :
    prepare send t p i = ⟨(i+size t,table send t p i), 2*size t⟩ := by
  induction t generalizing p i with
  | nil => simp [prepare,Measured.pure,size,table]
  | cons l r hl hr =>
    simp only [prepare,hl,hr,Measured.bind,tick,aggregate_table,table,incoming,size]
    congr 2 <;> omega

def collect : Table α → ℕ → α → α → List β → Measured Step (List β)
  | .nil,_,_,_,out => .pure out
  | .cons i msg _ l r,p,u,a,out =>
    (tick Step (aggregate r * u)).bind fun b =>
    (tick Step (b * a)).bind fun c =>
    (tick Step (send p i c)).bind fun m =>
    (tick Step (a * msg)).bind fun d =>
    (collect r p u d out).bind fun rest =>
    (collect l i m 1 rest).bind fun kids =>
    (tick Step (aggregate l * m)).bind fun z =>
    tick Step (answer i z :: kids)

theorem at_root (t : Forest) (p i : ℕ) (u : α) :
    atPath send answer t p i u 1 [] = answer p (incoming send t p i * u) := by
  cases t <;> simp [atPath,incoming]

theorem collect_spec (t : Forest) (p i : ℕ) (u a : α) (out : List β) :
    collect send answer (table send t p i) p u a out =
      ⟨(paths t).map (atPath send answer t p i u a) ++ out,6*size t⟩ := by
  induction t generalizing p i u a out with
  | nil => simp [collect,table,paths,size,Measured.pure]
  | cons l r hl hr =>
    simp only [table,collect,Measured.bind,tick,aggregate_table,hr,hl,size,paths,List.map_cons,
      List.map_append,List.map_map,Function.comp_def,List.cons_append,List.append_assoc]
    rw [atPath,at_root]
    simp only [atPath]
    congr 1
    omega

def solve (t : Forest) := (prepare send t 0 1).bind fun z =>
  (collect send answer z.2 0 1 1 []).bind fun ys => tick Step (answer 0 (aggregate z.2) :: ys)

theorem solve_spec (t : Forest) :
    solve send answer t =
      ⟨([]::paths t).map (atPath send answer t 0 1 1 1),8*size t+1⟩ := by
  simp only [solve,prepare_spec,collect_spec,Measured.bind,tick,aggregate_table,
    List.map_cons,at_root,List.append_nil,mul_one]
  congr 1
  omega

end AlgorithmAnalysis.Reroot.Product
