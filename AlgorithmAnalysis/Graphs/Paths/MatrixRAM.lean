module
public import AlgorithmAnalysis.Graphs.Paths.Closure
public import Mathlib.Tactic.Ring

@[expose] public section
/-! A typed two-page matrix RAM. This is a distinct cost model from
AlgorithmAnalysis.RAM.Program. Addresses use two indices and words are tagged integers.
The instruction set has no path, comparison of whole rows or graph operation. -/
namespace AlgorithmAnalysis.MatrixRAM
open Closure Closure.Cost
variable {n : ℕ}
abbrev Reg := Fin 4
abbrev Bank := Vector Cost 4
inductive Index | i | j | k
inductive Op
  | input (r : Reg)
  | unit (r : Reg)
  | get (r : Reg) (x y : Index)
  | star (r : Reg)
  | plus (dst a b : Reg)
  | min (dst a b : Reg)
open Op Index
def index (x y p : Fin n) : Index → Fin n
  | i => x | j => y | k => p
def exec (g : Input n) (d : Table n) (x y p : Fin n) (b : Bank) : Op → Bank
  | input r => b.set r ((g x y).elim inf val) r.isLt
  | unit r => b.set r (if x = y then val 0 else inf) r.isLt
  | .get r s t => b.set r ((d.get (index x y p s)).get (index x y p t)) r.isLt
  | .star r => b.set r (if discount (b[r]'r.isLt) then neg else val 0) r.isLt
  | .plus r a z => b.set r (add (b[a]'a.isLt) (b[z]'z.isLt)) r.isLt
  | .min r a z => b.set r (better (b[a]'a.isLt) (b[z]'z.isLt)) r.isLt

def start : List Op := [input 0,unit 1,.min 0 1 0]
def code : List Op := [get 0 i j,get 1 i k,get 2 k k,get 3 k j,star 2,plus 1 1 2,
                        plus 1 1 3,.min 0 0 1]
def eval (g : Input n) (d : Table n) (p : Option (Fin n)) (b : Bank) (x y : Fin n) :=
  let ops := if p.isSome then code else start
  (ops.foldl (exec g d x y (p.getD x)) b)[0]'(by decide)

/-- One store, with two additional events for the column guard and increment.
A for-loop wrapper charges its initialization and final guard separately. -/
abbrev Page (n : ℕ) := Table n × ℕ
def write (d : Table n) (x y : Fin n) (v : Cost) := d.set x ((d[x]'x.isLt).set y v y.isLt) x.isLt
def sweep (v : Matrix n) (len : ℕ) (a : Page n) (x : Fin n) : Page n :=
  let r := (List.finRange n).foldl (fun (u : Page n) y =>
    (write u.1 x y (v x y),u.2+len+3)) a
  (r.1,r.2+4)
def fill (v : Matrix n) (len : ℕ) (a : Page n) : Page n :=
  let r := (List.finRange n).foldl (sweep v len) a
  (r.1,r.2+2)

theorem store (d : Table n) (x y r s : Fin n) (v : Cost) :
    read (write d x y v) r s = if r = x ∧ s = y then v else read d r s := by
  by_cases h : r = x
  · subst r
    simp [Closure.read,write,Vector.getElem_set,Fin.ext_iff,eq_comm]
  · simp [Closure.read,write,Vector.getElem_set,Fin.ext_iff] at h ⊢
    simp [Ne.symm h,h]

theorem sweep_spec (v : Matrix n) (len : ℕ) (a : Page n) (x : Fin n) :
    let u := sweep v len a x
    (∀ r s, read u.1 r s = if r = x then v r s else read a.1 r s) ∧
    u.2 = a.2+n*(len+3)+4 := by
  let put := fun (u : Page n) (y : Fin n) => (write u.1 x y (v x y),u.2+len+3)
  have aux (l : List (Fin n)) (b : Page n) :
      let u := l.foldl put b
      (∀ r s, read u.1 r s = if r = x ∧ s ∈ l then v r s else read b.1 r s) ∧
      u.2 = b.2+l.length*(len+3) := by
    induction l generalizing b with
    | nil => simp
    | cons y l ih =>
      obtain ⟨q,t⟩ := ih (put b y)
      refine ⟨?_,?_⟩
      · intro r s
        rw [List.foldl_cons,q]
        simp only [put,store,List.mem_cons]
        split_ifs <;> simp_all
      · simp only [List.foldl_cons,t,List.length_cons,Nat.add_mul,one_mul,put]
        omega
  obtain ⟨u,e⟩ := aux (List.finRange n) a
  simp only [List.mem_finRange,and_true,List.length_finRange] at u e
  exact ⟨u,congrArg (·+4) e⟩

theorem filled (v : Matrix n) (len : ℕ) (a : Page n) :
    read (fill v len a).1 = v ∧ (fill v len a).2 = a.2+n*(n*(len+3)+4)+2 := by
  have aux (l : List (Fin n)) (b : Page n) :
      let u := l.foldl (sweep v len) b
      (∀ r s, read u.1 r s = if r ∈ l then v r s else read b.1 r s) ∧
      u.2 = b.2+l.length*(n*(len+3)+4) := by
    induction l generalizing b with
    | nil => simp
    | cons x l ih =>
      obtain ⟨q,t⟩ := ih (sweep v len b x)
      obtain ⟨f,g⟩ := sweep_spec v len b x
      refine ⟨?_,?_⟩
      · intro r s
        simp only [List.foldl_cons,q,f,List.mem_cons]
        split_ifs <;> simp_all
      · simp only [List.foldl_cons,t,g,List.length_cons,Nat.add_mul,one_mul]
        omega
  obtain ⟨u,e⟩ := aux (List.finRange n) a
  simp only [List.mem_finRange,ite_true,List.length_finRange] at u e
  exact ⟨funext fun r => funext (u r),congrArg (·+2) e⟩

structure State (n : ℕ) where
  src : Table n
  dst : Table n
  ticks : ℕ
def pass (g : Input n) (b : Bank) (a : State n) (p : Fin n) : State n :=
  let r := fill (eval g a.src (some p) b) code.length (a.dst,a.ticks)
  ⟨r.1,a.src,r.2+3⟩
def program (g : Input n) (b : Bank) (u v : Table n) : Page n :=
  let w := fill (eval g v none b) start.length (u,0)
  let r := (List.finRange n).foldl (pass g b) ⟨w.1,v,w.2⟩
  (r.src,r.ticks+2)

theorem initial (g : Input n) (v : Table n) (b : Bank) :
    eval g v none b = init g := by
  funext x y
  simp [eval,start,exec,init]
theorem kernel (g : Input n) (v : Table n) (b : Bank) (p : Fin n) :
    eval g v (some p) b = step (read v) p := by
  funext x y
  simp [eval,code,exec,step,index,via,Closure.read]
  rfl

def time (n : ℕ) := 11*n^3 + 10*n^2 + 9*n + 4
theorem run (g : Input n) (b : Bank) (u v : Table n) :
    read (program g b u v).1 = floyd g ∧ (program g b u v).2 = time n := by
  have aux (l : List (Fin n)) (a : State n) :
      let z := l.foldl (pass g b) a
      read z.src = l.foldl step (read a.src) ∧
      z.ticks = a.ticks + l.length*(n*(n*(code.length+3)+4)+5) := by
    induction l generalizing a with
    | nil => simp
    | cons p l ih =>
      obtain ⟨q,t⟩ := ih (pass g b a p)
      obtain ⟨f,r⟩ := filled (eval g a.src (some p) b) code.length (a.dst,a.ticks)
      constructor
      · exact q.trans (by simp only [pass,f,List.foldl_cons]; rw [kernel])
      · refine t.trans ?_
        simp only [pass,r,List.length_cons,Nat.add_mul,one_mul]
        omega
  obtain ⟨q,t⟩ := aux (List.finRange n)
    ⟨(fill (eval g v none b) start.length (u,0)).1,v,(fill (eval g v none b) start.length (u,0)).2⟩
  obtain ⟨e,r⟩ := filled (eval g v none b) start.length (u,0)
  constructor
  · rw [table_eq]
    exact q.trans (by rw [e,initial])
  · have z := congrArg (· + 2) t
    refine z.trans ?_
    simp only [List.length_finRange,r]
    simp [time,start,code]
    ring

theorem verified (g : Input n) (b : Bank) (u v : Table n) :
    (program g b u v).2 = time n ∧ ∀ x y z,
      le (read (program g b u v).1 x y) z ↔ ∃ w ≤ z, Walk g x y w := by
  rw [(run g b u v).1,(run g b u v).2]
  exact ⟨rfl,Closure.verified g⟩
end AlgorithmAnalysis.MatrixRAM
