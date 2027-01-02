module
public import AlgorithmAnalysis.Graphs.Paths.Closure

/-! One special arc between ordinary walks. The scan can use any
certified forward and backward distances. The concrete wrapper uses a
signed all-pairs table and handles negative cycles and unreachable pairs. -/
@[expose] public section
namespace AlgorithmAnalysis.Discount
open Closure Closure.Cost Measured
variable {n : ℕ}

structure Offer (n : ℕ) where
  src : Fin n
  dst : Fin n
  price : ℤ
  deriving Repr
inductive Work | pivot | candidate

def quote (f b : Fin n → Cost) (e : Offer n) :=
  add (add (f e.src) (val e.price)) (b e.dst)

def scan (f b : Fin n → Cost) : List (Offer n) → Measured Work Cost
  | [] => .pure inf
  | e::es => (tick Work (quote f b e)).bind fun v => (scan f b es).map (better v)

theorem scan_spec (f b : Fin n → Cost) (es : List (Offer n)) (z : ℤ) :
    (scan f b es).cost = es.length ∧
    (le (scan f b es).value z ↔ ∃ e ∈ es, le (quote f b e) z) := by
  induction es with
  | nil => simp [scan,Measured.pure,le]
  | cons e es ih =>
    simp [scan,Measured.bind,Measured.map,tick,better_iff,ih.1,ih.2,Nat.add_comm]

def Trip (g : Input n) (s t : Fin n) (e : Offer n) (z : ℤ) :=
  ∃ i j, Walk g s e.src i ∧ Walk g e.dst t j ∧ i + e.price + j ≤ z

theorem quote_iff (g : Input n) (s t : Fin n) (f b : Fin n → Cost)
    (hf : ∀ v z, le (f v) z ↔ ∃ i ≤ z, Walk g s v i)
    (hb : ∀ v z, le (b v) z ↔ ∃ i ≤ z, Walk g v t i)
    (e : Offer n) (z : ℤ) :
    le (quote f b e) z ↔ Trip g s t e z := by
  simp only [quote,add_iff,hf,hb,Trip,show ∀ x y, le (val x) y ↔ x ≤ y from fun _ _ => Iff.rfl]
  constructor
  · rintro ⟨i,j,⟨x,y,⟨a,ax,w⟩,yp,xy⟩,⟨b,bj,v⟩,ij⟩
    exact ⟨a,b,w,v,by omega⟩
  · rintro ⟨i,j,a,b,e⟩
    exact ⟨_,j,⟨i,_,⟨i,le_rfl,a⟩,le_rfl,le_rfl⟩,⟨j,le_rfl,b⟩,e⟩

def solve (g : Input n) (s t : Fin n) (es : List (Offer n)) :=
  ((measuredFloyd g).reprice Work 1).bind fun d => scan (d s) (fun i => d i t) es

theorem solve_spec (g : Input n) (s t : Fin n) (es : List (Offer n)) (z : ℤ) :
    (solve g s t es).cost = n^3 + es.length ∧
    (le (solve g s t es).value z ↔ ∃ e ∈ es, Trip g s t e z) := by
  obtain ⟨c,v⟩ := scan_spec (floyd g s) (fun i => floyd g i t) es z
  have e := quote_iff g s t (floyd g s) (fun i => floyd g i t)
    (verified g s) (fun i => verified g i t)
  simp [solve,measuredFloyd_exact,Measured.reprice,Measured.bind,c,v,e]

abbrev Arc (n : ℕ) := Fin n × Fin n × ℤ
def half (a : Arc n) : Offer n := ⟨a.1,a.2.1,a.2.2/2⟩

/-- Exactly one listed arc is taken at floor half-price. -/
def ticket (g : Input n) (s t : Fin n) (arcs : List (Arc n)) :=
  solve g s t (arcs.map half)

theorem ticket_spec (g : Input n) (s t : Fin n) (arcs : List (Arc n))
    (ok : ∀ u v w, (u,v,w) ∈ arcs ↔ g u v = some w) (z : ℤ) :
    (ticket g s t arcs).cost = n^3 + arcs.length ∧
    (le (ticket g s t arcs).value z ↔ ∃ u v w i j, g u v = some w ∧
      Walk g s u i ∧ Walk g v t j ∧ i+w/2+j ≤ z) := by
  obtain ⟨c,p⟩ := solve_spec g s t (arcs.map half) z
  refine ⟨by simpa [ticket] using c,?_⟩
  unfold ticket
  rw [p]
  constructor
  · rintro ⟨e,h,q⟩
    obtain ⟨⟨u,v,w⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,j,a,b,d⟩ := q
    exact ⟨u,v,w,i,j,(ok _ _ _).mp m,a,b,d⟩
  · rintro ⟨u,v,w,i,j,m,a,b,d⟩
    exact ⟨_,List.mem_map.mpr ⟨(u,v,w),(ok _ _ _).mpr m,rfl⟩,i,j,a,b,d⟩

end AlgorithmAnalysis.Discount
