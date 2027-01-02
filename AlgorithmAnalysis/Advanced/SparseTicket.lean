module
public import AlgorithmAnalysis.Advanced.SparseDijkstra
public import AlgorithmAnalysis.Graphs.Paths.Discount

/-!
# One half-price edge on sparse directed graphs

Run a nonnegative Dijkstra queue from the source and another from the
destination on reversed arcs. Each occurrence is a possible ticket,
including parallel edges. A finite threshold describes reachability
without an upper sentinel for the distance.
-/
@[expose] public section
namespace AlgorithmAnalysis.SparseTicket
open Measured WalkQueue Closure.Cost
variable {n : ℕ}
abbrev Edges (n : ℕ) := List (Arc (Fin n))

def fare : Option ℕ → Closure.Cost
  | some d => val d
  | none => inf

theorem fare_spec {V : Type} [LinearOrder V] [Fintype V] (es : List (Arc V))
    (s v : V) (z : ℤ) :
    Closure.le (fare ((dijkstra es s).value v)) z ↔
      ∃ d, Walk (rows es) s v d ∧ (d : ℤ) ≤ z := by
  obtain ⟨_,h⟩ := solve_spec (rows es) s 1
  constructor
  · intro l
    cases e : (dijkstra es s).value v with
    | none => simp [e,fare,Closure.le] at l
    | some d =>
      rw [e] at l
      exact ⟨d,(((dijkstra_spec es s).2 _ _).mp e).1,l⟩
  · rintro ⟨d,w,b⟩
    obtain ⟨a,m,rfl,le⟩ := h.reaches w
    have e := ((dijkstra_spec es s).2 (dst a) (price a)).mpr
      ⟨h.paths _ m,fun _ => h.minimum m⟩
    rw [e,fare,Closure.le]
    omega

def discount (e : Arc (Fin n)) : Discount.Offer n := ⟨e.1,e.2.1,↑(e.2.2 / 2)⟩

def offers (es : Edges n) (s t : Fin n) :=
  ((dijkstra es s).reprice Discount.Work 1).bind fun f =>
  ((dijkstra (rev es) t).reprice Discount.Work 1).bind fun b =>
    Discount.scan (fare ∘ f) (fare ∘ b) (es.map discount)

def Ticketed (es : Edges n) (s t : Fin n) (d : ℕ) :=
  ∃ u v w i j, (u,v,w) ∈ es ∧ Walk (rows es) s u i ∧
    Walk (rows es) v t j ∧ i+w/2+j=d

theorem offers_spec (es : Edges n) (s t : Fin n) (z : ℤ) :
    let q := offers es s t
    q.cost ≤ 2*bound 1 es.length + es.length ∧
    (Closure.le q.value z ↔ ∃ d, Ticketed es s t d ∧ (d : ℤ) ≤ z) := by
  obtain ⟨c,l⟩ := Discount.scan_spec (fare ∘ (dijkstra es s).value)
    (fare ∘ (dijkstra (rev es) t).value) (es.map discount) z
  have a := (dijkstra_spec es s).1
  have b := (dijkstra_spec (rev es) t).1
  rw [rev,List.length_map] at b
  simp only [offers,Measured.reprice,Measured.bind,Nat.one_mul,c,List.length_map,l]
  refine ⟨by unfold rev; unfold rev at c; omega,?_⟩
  simp only [List.mem_map,Discount.quote,Function.comp_apply,Closure.add_iff,fare_spec,reverse_iff]
  constructor
  · rintro ⟨e,⟨⟨u,v,w⟩,m,rfl⟩,p,q,⟨a,b,⟨i,wi,ia⟩,le,ab⟩,⟨j,wj,jq⟩,pq⟩
    change ((w/2:ℕ) : ℤ) ≤ b at le
    exact ⟨_,⟨u,v,w,i,j,m,wi,wj,rfl⟩,by omega⟩
  · rintro ⟨d,⟨u,v,w,i,j,m,wi,wj,rfl⟩,l⟩
    exact ⟨_,⟨_,m,rfl⟩,(i:ℤ)+↑(w/2),(j:ℤ),⟨(i:ℤ),↑(w/2),⟨i,wi,le_rfl⟩,le_rfl,le_rfl⟩,
      ⟨j,wj,le_rfl⟩,by omega⟩

def Represents (es : Edges n) (g : Closure.Input n) :=
  ∀ u v z, g u v = some z ↔ ∃ w, (u,v,w) ∈ es ∧ (w : ℤ) = z

theorem Represents.forward {es : Edges n} {g : Closure.Input n} (a : Represents es g)
    {s t : Fin n} {d : ℕ} (h : Walk (rows es) s t d) : Closure.Walk g s t d := by
  induction h with
  | start => exact .nil _
  | step _ e ih =>
    rw [Int.natCast_add]
    exact .join ih (.arc ((a _ _ _).mpr ⟨_,(rows_iff _ _ _ _).mp e,rfl⟩))

theorem Represents.backward {es : Edges n} {g : Closure.Input n} (a : Represents es g)
    {s t : Fin n} {d : ℤ} (h : Closure.Walk g s t d) :
    ∃ i, Walk (rows es) s t i ∧ (i : ℤ)=d := by
  induction h with
  | nil => exact ⟨0,.start,rfl⟩
  | arc e =>
    obtain ⟨w,m,rfl⟩ := (a _ _ _).mp e
    exact ⟨_,.step .start ((rows_iff _ _ _ _).mpr m),by simp⟩
  | join _ _ l r =>
    obtain ⟨i,b,rfl⟩ := l
    obtain ⟨j,c,rfl⟩ := r
    exact ⟨_,b.append c,by simp⟩

theorem floyd {es : Edges n} {g : Closure.Input n} (a : Represents es g)
    (s t : Fin n) (z : ℤ) :
    Closure.le (offers es s t).value z ↔
    Closure.le (Discount.solve g s t (es.map discount)).value z := by
  rw [(offers_spec es s t z).2,(Discount.solve_spec _ _ _ _ _).2]
  constructor
  · rintro ⟨d,⟨x,y,w,i,j,m,u,v,rfl⟩,b⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,_,_,a.forward u,a.forward v,
      by simp only [discount]; omega⟩
  · rintro ⟨e,m,p,q,u,v,b⟩
    obtain ⟨⟨x,y,w⟩,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,l,rfl⟩ := a.backward u
    obtain ⟨j,r,rfl⟩ := a.backward v
    simp only [discount] at b
    exact ⟨_,⟨x,y,w,i,j,h,l,r,rfl⟩,by omega⟩

end AlgorithmAnalysis.SparseTicket
