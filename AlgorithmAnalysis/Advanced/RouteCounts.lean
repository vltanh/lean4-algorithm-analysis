module
public import AlgorithmAnalysis.Advanced.RouteLengths

/-!
# Counting shortest routes on a positive-weight graph

Process finalized vertices by increasing distance. Every predecessor
on a shortest route is strictly earlier. At each incoming edge with
the required distance, extend the predecessor's aggregate by one hop.
-/
@[expose] public section
namespace AlgorithmAnalysis.RouteCounts
open WalkQueue Measured
variable {V : Type} [LinearOrder V] {es : List (Arc V)} {s v : V} {d : ℕ}
  {xs : List (Ticket V)}

abbrev Table (V : Type) := V → Option (ℕ × Profile)

def Sound (es : List (Arc V)) (s : V) (f : Table V) :=
  ∀ x d p, f x = some (d,p) → Best (rows es) s x d ∧ p = stats (lengths es s x d)

def Covers (xs : List (Ticket V)) (f : Table V) :=
  ∀ a ∈ xs, ∃ p, f (dst a) = some (price a,p)

def Earlier (xs : List (Ticket V)) (d : ℕ) (f : Table V) :=
  ∀ a ∈ xs, price a < d → ∃ p, f (dst a) = some (price a,p)

def follow (f : Table V) (d : ℕ) (e : V × ℕ) :=
  match f e.1 with
  | none => stats []
  | some (b,r) => if b+e.2=d then extend r else stats []

variable {f : Table V}

theorem follow_spec (pos : Positive (rows es)) (ok : Complete (rows es) s 1 xs)
    (opt : Best (rows es) s v d) (valid : Sound es s f) (done : Earlier xs d f)
    (e : V × ℕ) (m : e ∈ rows (rev es) v) :
    follow f d e = stats (if 0<e.2 ∧ e.2 ≤ d then
      (lengths es s e.1 (d-e.2)).map Nat.succ else []) := by
  obtain ⟨u,w⟩ := e
  have edge := (rev_iff _ _ _ _).mp m
  have wp := pos _ _ _ edge
  have empty (absent : ¬∃ r, f u = some (d-w,r)) (le : w ≤ d) :
      lengths es s u (d-w) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i h
    obtain ⟨a,l,e,z⟩ := ok.reaches (lengths_walk h)
    have p : Walk (rows es) s u (price a) := e ▸ ok.paths _ l
    have := opt.2 _ (p.step edge)
    have eq : price a=d-w := by omega
    obtain ⟨r,y⟩ := done _ l (by omega)
    rw [eq,e] at y
    exact absent ⟨_,y⟩
  dsimp only
  rw [follow]
  dsimp only
  cases eq : f u with
  | none =>
    by_cases le : w ≤ d
    · simp [wp,le,empty (by simp [eq]) le]
    · simp [le]
  | some y =>
    obtain ⟨b,r⟩ := y
    by_cases good : b+w=d
    · have le : w ≤ d := by omega
      simp only [good,wp,le,and_self,↓reduceIte,(valid _ _ _ eq).2,extend_spec,show d-w=b by omega]
    · by_cases le : w ≤ d
      · have no : b ≠ d-w := by omega
        simp [good,wp,le,empty (by simp [eq,no]) le]
      · simp [good,le]

inductive Event | incoming | key

def gather (f : Table V) (d : ℕ) : List (V × ℕ) → Measured Event Profile
  | [] => .pure (stats [])
  | e::es => (tick Event (follow f d e)).bind fun p =>
      (gather f d es).map (combine p)

omit [LinearOrder V] in
theorem gather_spec (f : Table V) (d : ℕ) (edges : List (V × ℕ)) (a : V × ℕ → List ℕ)
    (ok : ∀ e ∈ edges, follow f d e = stats (a e)) :
    gather f d edges = ⟨stats (edges.flatMap a),edges.length⟩ := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [gather,ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
    simp [Measured.bind,Measured.map,tick,ok e List.mem_cons_self,combine_spec,Nat.add_comm]

def accumulate (back : Rows V) (s : V) : List (Ticket V) → Measured Event (Table V)
  | [] => .pure (fun _ => none)
  | a::ys => (accumulate back s ys).bind fun f =>
    (gather f (price a) (back (dst a))).map fun r =>
      Function.update f (dst a) (some (price a,combine (stats (base s (dst a) (price a))) r))

def Closed (xs ys : List (Ticket V)) :=
  ∀ a ∈ ys, ∀ b ∈ xs, price b < price a → b ∈ ys

theorem accumulate_spec (pos : Positive (rows es)) (ok : Complete (rows es) s 1 xs)
    (ys : List (Ticket V)) (sub : ys ⊆ xs) (done : Closed xs ys)
    (order : ys.Pairwise (fun a b => price b ≤ price a)) :
    let z := accumulate (rows (rev es)) s ys
    z.cost = (ys.map fun a => (rows (rev es) (dst a)).length).sum ∧
    Sound es s z.value ∧ Covers ys z.value := by
  induction ys with
  | nil => simp [accumulate,Measured.pure,Sound,Covers]
  | cons a ys ih =>
    obtain ⟨before,ord⟩ := List.pairwise_cons.mp order
    have earlier {b} (e : b ∈ xs) (h : price b < price a) : b ∈ ys := by
      rcases List.mem_cons.mp (done _ List.mem_cons_self b e h) with rfl|r
      · omega
      · exact r
    have tail : Closed xs ys :=
      fun _ l _ r b => earlier r (b.trans_le (before _ l))
    have subset : ys ⊆ xs := fun _ m => sub (List.mem_cons_of_mem _ m)
    obtain ⟨cost,valid,covered⟩ := ih subset tail ord
    have ma := sub List.mem_cons_self
    have best : Best (rows es) s (dst a) (price a) := ⟨ok.paths _ ma,fun _ => ok.minimum ma⟩
    have eq := gather_spec _ _ _ _ (follow_spec pos ok best valid
      (fun b m l => covered b (earlier m l)))
    simp only [accumulate,Measured.bind,Measured.map,eq,cost,List.map_cons,List.sum_cons,
      combine_spec]
    refine ⟨Nat.add_comm _ _,?_,?_⟩
    · intro x d p h
      by_cases e : x = dst a
      · subst x
        simp only [Function.update_self,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨best,by rw [lengths]⟩
      · rw [Function.update_of_ne e] at h
        exact valid _ _ _ h
    · intro b m
      by_cases e : dst b = dst a
      · have r := ok.unique _ _ (sub m) ma e
        subst b
        exact ⟨_,Function.update_self ..⟩
      · rw [Function.update_of_ne e]
        exact covered b ((List.mem_cons.mp m).resolve_left (fun q => e (congrArg dst q)))

variable [Fintype V]

def solve (es : List (Arc V)) (s : V) :=
  ((WalkQueue.solve (rows es) s 1).reprice Event 1).bind (accumulate (rows (rev es)) s)

theorem solve_spec (es : List (Arc V)) (s : V) (pos : Positive (rows es)) :
    (solve es s).Ensures (bound 1 es.length + es.length) fun t => ∀ v d p,
      t v = some (d,p) ↔ Best (rows es) s v d ∧ p=stats (lengths es s v d) := by
  let xs := (WalkQueue.solve (rows es) s 1).value
  obtain ⟨c,ok⟩ := WalkQueue.solve_spec (rows es) s 1
  obtain ⟨cost,valid,covers⟩ := accumulate_spec pos ok _ (List.Subset.refl _)
    (fun _ _ _ h _ => h) ok.ordered
  have le : (xs.map fun a => (rows (rev es) (dst a)).length).sum ≤ es.length := by
    have b := Finset.sum_le_sum_of_subset (f := fun x => (rows (rev es) x).length)
      (Finset.subset_univ (xs.map dst).toFinset)
    rw [List.sum_toFinset _ ok.distinct,List.map_map] at b
    have e := size_rows (rev es)
    rw [show (rev es).length = es.length by simp [rev]] at e
    exact b.trans_eq e
  rw [size_rows] at c
  simp only [solve,Measured.reprice,Measured.bind,Nat.one_mul]
  refine ⟨Nat.add_le_add c (cost.trans_le le),fun v d p => ⟨valid v d p,?_⟩⟩
  rintro ⟨best,rfl⟩
  obtain ⟨a,m,rfl,rfl⟩ := (distances_spec xs ok.distinct v d).mp ((ok.distance _ _).mpr best)
  obtain ⟨q,e⟩ := covers a m
  exact (valid _ _ _ e).2 ▸ e

end AlgorithmAnalysis.RouteCounts
