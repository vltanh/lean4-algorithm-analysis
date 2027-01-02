module
public import AlgorithmAnalysis.Graphs.Forests.FundamentalCut
public import AlgorithmAnalysis.Graphs.Forests.SortedKruskal

/-!
# The strict second-best spanning tree

Kruskal supplies a minimum tree. For each of its edges retain a cheapest
strict replacement across the cut. The least weight increase in this
pool gives the next distinct weight, including when minimum trees tie.
-/
@[expose] public section
namespace AlgorithmAnalysis.Spanning
open Measured Finset
variable {n m : ℕ}

def pool (G : EdgeArray n m) (l : List (Fin m)) :=
  (Measured.batch (replacement G l) l).map (List.filterMap id)

variable {G : EdgeArray n m} {l : List (Fin m)} {a e : Fin m}

theorem pool_mem (G : EdgeArray n m) (l : List (Fin m)) (p : Fin m × Fin m) :
    p ∈ (pool G l).value ↔ ∃ a ∈ l, (replacement G l a).value = some p := by
  simp [pool,Measured.map,(batch_exact _ _).1]

theorem pool_bound (t : Tree G l.toFinset) :
    (pool G l).cost ≤ l.length * (4*l.length+1+m) ∧
      (pool G l).value.length ≤ l.length := by
  constructor
  · unfold pool
    simp only [Measured.map,(batch_exact _ _).2]
    have le (x : ℕ) (hx : x ∈ l.map (fun i => (replacement G l i).cost)) :
        x ≤ 4*l.length+1+m := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (replacement_spec t hi).1
    simpa using List.sum_le_length_nsmul _ _ le
  · simp only [pool,Measured.map,(batch_exact _ _).1]
    exact (List.length_filterMap_le _ _).trans (List.length_map _).le

theorem pool_offer (t : Tree G l.toFinset) (p : Fin m × Fin m) (hp : p ∈ (pool G l).value) :
    Offer G l.toFinset p.1 p.2 := by
  obtain ⟨i,hi,eq⟩ := (pool_mem _ _ _).mp hp
  have h := (replacement_spec t hi).2
  rw [eq] at h
  exact h.2.1

theorem pool_le (t : Tree G l.toFinset) (offer : Offer G l.toFinset a e) :
    ∃ p ∈ (pool G l).value, gap G p ≤ gap G (a,e) := by
  have ha := List.mem_toFinset.mp offer.1
  have h := (replacement_spec t ha).2
  cases eq : (replacement G l a).value with
  | none => rw [eq] at h; exact False.elim (h e offer)
  | some p =>
    rw [eq] at h
    obtain ⟨b,i⟩ := p
    obtain ⟨rfl,_,best⟩ := h
    refine ⟨_,(pool_mem _ _ _).mpr ⟨_,ha,eq⟩,?_⟩
    unfold gap; dsimp; have := best e offer; omega

def Next (G : EdgeArray n m) (T : Edges m) : Option (Edges m) → Prop
  | none => ∀ U, Tree G U → weight G U ≤ weight G T
  | some U => Tree G U ∧ weight G T < weight G U ∧
    ∀ S, Tree G S → weight G T < weight G S → weight G U ≤ weight G S

def runnerUp (G : EdgeArray n m) (l : List (Fin m)) :=
  (pool G l).bind fun ps =>
    ((ArcSelect.scan (fun _ => true) (gap G) ps).reprice Work 1).map
      (Option.map fun p => swap l.toFinset p.1 p.2)

theorem runnerUp_spec (opt : Minimum G l.toFinset) :
    (runnerUp G l).Ensures (l.length*(4*l.length+1+m) + l.length) (Next G l.toFinset) := by
  obtain ⟨cost,choice⟩ := ArcSelect.scan_spec (fun _ => true) (gap G) (pool G l).value
  obtain ⟨b,len⟩ := pool_bound opt.1
  constructor
  · simp only [runnerUp,Measured.bind,Measured.map,Measured.reprice,one_mul,cost]
    exact Nat.add_le_add b len
  · simp only [runnerUp,Measured.bind,Measured.map,Measured.reprice]
    cases r : (ArcSelect.scan (fun _ => true) (gap G) (pool G l).value).value with
    | none =>
      rw [r] at choice
      intro u hu
      by_contra! gt
      obtain ⟨a,e,h,_⟩ := opt.strict hu gt
      obtain ⟨p,hp,_⟩ := pool_le opt.1 h
      exact choice p hp rfl
    | some p =>
      rw [r] at choice
      obtain ⟨tree,gt,eq⟩ := (pool_offer opt.1 p choice.1).spec opt.1
      refine ⟨tree,gt,?_⟩
      intro u hu more
      obtain ⟨a,e,h,le⟩ := opt.strict hu more
      obtain ⟨q,hq,low⟩ := pool_le opt.1 h
      have best := (choice.2.2 q hq rfl).trans low
      rw [eq]
      rw [(h.spec opt.1).2.2] at le
      exact (add_le_add_right best _).trans le

def base (G : EdgeArray n m) : Measured Work (List (Fin m)) :=
  let z := SortedForest.kruskal G
  ⟨z.value,z.cost .compare + z.cost .read⟩

def setup (n m : ℕ) :=
  (m * Nat.clog 2 m + 1 - 2 ^ Nat.clog 2 m) + 2*m*(1+Nat.log 2 n)

theorem base_spec (G : EdgeArray n m) :
    (base G).Ensures (setup n m) (· = Forest.kruskal G) := by
  obtain ⟨eq,_,_,cmp,read⟩ := SortedForest.kruskal_spec G
  exact ⟨Nat.add_le_add (by omega) read,eq⟩

/-- An empty outer result means no spanning tree exists. A missing
second tree means all spanning trees have the same weight. -/
def solve (G : EdgeArray n m) :=
  (base G).bind fun es =>
    if es.length + 1 = n then
      (runnerUp G es).map fun z => some (es.toFinset,z)
    else Measured.pure none

def Result (G : EdgeArray n m) : Option (Edges m × Option (Edges m)) → Prop
  | none => ¬ ∃ T, Tree G T
  | some (T,r) => Minimum G T ∧ Next G T r

def budget (n m : ℕ) := setup n m + ((n-1)*(4*(n-1)+1+m) + (n-1))

theorem solve_spec (G : EdgeArray n m) :
    (solve G).Ensures (budget n m) (Result G) := by
  apply (base_spec G).bind
  rintro l rfl
  split
  next size =>
    have opt := kruskal_min size
    have len : n - 1 = (Forest.kruskal G).length := by omega
    rw [len]
    apply (runnerUp_spec opt).map
    exact fun _ ok => ⟨opt,ok⟩
  next bad =>
    exact ⟨Nat.zero_le _,fun ⟨_,t⟩ => bad (kruskal_size t)⟩

end AlgorithmAnalysis.Spanning
