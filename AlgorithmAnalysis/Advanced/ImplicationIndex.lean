module
public import AlgorithmAnalysis.Graphs.Constraints.Implications
public import Mathlib.Data.Fintype.BigOperators

/-! Indexed binary clauses. Preserve parallel edges in both orientations,
and assign component keys using a single scan of the finishing order.
Updates to adjacency heads, tags and positions denote indexed writes. -/
@[expose] public section
namespace AlgorithmAnalysis.ImplicationIndex
open Search Bucket Postorder
variable {n : ℕ}

def add (g : Row n) (x y : Fin n) := Function.update g x (y::g x)
def load : List (Fin n × Fin n) → Row n
  | [] => fun _ => []
  | (x,y)::es => add (load es) x y

theorem entries (es : List (Fin n × Fin n)) (i j : Fin n) :
    j ∈ load es i ↔ (i,j) ∈ es := by
  induction es with
  | nil => simp [load]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    by_cases h : i=x
    · subst i; simp [load,add,ih]
    · simp [load,add,h,ih]

theorem size (es : List (Fin n × Fin n)) : work (load es) = 2*n+es.length := by
  rw [Postorder.work,← List.sum_toFinset _ (List.nodup_finRange n)]
  have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [h]
  congr 1
  induction es with
  | nil => simp [load]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have inc (i : Fin n) : (load ((x,y)::es) i).length =
        (load es i).length + if i=x then 1 else 0 := by
      by_cases h : i=x <;> simp [load,add,h]
    simp_rw [inc]
    rw [Finset.sum_add_distrib,ih]
    simp

def edges (f : Formula n) :=
  f.flatMap fun p => [(opposite p.1,p.2),(opposite p.2,p.1)]

theorem two (f : Formula n) : (edges f).length = 2*f.length := by
  induction f with
  | nil => rfl
  | cons p l ih => simp [edges] at *; omega

theorem mem (f : Formula n) (i j : Fin (n+n)) :
    (i,j) ∈ edges f ↔ j ∈ implication f i := by
  rw [edge_iff]
  simp only [edges,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,y⟩,h,w⟩
    simp only at w
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h]
  · rintro (h|h)
    · exact ⟨_,h,.inl ⟨(opposite_twice i).symm,rfl⟩⟩
    · exact ⟨_,h,.inr ⟨(opposite_twice i).symm,rfl⟩⟩

def forward (f : Formula n) := load (edges f)
def reverse (f : Formula n) := load ((edges f).map Prod.swap)

theorem edge (f : Formula n) (x y : Fin (n+n)) :
    y ∈ forward f x ↔ y ∈ implication f x := (entries _ _ _).trans (mem f x y)

theorem back (f : Formula n) (x y : Fin (n+n)) :
    y ∈ reverse f x ↔ x ∈ forward f y := by
  rw [reverse,forward,entries,entries,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact h
  · intro h; exact ⟨_,h,rfl⟩

theorem paths (f : Formula n) (x y : Fin (n+n)) :
    Path (reverse f) x y ↔ Path (forward f) y x := by
  constructor
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih => exact (Path.step .root ((back _ _ _).mp e)).append ih
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih => exact (Path.step .root ((back _ _ _).mpr e)).append ih

def stamp : List (Fin n) → ℕ → Fin n → ℕ
  | [],_ => fun _ => n
  | i::l,k => Function.update (stamp l (k+1)) i k

theorem index (l : List (Fin n)) (i : Fin n) (k : ℕ) (h : i ∈ l) :
    stamp l k i = k + l.idxOf i := by
  induction l generalizing k with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : i=x
    · subst i; simp [stamp]
    · have a := ih (k+1) (by simpa [e] using h)
      rw [stamp, Function.update_of_ne e,List.idxOf_cons_ne _ (Ne.symm e),a]
      omega


def keys (f : Formula n) :=
  let a := forward f
  let b := reverse f
  let o := Postorder.order a
  let p := stamp o 0
  let t := (forest b o).value.tag
  cache fun i => p ((t i).getD i)

theorem keys_eq (f : Formula n) : keys f = (ranks (forward f)).value := by
  funext x
  let a := forward f
  have perm : (Postorder.order a).Perm (List.finRange _) := (forest_spec a _ .rfl).2.1
  obtain ⟨r,tag,p,low⟩ := (forest_spec (reverse f) _ perm).2.2 x
  obtain ⟨s,xs,_,key,least⟩ := rank_min a x
  have er : keys f x = (Postorder.order a).idxOf r := by
    change cache (fun i => stamp (Postorder.order a) 0
      (((forest (reverse f) (Postorder.order a)).value.tag i).getD i)) x = _
    rw [cache_at,tag]
    exact (index _ r 0 (perm.mem_iff.mpr (List.mem_finRange r))).trans (Nat.zero_add _)
  exact le_antisymm (er.trans_le ((low s ((paths _ _ _).mpr xs)).trans_eq key.symm))
    ((least r ((paths _ _ _).mp p)).trans_eq er.symm)

def solve (f : Formula n) : Fin (n+n) ⊕ (Fin n → Bool) :=
  let k := keys f
  match (List.finRange (n+n)).find? (fun i => decide (k i = k (opposite i))) with
  | some i => .inl i
  | none => .inr (cache fun x => decide (k (hi x) < k (lo x)))

theorem equivalent (f : Formula n) (x y : Fin (n+n)) :
    Path (forward f) x y ↔ Path (implication f) x y := by
  constructor
  · intro h
    induction h with
    | root => exact .root
    | step _ e ih => exact .step ih ((edge _ _ _).mp e)
  · intro h
    induction h with
    | root => exact .root
    | step _ e ih => exact .step ih ((edge _ _ _).mpr e)

theorem answer (f : Formula n) :
    match solve f with
    | .inl i => strong (implication f) i (opposite i) ∧ ¬ ∃ p, Holds f p
    | .inr p => Holds f p := by
  have mono (i j : Fin (n+n)) (e : j ∈ implication f i) : keys f i ≤ keys f j := by
    rw [keys_eq]
    exact (ranks_spec _).2.1 _ _ (.step .root ((edge _ _ _).mpr e))
  unfold solve
  dsimp only
  cases h : (List.finRange (n+n)).find? (fun i => decide (keys f i = keys f (opposite i))) with
  | some i =>
    have g := List.find?_some h
    have same := of_decide_eq_true g
    rw [keys_eq] at same
    obtain ⟨u,v⟩ := (ranks_spec _).2.2 _ _ |>.mp same
    have bad := (strong_iff _ _ _).mpr
      ⟨(equivalent f _ _).mp u,(equivalent f _ _).mp v⟩
    exact ⟨bad,fun ok => (satisfiable_iff f).mp ok i bad⟩
  | none =>
    dsimp only
    have ne (i : Fin (n+n)) : keys f i ≠ keys f (opposite i) := by
      have e := List.find?_eq_none.mp h i (List.mem_finRange _)
      simpa using e
    let q := fun i => decide (keys f (opposite i) < keys f i)
    have ok : Model (implication f) opposite q := by
      constructor
      · intro i
        have := ne i
        apply Bool.eq_iff_iff.mpr
        simp [q]
        omega
      · intro i j e
        have r := mono _ _ ((dual_edges f).2 i j e)
        have s := mono i j e
        simp only [q,decide_eq_true_eq]
        omega
    have e : cache (fun x : Fin n => decide (keys f (hi x) < keys f (lo x))) =
        (fun x => q (lo x)) := by funext x; simp [q]
    rw [e]
    exact restrict_model ok

/-- Count clause reads, two arc emissions and two indexed writes in
each direction. Charge initialization of both adjacency and tag tables,
an order index, literal keys, the conflict scan and the output bits.
The two DFS charges include repeated edge occurrences. -/
def charge (f : Formula n) :=
  let a := forward f
  let b := reverse f
  let z := forest a (List.finRange _)
  let t := forest b z.value.order
  f.length + 2*(edges f).length + 2*((edges f).map Prod.swap).length +
    7*(n+n) + n + z.cost + t.cost

theorem linear (f : Formula n) : charge f = 23*n + 13*f.length := by
  have z := forest_spec (forward f) _ .rfl
  have w := forest_spec (reverse f) _ z.2.1
  dsimp only [charge]
  rw [z.1,w.1,forward,reverse,size,size,List.length_map,two]
  omega

end AlgorithmAnalysis.ImplicationIndex
