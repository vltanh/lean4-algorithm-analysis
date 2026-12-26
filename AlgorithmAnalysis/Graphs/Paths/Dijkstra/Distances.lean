module
public import AlgorithmAnalysis.Graphs.PriorityScan.Program
public import AlgorithmAnalysis.Graphs.PriorityScan.Offers
public import AlgorithmAnalysis.Graphs.Paths.Dijkstra.Dual

@[expose] public section

/-! Dijkstra with an arbitrary finite initial cost at every vertex. -/
namespace AlgorithmAnalysis.Dijkstra
open Engine AlgorithmAnalysis.RAM Finset Function
noncomputable section
variable {G : Network} {X : Finset ℕ} {x a b : ℕ} {r s : Keys} {p q : Parents}

def dual (G : Network) : Network := { G with wt := Dual.neg G.wt, seed := Dual.neg G.seed }
def Nonneg (G : Network) := ∀ u v w, G.edge u v w → 0 ≤ w
def Upper (G : Network) (W : ℝ) := 0 ≤ W ∧ ∀ u v w, G.edge u v w → w ≤ W

inductive Walk (G : Network) : ℕ → ℕ → ℝ → Prop
  | nil {v} (hv : v < G.n) : Walk G v v 0
  | snoc {u v z L w} (walk : Walk G u v L) (edge : G.edge v z w) : Walk G u z (L+w)

theorem Walk.nonneg (N : Nonneg G) {u v L} (h : Walk G u v L) : 0 ≤ L := by
  induction h with
  | nil => exact le_rfl
  | snoc _ e ih => exact add_nonneg ih (N _ _ _ e)

theorem valid {u v w} (e : G.edge u v w) : v < G.n := by
  obtain ⟨hu,i,hi,rfl,_⟩ := e
  exact G.valid u hu i hi

structure Relax (G : Network) (X : Finset ℕ) (x : ℕ) (r : Keys) (p : Parents)
    (s : Keys) (q : Parents) : Prop where
  mono : ∀ y, s y ≤ r y
  change : ∀ y, (s y = r y ∧ q y = p y) ∨
    (y ∈ X.erase x ∧ q y = x ∧ ∃ w, G.edge x y w ∧ s y = r x + w)
  upper : ∀ y w, y ∈ X.erase x → G.edge x y w → s y ≤ r x + w

theorem relax (hx : x < G.n)
    (H : Batch Engine.path (dual G) x (X.erase x) (G.adj x) r p s q) :
    Relax G X x (Dual.neg r) p (Dual.neg s) q := by
  have O := offers H (notMem_erase _ _) (fun a w => a+w) (by intros; rfl)
  refine ⟨fun y => neg_le_neg (O.mono y),?_,?_⟩
  · intro y
    rcases O.change y with ⟨e,f⟩ | ⟨m,h,i,hi,d,w⟩
    · exact .inl ⟨congrArg Neg.neg e,f⟩
    refine .inr ⟨m,h,G.wt i,⟨hx,i,hi,d,rfl⟩,?_⟩
    change s y = r x + -G.wt i at w
    simp [Dual.neg,w,add_comm]
  · rintro y w h ⟨_,i,hi,rfl,rfl⟩
    have l : r x + -G.wt i ≤ s (G.dst i) := O.cover i hi h
    simpa [Dual.neg,add_comm] using neg_le_neg l

def done (G : Network) (X : Finset ℕ) (u : ℕ) := u < G.n ∧ u ∉ X

structure Inv (G : Network) (X : Finset ℕ) (r : Keys) (p : Parents) : Prop where
  sub : ∀ u ∈ X, u < G.n
  initial : ∀ v < G.n, r v ≤ G.seed v
  attain : ∀ v < G.n, ∃ u L, Walk G u v L ∧ r v = G.seed u + L ∧
    ∀ W, Upper G W → L ≤ ((G.n-X.card : ℕ) : ℝ) * W
  order : ∀ u, done G X u → ∀ v ∈ X, r u ≤ r v
  bellman : ∀ u v w, done G X u → G.edge u v w → r v ≤ r u + w
  parent : ∀ v < G.n, r v ≠ G.seed v → done G X (p v) ∧
    ∃ w, G.edge (p v) v w ∧ r v = r (p v) + w
  acyclic : ∃ d : ℕ → ℕ, ∀ v, done G X v →
    X.card < d v ∧ (r v ≠ G.seed v → d v < d (p v))

theorem start (h : ∀ v < G.n, r v = G.seed v) : Inv G (range G.n) r p := by
  have no (v) : ¬done G (range G.n) v := fun e => e.2 (mem_range.mpr e.1)
  refine ⟨fun _ t => mem_range.mp t,fun v h' => (h v h').le,?_,
    fun v hv => (no v hv).elim,fun v _ _ hv => (no v hv).elim,
    fun v hv ne => (ne (h v hv)).elim,⟨id,fun v hv => (no v hv).elim⟩⟩
  intro v hv
  exact ⟨v,0,.nil hv,by simp [h v hv],by simp⟩

set_option maxHeartbeats 900000 in
theorem Inv.step (N : Nonneg G) (I : Inv G X r p) (hx : x ∈ X)
    (best : ∀ y ∈ X, r x ≤ r y) (R : Relax G X x r p s q) :
    Inv G (X.erase x) s q := by
  have xn := I.sub _ hx
  have xd : done G (X.erase x) x := ⟨xn,notMem_erase _ _⟩
  have old (u) (h : done G X u) : done G (X.erase x) u :=
    ⟨h.1,fun e => h.2 (mem_of_mem_erase e)⟩
  have casesD (u) (h : done G (X.erase x) u) : u = x ∨ done G X u := by
    by_cases e : u = x
    · exact .inl e
    exact .inr ⟨h.1,fun e' => h.2 (mem_erase.mpr ⟨e,e'⟩)⟩
  have keep (u) (h : done G (X.erase x) u) : s u = r u ∧ q u = p u :=
    (R.change u).resolve_right (fun t => h.2 t.1)
  have spent : G.n-(X.erase x).card = (G.n-X.card)+1 := by
    have le := card_le_card (show X ⊆ range G.n from fun _ h => mem_range.mpr (I.sub _ h))
    have pos := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
    rw [card_range] at le
    rw [card_erase_of_mem hx]; omega
  have lt := card_erase_lt_of_mem hx
  refine ⟨fun _ e => I.sub _ (mem_of_mem_erase e),fun v hv => (R.mono _).trans (I.initial _ hv),
    ?_,?_,?_,?_,?_⟩
  · intro v hv
    rcases R.change v with ⟨e,_⟩ | ⟨_,_,w,edge,e⟩
    · obtain ⟨z,L,t,u,l⟩ := I.attain v hv
      refine ⟨z,L,t,e.trans u,fun W wh => ?_⟩
      rw [spent,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (l W wh).trans (le_add_of_nonneg_right wh.1)
    obtain ⟨z,L,t,u,l⟩ := I.attain x xn
    refine ⟨z,L+w,t.snoc edge,by rw [e,u,add_assoc],fun W wh => ?_⟩
    rw [spent,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (l W wh) (wh.2 _ _ _ edge)
  · intro u hu v hv
    rw [(keep u hu).1]
    have le : r u ≤ r x := (casesD u hu).elim (fun e => le_of_eq (congrArg r e))
      (fun o => I.order u o _ hx)
    apply le.trans
    rcases R.change v with ⟨e,_⟩|⟨_,_,w,t,e⟩
    · rw [e]; exact best _ (mem_of_mem_erase hv)
    rw [e]; exact le_add_of_nonneg_right (N _ _ _ t)
  · intro u v w hu e
    rw [(keep _ hu).1]
    rcases casesD u hu with rfl|ho
    · by_cases h : v ∈ X.erase u
      · exact R.upper _ _ h e
      have h' : r v ≤ r u := by
        rcases casesD v ⟨valid e,h⟩ with rfl|o
        · exact le_rfl
        exact I.order v o _ hx
      exact (R.mono v).trans (h'.trans (le_add_of_nonneg_right (N _ _ _ e)))
    exact (R.mono v).trans (I.bellman u v w ho e)
  · intro v hv ne
    rcases R.change v with ⟨e,f⟩|⟨_,e,w,t,h⟩
    · rw [e] at ne
      obtain ⟨d,w,t,h⟩ := I.parent v hv ne
      rw [f]
      exact ⟨old _ d,w,t,by rw [e,h,(keep _ (old _ d)).1]⟩
    rw [e]; exact ⟨xd,w,t,by rw [h,(keep _ xd).1]⟩
  · obtain ⟨d,h⟩ := I.acyclic
    refine ⟨update d x X.card,fun v hv => ?_⟩
    rw [(keep v hv).1,(keep v hv).2]
    rcases casesD v hv with rfl|ho
    · rw [update_self]
      refine ⟨lt, fun ne => ?_⟩
      have pd := (I.parent v xn ne).1
      rw [update_of_ne (ne_of_mem_of_not_mem hx pd.2).symm]
      exact (h _ pd).1
    rw [update_of_ne (ne_of_mem_of_not_mem hx ho.2).symm]
    refine ⟨lt.trans (h _ ho).1,fun ne => ?_⟩
    have pd := (I.parent v ho.1 ne).1
    rw [update_of_ne (ne_of_mem_of_not_mem hx pd.2).symm]
    exact (h _ ho).2 ne

theorem correct (N : Nonneg G) (T : Trace Engine.path (dual G) X r p a b) :
    Inv G X (Dual.neg r) p := by
  induction T with
  | start ini =>
    apply start
    intro v hv
    simp [Dual.neg,ini v hv,dual]
  | step prev hx best batch ih =>
    exact ih.step N hx (fun y h => neg_le_neg (best _ h)) (relax (prev.sub _ hx) batch)

theorem Inv.lower (H : Inv G ∅ r p) {u v L} (w : Walk G u v L) : r v ≤ G.seed u + L := by
  induction w with
  | nil hv => rw [add_zero]; exact H.initial _ hv
  | snoc _ e ih =>
    rw [← add_assoc]
    exact (H.bellman _ _ _ ⟨e.1,notMem_empty _⟩ e).trans (add_le_add_left ih _)

theorem seeded {m : Memory} (I : Input G m) (N : Nonneg G) :
    Within Dual.dijkstra m (Engine.time G.n G.m) fun t =>
      Inv G ∅ (t.realArray "r") (t.natArray "par") ∧
      ∀ u v L, Walk G u v L → t.realArray "r" v ≤ G.seed u + L := by
  have D : Input (dual G) (Dual.flip m) := by
    refine ⟨⟨I.links,?_⟩,I.nodes,I.arcs,?_⟩
    · intro x hx i hi
      obtain ⟨d,w⟩ := I.data x hx i hi
      exact ⟨d,congrArg Neg.neg w⟩
    exact fun y hy => congrArg Neg.neg (I.seeds y hy)
  obtain ⟨k,t,R,h,T⟩ := generic_time Engine.path D
  have run := Dual.run R Dual.checked
  rw [Dual.twice] at run
  have J := correct N T
  exact ⟨k,Dual.flip t,run,h,J,fun _ _ _ w => J.lower w⟩

end
end AlgorithmAnalysis.Dijkstra
