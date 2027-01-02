module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Graphs.Flow.TightRoute
public import AlgorithmAnalysis.Graphs.Traversal.ArcSelect

/-!
# Growing a forest of tight residual paths

The roots need more net outflow. Among arcs leaving the forest, use one
of least reduced cost. Increase the prices outside by that amount, so
the new edge becomes tight without disturbing the internal paths.
-/
@[expose] public section
namespace AlgorithmAnalysis.MinCost
open Finset ArcSelect
variable {n m : ℕ}

theorem cache_eq {α : Type} (f : Fin n → α) : cache f = f := funext (cache_at f)

def arcs (m : ℕ) : List (Arc m) :=
  (List.finRange m).map (fun i => (i,true)) ++ (List.finRange m).map (fun i => (i,false))

theorem arcs_size (m : ℕ) : (arcs m).length = 2*m := by simp [arcs,two_mul]

theorem arcs_all (a : Arc m) : a ∈ arcs m := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [arcs]

structure Forest (n m : ℕ) where
  price : Price n
  path : Fin n → Option (Fin n × List (Arc m))

def Forest.mark (T : Forest n m) (v : Fin n) := (T.path v).isSome
def Forest.vertices (T : Forest n m) := univ.filter (fun v => T.mark v)

def initial (G : Network n m) (d : Fin n → ℤ) (f : Flow m) (p : Price n) : Forest n m :=
  ⟨p,cache fun v => if net G f v < d v then some (v,[]) else none⟩

def crossing (G : Network n m) (f : Flow m) (T : Forest n m) (a : Arc m) :=
  live G f a && T.mark (tail G a) && !T.mark (head G a)

def extend (G : Network n m) (T : Forest n m) (a : Arc m) : Forest n m :=
  ⟨cache fun i => if T.mark i then T.price i else T.price i + slack G T.price a,
   cache (Function.update T.path (head G a)
      ((T.path (tail G a)).map fun z => (z.1,a :: z.2)))⟩

structure Ready (G : Network n m) (d : Fin n → ℤ) (f : Flow m) (T : Forest n m) : Prop where
  dual : Dual G f T.price
  root : ∃ i, T.mark i ∧ net G f i < d i
  branch : ∀ i s es, T.path i = some (s,es) →
    net G f s < d s ∧ Route G f T.price s i es ∧
    ∀ e ∈ es, T.mark (tail G e) ∧ T.mark (head G e)

def Low (G : Network n m) (d : Fin n → ℤ) (f : Flow m) (T : Forest n m) :=
  ∀ i, T.mark i → net G f i ≤ d i

structure Lightest (G : Network n m) (f : Flow m) (T : Forest n m) (a : Arc m) : Prop where
  active : live G f a
  inside : T.mark (tail G a)
  outside : ¬ T.mark (head G a)
  least : ∀ b, crossing G f T b → slack G T.price a ≤ slack G T.price b

variable {G : Network n m} {d : Fin n → ℤ} {f : Flow m} {p : Price n}
  {T : Forest n m} {a : Arc m}

theorem initial_spec (dual : Dual G f p) (pos : 0 < excess G d f) :
    Ready G d f (initial G d f p) ∧ Low G d f (initial G d f p) := by
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  refine ⟨⟨dual,⟨v,?_,by omega⟩,?_⟩,?_⟩
  · simp [initial,Forest.mark,show net G f v < d v by omega]
  · intro i s es e
    simp [initial] at e
    obtain ⟨_,rfl,rfl⟩ := e
    exact ⟨by assumption,.root,by simp⟩
  · intro i h
    simp [initial,Forest.mark] at h
    exact h.le

theorem Ready.size (ok : Ready G d f T) : 0 < T.vertices.card := by
  obtain ⟨i,hi,_⟩ := ok.root
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem Lightest.change (h : Lightest G f T a) (dual : Dual G f T.price) :
    Dual G f (extend G T a).price ∧ slack G (extend G T a).price a = 0 := by
  have nonneg := dual a h.active
  constructor
  · intro b hb
    have hb' := dual b hb
    have hcross (l : T.mark (tail G b)) (r : ¬ T.mark (head G b)) :=
      h.least b (by simp [crossing,l,r,hb])
    simp only [extend,cache_eq,slack] at *
    split_ifs <;> first | omega | grind
  · simp [extend,slack,h.inside,h.outside]

theorem Lightest.retain (h : Lightest G f T a) (i : Fin n) (hi : T.mark i) :
    (extend G T a).path i = T.path i := by
  have ne : i ≠ head G a := by rintro rfl; exact h.outside hi
  simp [extend,ne]

theorem Lightest.keep (h : Lightest G f T a) (i : Fin n) (hi : T.mark i) :
    (extend G T a).mark i := by
  rw [Forest.mark,h.retain i hi]
  exact hi

theorem Lightest.enter (h : Lightest G f T a) :
    (extend G T a).mark (head G a) := by
  simp [Forest.mark,extend]
  exact h.inside

theorem Lightest.growth (h : Lightest G f T a) :
    T.vertices.card < (extend G T a).vertices.card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset _).mpr
  · exact ⟨head G a,mem_filter.mpr ⟨mem_univ _,h.enter⟩,
      fun e => h.outside (mem_filter.mp e).2⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,h.keep i (mem_filter.mp hi).2⟩

theorem Low.step (low : Low G d f T)
    (good : net G f (head G a) ≤ d (head G a)) : Low G d f (extend G T a) := by
  intro i hi
  by_cases e : i = head G a
  · exact e.symm ▸ good
  · apply low
    simpa [Forest.mark,extend,e] using hi

theorem Lightest.fresh (h : Lightest G f T a) {es : List (Arc m)}
    (seen : ∀ b ∈ es, T.mark (tail G b) ∧ T.mark (head G b)) :
    a.1 ∉ es.map Prod.fst := by
  rintro e
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
  apply h.outside
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,l⟩
  change j = i at eq
  subst j
  have hh := seen _ hb
  cases c <;> cases l <;> simp [tail,head] at hh ⊢ <;> tauto

theorem Ready.extend_spec (ok : Ready G d f T) (h : Lightest G f T a) :
    Ready G d f (extend G T a) := by
  obtain ⟨dual,tight⟩ := h.change ok.dual
  obtain ⟨root,inside,more⟩ := ok.root
  have prev (i s es) (he : T.path i = some (s,es)) :
      net G f s < d s ∧ Route G f (extend G T a).price s i es ∧
      ∀ b ∈ es, (extend G T a).mark (tail G b) ∧ (extend G T a).mark (head G b) := by
    obtain ⟨less,r,seen⟩ := ok.branch _ _ _ he
    refine ⟨less,r.reprice ?_,fun b hb => ⟨h.keep _ (seen b hb).1,h.keep _ (seen b hb).2⟩⟩
    intro b hb
    simp [extend,slack,(seen b hb).1,(seen b hb).2]
  refine ⟨dual,⟨root,h.keep _ inside,more⟩,?_⟩
  intro i s es he
  by_cases e : i = head G a
  · subst i
    obtain ⟨⟨u,l⟩,hl⟩ := Option.isSome_iff_exists.mp h.inside
    simp [extend,hl] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨less,r,seen⟩ := prev _ _ _ hl
    refine ⟨less,.step r h.active tight (h.fresh (ok.branch _ _ _ hl).2.2),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact ⟨h.keep _ h.inside,h.enter⟩
    · exact seen b mem
  · apply prev
    simpa [extend,e] using he

end AlgorithmAnalysis.MinCost
