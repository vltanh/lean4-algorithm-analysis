module
public import AlgorithmAnalysis.Graphs.Forests.Prim.Program

@[expose] public section

/-! Consequences of the cut certificate, independent of Prim's extraction order. -/
namespace AlgorithmAnalysis.Prim
open Finset Relation AlgorithmAnalysis.RAM
variable {G : Network} {r s : ℕ → ℝ} {p q : ℕ → ℕ} {a : ℝ}

/-- A forest on the input vertices, including isolated vertices.
A root has label low. Its parent field is ignored. -/
structure Forest (G : Network) (r : ℕ → ℝ) (p : ℕ → ℕ) : Prop where
  sound : ∀ y, y < G.n → r y = G.low ∨ G.edge (p y) y (r y)
  acyclic : ∃ d : ℕ → ℕ, ∀ y, y < G.n → G.low < r y → d y < d (p y)

theorem Certificate.forest (C : Certificate G r p) : Forest G r p := ⟨C.sound,C.acyclic⟩

theorem Forest.link (F : Forest G r p) {y : ℕ} (hy : y < G.n) (h : G.low < r y) :
    G.edge (p y) y (r y) := (F.sound y hy).resolve_left h.ne'

def graphAt (G : Network) (a : ℝ) (u v : ℕ) := ∃ w, G.edge u v w ∧ a ≤ w
def treeAt (G : Network) (r : ℕ → ℝ) (p : ℕ → ℕ) (a : ℝ) (u v : ℕ) :=
  v < G.n ∧ G.low < r v ∧ a ≤ r v ∧ u = p v

theorem closure_map {R S : ℕ → ℕ → Prop} (h : ∀ u v, R u v → EqvGen S u v)
    {u v} (e : EqvGen R u v) : EqvGen S u v := by
  induction e with
  | rel x y hxy => exact h _ _ hxy
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij

/-- All pairs, all thresholds, including thresholds at and below low. -/
theorem Certificate.paths (C : Certificate G r p) (a : ℝ) (u v : ℕ) :
    EqvGen (graphAt G a) u v ↔ EqvGen (treeAt G r p a) u v := by
  constructor
  · apply closure_map
    rintro x y ⟨w,e,aw⟩
    let R := treeAt G r p a
    have h : EqvGen R x x = EqvGen R x y := by
      refine C.cuts w (EqvGen R x) e.valid.2 ?_ x y w e le_rfl
      intro z hz wz
      have link : EqvGen R (p z) z := .rel _ _ ⟨hz,e.valid.2.trans_le wz,aw.trans wz,rfl⟩
      exact propext ⟨fun t => .trans _ _ _ t link,fun t => .trans _ _ _ t (.symm _ _ link)⟩
    exact h.mp (.refl x)
  · apply EqvGen.mono
    rintro x y ⟨hy,h,ay,rfl⟩
    exact ⟨r y,C.forest.link hy h,ay⟩

/-- Iterated parent traversal, used only in the proof. -/
noncomputable def walk (a : ℝ) (r : ℕ → ℝ) (p : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k+1, y => if a ≤ r y then walk a r p k (p y) else y

theorem roots (F : Forest G r p) (ha : G.low < a) :
    ∃ b : ℕ → ℕ,
      (∀ y, y < G.n → b y < G.n ∧ ¬ a ≤ r (b y)) ∧
      (∀ y, ¬ a ≤ r y → b y = y) ∧
      (∀ y, y < G.n → a ≤ r y → b (p y) = b y) ∧
      (∀ f : ℕ → ℕ, (∀ y, y < G.n → a ≤ r y → f (p y) = f y) →
        ∀ y, y < G.n → f (b y) = f y) := by
  obtain ⟨d,hd⟩ := F.acyclic
  let D := ∑ y ∈ range G.n, d y
  have bd (y) (hy : y < G.n) : d y ≤ D :=
    single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)
  have stable (k y : ℕ) (hy : y < G.n) (hk : D < k + d y) :
      walk a r p k y < G.n ∧ ¬ a ≤ r (walk a r p k y) ∧
      walk a r p (k+1) y = walk a r p k y := by
    induction k generalizing y with
    | zero => have := bd y hy; omega
    | succ k ih =>
      by_cases h : a ≤ r y
      · have h' := ha.trans_le h
        have := hd y hy h'
        have recu := ih (p y) (F.link hy h').1 (by omega)
        simp only [walk,ite_eq_left h] at *
        exact recu
      · simp [walk,h,hy]
  refine ⟨walk a r p (D+1), fun y hy => ?_,fun y h => by simp [walk,h],?_,?_⟩
  · have t := stable (D+1) y hy (by omega)
    exact ⟨t.1,t.2.1⟩
  · intro y hy hr
    have t := (stable (D+1) y hy (by omega)).2.2
    rw [walk,ite_eq_left hr] at t
    exact t
  · intro f hf y hy
    generalize D + 1 = k
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [walk]
      split
      next h => exact (ih _ (F.link hy (ha.trans_le h)).1).trans (hf y hy h)
      next => rfl

noncomputable def count (S : Finset ℕ) (r : ℕ → ℝ) (a : ℝ) := (S.filter fun y => a ≤ r y).card

/-- At every threshold the output has at least as many surviving entries as any
forest. At or below low this counts all padded entries on both sides. -/
theorem Certificate.dominates (C : Certificate G r p) (F : Forest G s q) (a : ℝ) :
    count (range G.n) s a ≤ count (range G.n) r a := by
  unfold count
  by_cases ha : G.low < a
  · obtain ⟨b,_,fixb,along,_⟩ := roots C.forest ha
    obtain ⟨c,rc,_,_,liftc⟩ := roots F ha
    have respects (y) (hy : y < G.n) (ay : a ≤ s y) : b (q y) = b y := by
      have e := F.link hy (ha.trans_le ay)
      have t := C.cuts a (fun u => b u = b y) ha
        (fun v hv av => by rw [along v hv av]) _ _ _ e ay
      exact t.mpr rfl
    have bc := liftc b respects
    have inj : ((range G.n).filter fun y => ¬ a ≤ r y).card ≤
        ((range G.n).filter fun y => ¬ a ≤ s y).card := by
      refine card_le_card_of_injOn c ?_ ?_
      · intro y hy
        have h := rc y (mem_range.mp (mem_filter.mp hy).1)
        exact mem_filter.mpr ⟨mem_range.mpr h.1,h.2⟩
      · intro y hy z hz e
        have eq (x) (hx : x ∈ (range G.n).filter fun v => ¬ a ≤ r v) : b (c x) = x :=
          (bc x (mem_range.mp (mem_filter.mp hx).1)).trans (fixb x (mem_filter.mp hx).2)
        exact (eq y hy).symm.trans ((congrArg b e).trans (eq z hz))
    have := card_filter_add_card_filter_not (s := range G.n) (fun y => a ≤ r y)
    have hs := card_filter_add_card_filter_not (s := range G.n) (fun y => a ≤ s y)
    omega
  · refine (card_filter_le _ _).trans (le_of_eq (card_filter_eq_iff.mpr ?_).symm)
    intro y hy
    rcases C.sound y (mem_range.mp hy) with h | h
    · exact (le_of_not_gt ha).trans_eq h.symm
    exact (le_of_not_gt ha).trans h.valid.2.le

/-- Simultaneous order-statistic dominance, expressed by one matching.
A proof by removing a largest remaining entry on each side. -/
theorem matching (S T : Finset ℕ) (hc : S.card = T.card)
    (dom : ∀ a, count S s a ≤ count T r a) :
    ∃ f : ℕ → ℕ, Set.BijOn f ↑S ↑T ∧ ∀ y ∈ S, s y ≤ r (f y) := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases emp : S = ∅
    · subst S
      have ht := card_eq_zero.mp (hc.symm.trans card_empty)
      subst T
      exact ⟨id,by simp [Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn],by simp⟩
    have ne := ne_empty_iff_nonempty.mp emp
    obtain ⟨x,hx,mx⟩ := S.exists_max_image s ne
    obtain ⟨y,hy,my⟩ := T.exists_max_image r (card_pos.mp (hc ▸ card_pos.mpr ne))
    have xy : s x ≤ r y := by
      have nz : 0 < count S s (s x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
      obtain ⟨z,hz⟩ := card_pos.mp (nz.trans_le (dom _))
      exact (mem_filter.mp hz).2.trans (my z (mem_filter.mp hz).1)
    have sub (a) : count (S.erase x) s a ≤ count (T.erase y) r a := by
      unfold count
      rw [filter_erase,filter_erase]
      by_cases h : a ≤ s x
      · rw [card_erase_of_mem (mem_filter.mpr ⟨hx,h⟩),card_erase_of_mem (mem_filter.mpr ⟨hy,h.trans xy⟩)]
        exact Nat.sub_le_sub_right (dom a) 1
      · have nil : (S.filter fun i => a ≤ s i) = ∅ := by
          ext z
          simp only [mem_filter,notMem_empty,iff_false]
          exact fun hz => h (hz.2.trans (mx z hz.1))
        simp [nil]
    obtain ⟨f,bj,ge⟩ := ih _ (erase_ssubset hx) (T.erase y)
      (by rw [card_erase_of_mem hx,card_erase_of_mem hy,hc]) sub
    let g := Function.update f x y
    have eq (z) (hz : z ≠ x) : g z = f z := Function.update_of_ne hz _ _
    have gx : g x = y := Function.update_self ..
    have bg : Set.BijOn g ↑(S.erase x) ↑(T.erase y) :=
      bj.congr fun z hz => (eq z (mem_erase.mp hz).1).symm
    have b := bg.insert (a := x) (by rw [gx]; exact notMem_erase _ _)
    rw [gx, ← coe_insert, ← coe_insert,insert_erase hx,insert_erase hy] at b
    refine ⟨g,b,fun z hz => ?_⟩
    by_cases e : z = x
    · rw [e,gx]; exact xy
    rw [eq z e]; exact ge z (mem_erase.mpr ⟨e,hz⟩)

theorem Certificate.optimal (C : Certificate G r p) (F : Forest G s q)
    (g : ℝ → ℝ) (hg : Monotone g) :
    ∑ y ∈ range G.n, g (s y) ≤ ∑ y ∈ range G.n, g (r y) := by
  obtain ⟨f,b,h⟩ := matching _ _ rfl (C.dominates F)
  refine (sum_le_sum (s := range G.n) (fun y hy => hg (h y hy))).trans (le_of_eq ?_)
  exact sum_bij (fun y _ => f y) (fun y hy => b.mapsTo hy)
    (fun _ ha _ hb eq => b.injOn ha hb eq) (fun _ hy => by obtain ⟨z,hz,e⟩ := b.surjOn hy; exact ⟨z,hz,e⟩) (fun _ _ => rfl)

/-- One concrete run gives all thresholds, all competitors and all monotone
objectives. Its memory is unrestricted away from the input representation. -/
theorem prim_optimal {mem : Memory} (inp : Input G mem) :
    ∃ k t, Runs prim mem k t ∧ k ≤ time G.n G.m ∧
    let R := t.realArray "r"
    let P := t.natArray "par"
    Certificate G R P ∧
    (∀ a u v, EqvGen (graphAt G a) u v ↔ EqvGen (treeAt G R P a) u v) ∧
    ∀ b z, Forest G b z →
      (∀ a, count (range G.n) b a ≤ count (range G.n) R a) ∧
      (∃ f : ℕ → ℕ, Set.BijOn f ↑(range G.n) ↑(range G.n) ∧ ∀ y ∈ range G.n, b y ≤ R (f y)) ∧
      ∀ g : ℝ → ℝ, Monotone g → ∑ y ∈ range G.n, g (b y) ≤ ∑ y ∈ range G.n, g (R y) := by
  obtain ⟨k,t,h,u,C⟩ := prim_runs inp
  exact ⟨k,t,h,u,C,C.paths,fun _ _ F =>
    ⟨C.dominates F,matching _ _ rfl (C.dominates F),C.optimal F⟩⟩

end AlgorithmAnalysis.Prim
