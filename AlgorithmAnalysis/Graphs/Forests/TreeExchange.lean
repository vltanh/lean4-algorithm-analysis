module
public import AlgorithmAnalysis.Graphs.Forests.SpanningCuts

/-!
# Strong exchange and the next distinct tree weight

To exchange an edge in two trees at once, color the cut it leaves
in one tree. If a crossing edge in the other tree cannot replace it
in both directions, toggling the colors on one side of that edge
removes a crossing without changing the original separation.
-/
@[expose] public section
namespace AlgorithmAnalysis.Spanning
open Finset
variable {n m : ℕ}

def swap (T : Edges m) (a e : Fin m) := insert e (T.erase a)
def gap (G : EdgeArray n m) (p : Fin m × Fin m) := G.w p.2 - G.w p.1

def Offer (G : EdgeArray n m) (T : Edges m) (a e : Fin m) :=
  a ∈ T ∧ G.w a < G.w e ∧ ∃ c, Cut G T a c ∧ c (G.x e) ≠ c (G.y e)

def crossings (G : EdgeArray n m) (T : Edges m) (c : Color n) :=
  T.filter fun e => c (G.x e) ≠ c (G.y e)

variable {G : EdgeArray n m} {T U : Edges m} {a e : Fin m} {c d : Color n}

theorem weight_swap (G : EdgeArray n m) (ha : a ∈ T) (he : e ∉ T) :
    weight G (swap T a e) = weight G T + gap G (a,e) := by
  rw [weight,swap,sum_insert (fun h => he (mem_of_mem_erase h)),weight,
    ← add_sum_erase _ G.w ha]
  unfold gap
  dsimp
  omega

theorem parity (w x y z : Bool) : ((w == x) = (y == z)) ↔ (w = y ↔ x = z) := by
  cases w <;> cases x <;> cases y <;> cases z <;> decide

theorem Cut.same (hc : Cut G T a c) (hd : Cut G T a d) (t : Tree G T) (i j : Fin n) :
    c i = c j ↔ d i = d j := by
  apply (parity _ _ _ _).mp
  apply t.connected (fun v => c v == d v) _ i j
  intro b hb
  apply (parity _ _ _ _).mpr
  by_cases e : b = a
  · subst b
    exact iff_of_false hc.apart hd.apart
  · have mem := mem_erase.mpr ⟨e,hb⟩
    exact iff_of_true (hc.quiet _ mem) (hd.quiet _ mem)

theorem Cut.swap (hc : Cut G T a c) (t : Tree G T) (ha : a ∈ T) (he : e ∉ T)
    (apart : c (G.x e) ≠ c (G.y e)) : Tree G (swap T a e) := by
  constructor
  · rw [Spanning.swap,card_insert_of_notMem (fun h => he (mem_of_mem_erase h)),
      card_erase_add_one ha,t.size]
  · intro d hd
    have rest : Quiet G (T.erase a) d :=
      fun b hb => hd _ (mem_insert_of_mem hb)
    have eq : d (G.x a) = d (G.y a) := by
      by_contra bad
      exact apart ((hc.same ⟨rest,bad⟩ t _ _).mpr (hd _ (mem_insert_self _ _)))
    apply t.connected
    intro b hb
    by_cases same : b = a
    · exact same.symm ▸ eq
    · exact rest _ (mem_erase.mpr ⟨same,hb⟩)

theorem Offer.spec (h : Offer G T a e) (t : Tree G T) :
    Tree G (swap T a e) ∧ weight G T < weight G (swap T a e) ∧
      weight G (swap T a e) = weight G T + gap G (a,e) := by
  obtain ⟨ha,lt,c,hc,cross⟩ := h
  have ne : e ≠ a := by rintro rfl; exact lt_irrefl _ lt
  have he : e ∉ T := fun k => cross (hc.quiet _ (mem_erase.mpr ⟨ne,k⟩))
  refine ⟨hc.swap t ha he cross,?_,weight_swap G ha he⟩
  rw [weight_swap G ha he]
  simp [gap,lt]

theorem common (t : Tree G T) {c : Color n} (sep : c (G.x e) ≠ c (G.y e)) :
    ∃ a ∈ T, c (G.x a) ≠ c (G.y a) ∧ ∃ d, Cut G T a d ∧ d (G.x e) ≠ d (G.y e) := by
  have ne : ¬ Quiet G T c := fun h => sep (t.connected _ h _ _)
  unfold Quiet at ne
  push Not at ne
  obtain ⟨b,hb,diff⟩ := ne
  obtain ⟨d,cut⟩ := t.cut hb
  by_cases ok : d (G.x e) = d (G.y e)
  · let u : Color n := fun v => c v == d v
    have clear : u (G.x b) = u (G.y b) :=
      (parity _ _ _ _).mpr (iff_of_false diff cut.apart)
    have only (i : Fin m) (hi : i ∈ T) (cross : u (G.x i) ≠ u (G.y i)) :
        c (G.x i) ≠ c (G.y i) := by
      have ib : i ≠ b := by rintro rfl; exact cross clear
      exact fun bad => cross ((parity _ _ _ _).mpr (iff_of_true bad
        (cut.quiet _ (mem_erase.mpr ⟨ib,hi⟩))))
    have fewer : (crossings G T u).card < (crossings G T c).card := by
      apply card_lt_card
      apply (ssubset_iff_of_subset _).mpr
      · exact ⟨b,mem_filter.mpr ⟨hb,diff⟩,fun h => (mem_filter.mp h).2 clear⟩
      · intro i hi
        have hi' := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi'.1,only i hi'.1 hi'.2⟩
    have still : u (G.x e) ≠ u (G.y e) :=
      fun eq => sep (((parity _ _ _ _).mp eq).mpr ok)
    obtain ⟨a,ha,hca,hd⟩ := common t still
    exact ⟨a,ha,only _ ha hca,hd⟩
  · exact ⟨b,hb,diff,d,cut,ok⟩
termination_by (crossings G T c).card

theorem exchange (t : Tree G T) (u : Tree G U) (he : e ∈ U) (out : e ∉ T) :
    ∃ a ∈ T, a ∉ U ∧ Tree G (swap T a e) ∧ Tree G (swap U e a) ∧
      ∃ c, Cut G T a c ∧ c (G.x e) ≠ c (G.y e) := by
  obtain ⟨c,hc⟩ := u.cut he
  obtain ⟨a,ha,ca,d,hd,de⟩ := common t hc.apart
  have ne : a ≠ e := by rintro rfl; exact out ha
  have more : a ∉ U := fun h => ca (hc.quiet _ (mem_erase.mpr ⟨ne,h⟩))
  exact ⟨a,ha,more,hd.swap t ha out de,hc.swap u he more ca,d,hd,de⟩

/-- Exchanges of equal weight reduce the difference in edge sets. The
first strict exchange costs at most the competitor's entire premium. -/
theorem Minimum.strict (opt : Minimum G T) {U : Edges m} (u : Tree G U) (gt : weight G T < weight G U) :
    ∃ a e, Offer G T a e ∧ weight G (swap T a e) ≤ weight G U := by
  have diff : ¬ U ⊆ T := by
    intro le
    have eq := eq_of_subset_of_card_le le (by have := opt.1.size; have := u.size; omega)
    exact ne_of_lt gt (congrArg _ eq.symm)
  obtain ⟨e,he,out⟩ := not_subset.mp diff
  obtain ⟨a,ha,na,left,right,cut⟩ := exchange opt.1 u he out
  have low := opt.2 _ left
  have high := opt.2 _ right
  have l := weight_swap G ha out
  have r := weight_swap G he na
  simp only [gap] at l r
  by_cases cost : G.w a < G.w e
  · exact ⟨a,e,⟨ha,cost,cut⟩,by omega⟩
  · have lt : weight G T < weight G (swap U e a) := by omega
    have fewer : (swap U e a \ T).card < (U \ T).card := by
      apply card_lt_card
      apply (ssubset_iff_of_subset _).mpr
      · exact ⟨e,mem_sdiff.mpr ⟨he,out⟩,by simp [swap,show e ≠ a by rintro rfl; exact na he]⟩
      · intro i hi
        obtain ⟨inside,outside⟩ := mem_sdiff.mp hi
        rcases mem_insert.mp inside with rfl|rest
        · exact False.elim (outside ha)
        · exact mem_sdiff.mpr ⟨mem_of_mem_erase rest,outside⟩
    obtain ⟨x,y,ok,le⟩ := opt.strict right lt
    exact ⟨x,y,ok,by omega⟩
termination_by (U \ T).card

end AlgorithmAnalysis.Spanning
