module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp

@[expose] public section
/-! Dinic phases with a current incoming arc at each vertex. Search starts
at the sink. A failed recursive descent retires its arc for the rest of
the phase. The proof permits any order within each adjacency row. -/
namespace AlgorithmAnalysis.Blocking
open Flow Finset
variable {n : ℕ} {c f g h : Mat n} {s t x y : Fin n} {d : Dist n}
abbrev Rows (n : ℕ) := Finset (Fin n × Fin n)

def Arc (c f : Mat n) (d : Dist n) (x y : Fin n) :=
  d y = d x + 1 ∧ f x y < c x y
instance (c f : Mat n) (d : Dist n) (x y : Fin n) : Decidable (Arc c f d x y) := by
  unfold Arc; infer_instance

inductive Path (c f : Mat n) (d : Dist n) (s : Fin n) : Fin n → Prop
  | base : Path c f d s s
  | add {i j : Fin n} : Path c f d s i → Arc c f d i j → Path c f d s j

def Covers (c f : Mat n) (d : Dist n) (s : Fin n) (q : Rows n) :=
  ∀ i j, Path c f d s i → Arc c f d i j → (i,j) ∈ q
def openEdges (c f : Mat n) (d : Dist n) :=
  (support c).filter fun e => Arc c f d e.1 e.2

theorem supported (F : Feasible c s t f) (e : Arc c f d x y) :
    (x,y) ∈ support c := by
  obtain ⟨u,v⟩ := e
  have := (F.1 x y).1
  have := (F.1 y x).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change x≠y
    intro a; subst y; omega
  · dsimp; omega

/-- One DFS attempt. The cost counts the terminating test and up to
two arc events on descent and return, including any residual update. -/
inductive Find (c f : Mat n) (d : Dist n) (s : Fin n) :
    Fin n → ℤ → Rows n → ℤ → Mat n → Rows n → ℕ → Prop
  | root {l q} : Find c f d s s l q l f q 1
  | empty {i l q} : i≠s → (∀ j, (j,i) ∉ q) → Find c f d s i l q 0 f q 1
  | skip {i j l q w g r a} : i≠s → (j,i) ∈ q → ¬Arc c f d j i →
      Find c f d s i l (q.erase (j,i)) w g r a → Find c f d s i l q w g r (a+1)
  | dead {i j l q u w g r a b} : i≠s → (j,i) ∈ q → Arc c f d j i →
      Find c f d s j (min l (c j i-f j i)) q 0 f u a →
      Find c f d s i l (u.erase (j,i)) w g r b → Find c f d s i l q w g r (a+b+2)
  | hit {i j l q w g r a} : i≠s → (j,i) ∈ q → Arc c f d j i →
      Find c f d s j (min l (c j i-f j i)) q w g r a →
      0 < w → Find c f d s i l q w (push g j i w) r (a+2)

variable {l w : ℤ} {q r : Rows n} {a : ℕ}

theorem delete (u : Covers c f d s q) (e : ¬Path c f d s y ∨ ¬Arc c f d y x) :
    Covers c f d s (q.erase (y,x)) := by
  intro i j p b
  refine mem_erase.mpr ⟨?_,u i j p b⟩
  intro h
  cases h
  tauto

structure Found (c f : Mat n) (d : Dist n) (s x : Fin n) (l : ℤ)
    (q : Rows n) (w : ℤ) (g : Mat n) (r : Rows n) (a : ℕ) : Prop where
  sub : r ⊆ q
  saved : Covers c f d s r
  price : a + 3*r.card ≤ 3*q.card+1+(if 0<w then 2*d x else 0)
  result : (w=0 ∧ g=f ∧ ¬Path c f d s x) ∨ Progress c f d s x l w g

theorem preserve (a1 : Find c f d s x l q w g r a) {i j : Fin n}
    (m : (i,j) ∈ q) (b : d x < d j) : (i,j) ∈ r := by
  induction a1 with
  | root | empty => exact m
  | skip _ _ _ _ ih => exact ih (mem_erase.mpr ⟨by rintro h; cases h; omega,m⟩) b
  | dead _ _ e _ _ ih1 ih2 =>
    exact ih2 (mem_erase.mpr ⟨by rintro h; cases h; omega,ih1 m (by have := e.1; omega)⟩) b
  | hit _ _ e _ _ ih => exact ih m (by have := e.1; omega)

theorem search (F : Feasible c s t f) (p : 0 < l) (u : Covers c f d s q)
    (a1 : Find c f d s x l q w g r a) : Found c f d s x l q w g r a := by
  induction a1 with
  | root =>
    exact ⟨Subset.rfl,u,by omega,.inr ⟨p,le_rfl,F.1,by simp,by intro i; simp,.inl rfl⟩⟩
  | empty ne no =>
    refine ⟨Subset.rfl,u,by omega,.inl ⟨rfl,rfl,?_⟩⟩
    intro h
    cases h with
    | base => contradiction
    | add a e => exact no _ (u _ _ a e)
  | @skip i j l q w g r a ne m e _ ih =>
    obtain ⟨v,b,k,d⟩ := ih p (delete u (.inr e))
    have := card_erase_add_one m
    exact ⟨v.trans (erase_subset _ _),b,by omega,d⟩
  | @dead i j l q v w g r a b ne m e _ _ h1 h2 =>
    obtain ⟨sub,save,cost,res⟩ := h1 (lt_min p (sub_pos.mpr e.2)) u
    have no : ¬Path c f d s j := res.elim (fun h => h.2.2) (fun h => False.elim (lt_irrefl _ h.pos))
    obtain ⟨sub2,save2,k,res2⟩ := h2 p (delete save (.inl no))
    simp only [lt_self_iff_false,ite_false] at cost
    refine ⟨sub2.trans ((erase_subset _ _).trans sub),save2,?_,res2⟩
    have keep : (j,i) ∈ v := by
      exact preserve ‹Find c f d s j (min l (c j i-f j i)) q 0 f v a› m (by have := e.1; omega)
    have := card_erase_add_one keep
    omega
  | @hit i j l q w g r a ne m e _ pos ih =>
    obtain ⟨sub,save,cost,res⟩ := ih (lt_min p (sub_pos.mpr e.2)) u
    have pr := res.resolve_left (fun h => (ne_of_gt pos) h.1)
    have := e.1
    exact ⟨sub,save,by simp only [ite_eq_left pos] at cost ⊢; omega,.inr (Flow.extend F e.1 pr)⟩


theorem possible {l : ℤ} {q : Rows n} (F : Feasible c s t f) (x : Fin n) (p : 0 < l) (u : Covers c f d s q) :
    ∃ w g r a, Find c f d s x l q w g r a := by
  by_cases e : x=s
  · subst x; exact ⟨_,_,_,_,.root⟩
  by_cases b : ∃ y, (y,x) ∈ q
  · obtain ⟨y,m⟩ := b
    by_cases z : Arc c f d y x
    · have pos := lt_min p (sub_pos.mpr z.2)
      obtain ⟨w,g,r,a,h⟩ := possible F y pos u
      have v := search F pos u h
      rcases v.result with ⟨ew,eg,no⟩|pr
      · subst w g
        have keep := preserve h m (by have := z.1; omega)
        have sub := card_le_card v.sub
        obtain ⟨w,g,q',b,h2⟩ := possible F x p (delete (x:=x) v.saved (.inl no))
        exact ⟨_,_,_,_,.dead e m z h h2⟩
      exact ⟨_,_,_,_,.hit e m z h pr.pos⟩
    obtain ⟨w,g,r,a,h⟩ := possible F x p (delete u (.inr z))
    exact ⟨_,_,_,_,.skip e m z h⟩
  exact ⟨_,_,_,_,.empty e (not_exists.mp b)⟩
termination_by (q.card,d x)
decreasing_by
  · apply Prod.Lex.right; have := z.1; omega
  · apply Prod.Lex.left; have := card_erase_add_one keep; omega
  · apply Prod.Lex.left; have := card_erase_add_one m; omega

def Forward (d : Dist n) (f g : Mat n) := ∀ i j, f i j < g i j → d j = d i+1

theorem trans (a : Forward d f g) (b : Forward d g h) : Forward d f h := by
  intro i j e
  by_cases w : f i j < g i j
  · exact a i j w
  exact b i j (by omega)

theorem old (F : Feasible c s t f) (G : Feasible c s t g) (u : Forward d f g)
    (e : Arc c g d x y) : Arc c f d x y := by
  obtain ⟨h,l⟩ := e
  have := (F.1 x y).1
  have := (G.1 x y).1
  have := u y x
  exact ⟨h,by omega⟩

theorem retained (F : Feasible c s t f) (G : Feasible c s t g) (u : Forward d f g)
    (v : Covers c f d s q) : Covers c g d s q := by
  intro i j p e
  apply v _ _ _ (old F G u e)
  clear e
  induction p with
  | base => exact .base
  | add _ e ih => exact .add ih (old F G u e)

theorem top (F : Feasible c s t f) (st : s≠t) : 0 < delta c f s := by
  have A : Flow.Sep s t (fun i => i == s) := by simp [Flow.Sep,st.symm]
  unfold delta
  have := duality F A
  omega

theorem progress (F : Feasible c s t f) (st : s≠t) (z : Progress c f d s t (delta c f s) w g) :
    Feasible c s t g ∧ Forward d f g ∧ #(openEdges c g d) < #(openEdges c f d) := by
  have G : Feasible c s t g := by
    refine ⟨z.arc,fun i a b => ?_⟩
    simp [z.bal,a,b,F.2 i a b]
  have a : Forward d f g := fun i j e => (z.level i j e).1
  refine ⟨G,a,card_lt_card ⟨?_,?_⟩⟩
  · intro e m
    have u := mem_filter.mp m
    exact mem_filter.mpr ⟨u.1,old F G a u.2⟩
  · intro sub
    rcases z.full with u|⟨i,j,k,_,b,r⟩
    · have A : Flow.Sep s t (fun i => i == s) := by simp [Flow.Sep,st.symm]
      have := duality G A
      have l : div g s = div f s + w := by simp [z.bal,st]
      unfold delta at u; omega
    have v : Arc c f d i j := ⟨k,b⟩
    have m : (i,j) ∈ openEdges c f d := mem_filter.mpr ⟨supported F v,v⟩
    have e : g i j < c i j := (mem_filter.mp (sub m)).2.2
    omega

/-- A phase ends with the first failed attempt. -/
inductive Block (c : Mat n) (d : Dist n) (s t : Fin n) :
    Mat n → Rows n → Mat n → ℕ → ℕ → Prop
  | stop {f : Mat n} {q r : Rows n} {a : ℕ} : Find c f d s t (delta c f s) q 0 f r a → Block c d s t f q f 0 a
  | more {f g h : Mat n} {q r : Rows n} {w : ℤ} {a b k : ℕ} : Find c f d s t (delta c f s) q w g r a → 0 < w →
      Block c d s t g r h b k → Block c d s t f q h (b+1) (a+k)

theorem block_exists {f : Mat n} {q : Rows n} (F : Feasible c s t f) (st : s≠t) (u : Covers c f d s q) :
    ∃ g b k, Block c d s t f q g b k := by
  obtain ⟨w,g,r,a,h⟩ := possible F t (top F st) u
  have z := search F (top F st) u h
  rcases z.result with ⟨rfl,rfl,_⟩|p
  · exact ⟨_,_,_,.stop h⟩
  obtain ⟨G,m,b⟩ := progress F st p
  obtain ⟨v,i,j,k⟩ := block_exists G st (retained F G m z.saved)
  exact ⟨_,_,_,.more h p.pos k⟩
termination_by #(openEdges c f d)


variable {b k : ℕ}
theorem blocking (F : Feasible c s t f) (st : s≠t) (u : Covers c f d s q)
    (z : Block c d s t f q g b k) :
    Feasible c s t g ∧ Forward d f g ∧ ¬Path c g d s t ∧
      b ≤ #(openEdges c f d) ∧ k ≤ 3*q.card + 1 + b*(2*d t+1) := by
  induction z with
  | stop e =>
    have p := search F (top F st) u e
    have cost := p.price
    have no := p.result.resolve_right (fun g => lt_irrefl _ g.pos)
    exact ⟨F,fun _ _ h => False.elim (lt_irrefl _ h),no.2.2,Nat.zero_le _,by
      simp only [lt_self_iff_false,ite_false,Nat.zero_mul] at cost ⊢; omega⟩
  | more e pos _ ih =>
    have p := search F (top F st) u e
    have cost := p.price
    rw [ite_eq_left pos] at cost
    obtain ⟨G,m,v⟩ := progress F st (p.result.resolve_left (fun g => (ne_of_gt pos) g.1))
    obtain ⟨H,l,r,k',b'⟩ := ih G (retained F G m p.saved)
    exact ⟨H,trans m l,r,by omega,by rw [Nat.succ_mul _ (2*d t+1)]; omega⟩

theorem tied (F : Feasible c s t f) (G : Feasible c s t g)
    (u : Forward (dist c f s) f g) {j : ℕ} (a : dist c g s x = j)
    (e : dist c f s x = j) (b : j<n) : Path c g (dist c f s) s x := by
  induction j generalizing x with
  | zero => rw [zero_level e]; exact .base
  | succ j ih =>
    obtain ⟨y,h,r⟩ := from_level (finite a b)
    have dy := dist_eq h
    have m := levels_mono u (fun i j => (F.1 i j).1) (fun i j => (G.1 i j).1) y
    have l : dist c f s y = j := by
      by_cases w : f y x < c y x
      · have := residual_step (s:=s) w; omega
      have w1 := (F.1 x y).1
      have w2 := (G.1 x y).1
      have := u x y (by omega)
      omega
    exact .add (ih dy l (by omega)) ⟨by omega,r⟩

def perPhase (c : Mat n) := (2*n+4)*(support c).card + 1

theorem increase (F : Feasible c s t f) (st : s≠t) (a : dist c f s t < n)
    (p : Block c (dist c f s) s t f (support c) g b k) :
    Feasible c s t g ∧ dist c f s t < dist c g s t ∧
      b ≤ (support c).card ∧ k ≤ perPhase c := by
  obtain ⟨G,m,no,b1,cost⟩ := blocking F st (fun _ _ _ e => supported F e) p
  have b2 := b1.trans (card_le_card (filter_subset _ _))
  refine ⟨G,?_,b2,?_⟩
  · have l := levels_mono m (fun i j => (F.1 i j).1) (fun i j => (G.1 i j).1) t
    exact lt_of_le_of_ne l (fun h => no (tied F G m h.symm rfl a))
  · have h := Nat.mul_le_mul b2 (show 2*dist c f s t+1 ≤ 2*n+1 by omega)
    rw [Nat.mul_comm (support c).card] at h
    unfold perPhase
    rw [Nat.add_mul (2*n) 4,Nat.add_mul,Nat.one_mul] at *
    omega

/-- The outer run records successful phases and DFS events. Each
phase uses one BFS. A final BFS supplies the optimal cut. -/
inductive Run (c : Mat n) (s t : Fin n) : Mat n → Mat n → ℕ → ℕ → Prop
  | done {f : Mat n} : dist c f s t = n → Run c s t f f 0 0
  | next {f g h : Mat n} {a b k j : ℕ} :
      dist c f s t < n → Block c (dist c f s) s t f (support c) g b k →
      Run c s t g h a j → Run c s t f h (a+1) (k+j)

theorem complete {f : Mat n} (F : Feasible c s t f) (st : s≠t) :
    ∃ g b k, Run c s t f g b k := by
  by_cases a : dist c f s t < n
  · obtain ⟨g,b,k,z⟩ := block_exists F st
      (d:=dist c f s) (fun _ _ _ e => supported F e)
    have u := increase F st a z
    obtain ⟨h,i,j,w⟩ := complete u.1 st
    exact ⟨_,_,_,.next a z w⟩
  exact ⟨_,_,_,.done (le_antisymm (level_le _ _ _ _) (le_of_not_gt a))⟩
termination_by n-dist c f s t
decreasing_by have := u.2.1; omega

theorem scope (F : Feasible c s t f) (st : s≠t) (z : Run c s t f g b k) :
    Optimal c s t (answer c g s) ∧ b+dist c f s t ≤ n ∧ k ≤ b*perPhase c := by
  induction z with
  | done x => exact ⟨Flow.finish F x,by omega,by simp⟩
  | next a p _ ih =>
    obtain ⟨G,l,_,cost⟩ := increase F st a p
    obtain ⟨o,b1,k1⟩ := ih G
    exact ⟨o,by omega,by rw [Nat.succ_mul]; omega⟩

def work (c : Mat n) (b k : ℕ) := (b+1)*(n+(support c).card)+k

theorem dinic (nn : ∀ i j, 0 ≤ c i j) (st : s ≠ t)
    (z : Run c s t (fun _ _ => 0) g b k) :
    Optimal c s t (answer c g s) ∧ b ≤ n-1 ∧
      work c b k ≤ n*(n+(support c).card)+(n-1)*perPhase c := by
  obtain ⟨o,h,u⟩ := scope (by simp [Feasible,div,nn]) st z
  have p : dist c (fun _ _ => 0) s t ≠ 0 := fun h => st (zero_level h).symm
  exact ⟨o,by omega,Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (u.trans (Nat.mul_le_mul_right _ (by omega)))⟩

end AlgorithmAnalysis.Blocking
