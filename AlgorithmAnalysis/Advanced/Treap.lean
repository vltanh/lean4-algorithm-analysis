module
public import AlgorithmAnalysis.Advanced.MinHash
public import AlgorithmAnalysis.Advanced.NutsBolts

/-! Count the ancestors on the Cartesian-tree search for a missing key.
The two lists are in inward order: increasing on the left, decreasing
on the right. A root prunes its own side through the root key. During
insertion we rotate up from the bottom until reaching a higher priority.
Smaller priority numbers are better. -/
@[expose] public section
namespace AlgorithmAnalysis.Treap
open Finset MinHash PivotMean
open scoped Classical
variable {K : Type} [LinearOrder K] [Fintype K]

/-- Cartesian-tree descent, with only the traversed child retained.
At each step the global minimum priority is the root. -/
inductive Search (p : Equiv.Perm K) : List K → List K → List K → Prop
  | done : Search p [] [] []
  | lower {a x b r t} (h : ∀ y ∈ (a++x::b)++r, p x ≤ p y)
      (u : Search p b r t) : Search p (a++x::b) r (x::t)
  | upper {a x b l t} (h : ∀ y ∈ l++(a++x::b), p x ≤ p y)
      (u : Search p l b t) : Search p l (a++x::b) (x::t)

omit [Fintype K] in
theorem exists_path (p : Equiv.Perm K) (l r : List K) : ∃ t, Search p l r t := by
  by_cases h : (l++r).toFinset.Nonempty
  · obtain ⟨x,hx,w⟩ := exists_min_image _ p h
    simp only [List.mem_toFinset,List.mem_append] at hx w
    rcases hx with a|a
    · obtain ⟨u,v,e⟩ := List.mem_iff_append.mp a
      obtain ⟨t,z⟩ := exists_path p v r
      subst l
      exact ⟨_,.lower (by simpa only [List.mem_append] using w) z⟩
    · obtain ⟨u,v,e⟩ := List.mem_iff_append.mp a
      obtain ⟨t,z⟩ := exists_path p l v
      subst r
      exact ⟨_,.upper (by simpa only [List.mem_append] using w) z⟩
  · have e := not_nonempty_iff_eq_empty.mp h
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨_,.done⟩
termination_by l.length+r.length
decreasing_by all_goals subst_vars; simp; omega

def promote (p : Equiv.Perm K) (k : K) : List K → ℕ × ℕ
  | [] => (0,0)
  | x::t =>
    let z := promote p k t
    if z.1=0 ∧ p k < p x then (0,z.2+1) else (z.1+1,z.2)

noncomputable def records (p : Equiv.Perm K) (extra : Finset K) : List K → ℕ
  | [] => 0
  | x::l => (if wins ((x::l).toFinset ∪ extra) p x then 1 else 0) + records p extra l

theorem prune (p : Equiv.Perm K) (s : Finset K) (a b : List K) (x : K)
    (h : ∀ y ∈ a++x::b, p x ≤ p y) (nd : (a++x::b).Nodup) :
    records p s (a++x::b) = (if ∀ y ∈ s, p x ≤ p y then 1 else 0) + records p s b := by
  induction a with
  | nil =>
    have eq : wins ((x::b).toFinset ∪ s) p x ↔ ∀ y ∈ s, p x ≤ p y := by
      refine ⟨fun z y hy => z.2 _ (mem_union_right _ hy),fun z => ⟨by simp,?_⟩⟩
      exact fun y hy => (mem_union.mp hy).elim
        (fun u => h y (List.mem_toFinset.mp u)) (z y)
    rw [List.nil_append,records,if_congr eq rfl rfl]
  | cons y a ih =>
    rw [List.cons_append] at h nd ⊢
    have ne : y ≠ x := by
      rintro rfl
      exact (List.nodup_cons.mp nd).1 (by simp)
    have fail : ¬wins ((y::(a++x::b)).toFinset ∪ s) p y :=
      fun w => ne (p.injective (le_antisymm (w.2 x (by simp)) (h y (by simp))))
    rw [records,ite_eq_right fail,zero_add]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (List.nodup_cons.mp nd).2

omit [Fintype K] in
theorem out (p : Equiv.Perm K) (k : K) (l : List K) (h : ∀ x ∈ l, p k < p x) :
    records p {k} l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have u : ¬ wins ((x::l).toFinset ∪ {k}) p x :=
      fun w => (h x (by simp)).not_ge (w.2 k (by simp))
    rw [records,ite_eq_right u,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),zero_add]


noncomputable def both (p : Equiv.Perm K) (s : Finset K) (l r : List K) :=
  records p s l + records p s r

theorem account (p : Equiv.Perm K) (k : K) (l r t : List K) (h : Search p l r t)
    (a : l.Nodup) (b : r.Nodup) :
    (promote p k t).1 = both p {k} l r ∧
    (promote p k t).1 + (promote p k t).2 = both p ∅ l r ∧
    t.length = both p ∅ l r := by
  induction h with
  | done => simp [promote,both,records]
  | @lower u x v r t h z ih =>
    have d := (List.nodup_append.mp a).2.1
    have w (y : K) (hy : y ∈ u++x::v) := h y (List.mem_append_left _ hy)
    obtain ⟨i,j,m⟩ := ih (List.nodup_cons.mp d).2 b
    unfold both at *
    rw [prune p {k} _ _ _ w a,prune p ∅ _ _ _ w a,promote]
    by_cases e : p k < p x
    · have g := out p k v (fun y hy => e.trans_le (h y (by simp [hy])))
      have f := out p k r (fun y hy => e.trans_le (h y (by simp [hy])))
      have q : (promote p k t).1 = 0 := by omega
      simp [e,q,g,f,e.not_ge]
      omega
    · simp [e,le_of_not_gt e]
      omega
  | @upper u x v l t h z ih =>
    have d := (List.nodup_append.mp b).2.1
    have w (y : K) (hy : y ∈ u++x::v) := h y (List.mem_append_right _ hy)
    obtain ⟨i,j,m⟩ := ih a (List.nodup_cons.mp d).2
    unfold both at *
    rw [prune p {k} _ _ _ w b,prune p ∅ _ _ _ w b,promote]
    by_cases e : p k < p x
    · have g := out p k l (fun y hy => e.trans_le (h y (by simp [hy])))
      have f := out p k v (fun y hy => e.trans_le (h y (by simp [hy])))
      have q : (promote p k t).1 = 0 := by omega
      simp [e,q,g,f,e.not_ge]
      omega
    · simp [e,le_of_not_gt e]
      omega

noncomputable def mean (f : Equiv.Perm K → ℕ) : ℚ :=
  (∑ p, (f p:ℚ)) / Fintype.card (Equiv.Perm K)

theorem add_mean (f g : Equiv.Perm K → ℕ) :
    mean (fun p => f p+g p) = mean f + mean g := by
  simp [mean,sum_add_distrib,add_div]

theorem uniform (s : Finset K) (x : K) (hx : x ∈ s) :
    mean (fun p => if wins s p x then 1 else 0) = 1/(s.card:ℚ) := by
  have h := mass s s x hx (fun _ z => z)
  have all (p : Equiv.Perm K) : ∃ y ∈ s, wins s p y := by
    obtain ⟨y,m,v⟩ := exists_min_image s p ⟨x,hx⟩
    exact ⟨y,m,m,v⟩
  simp only [all,ite_true] at h
  simp at h
  have a : 0 < s.card := card_pos.mpr ⟨x,hx⟩
  have b : 0 < Fintype.card (Equiv.Perm K) := Fintype.card_pos
  rw [mean,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm,← Nat.cast_sum]
  exact_mod_cast h.symm

theorem record_mean (s : Finset K) (l : List K) (nd : l.Nodup) (dis : ∀ y ∈ l, y ∉ s) :
    mean (fun p => records p s l) = harmonic (s.card+l.length) - harmonic s.card := by
  induction l with
  | nil => simp [mean,records]
  | cons x l ih =>
    have u := List.nodup_cons.mp nd
    have xmem : x ∈ (x::l).toFinset ∪ s := by simp
    have sub : Disjoint (x::l).toFinset s :=
      disjoint_left.mpr fun y hy => dis y (List.mem_toFinset.mp hy)
    simp only [records]
    rw [add_mean,uniform _ _ xmem,ih u.2 (fun y hy => dis y (by simp [hy])),
      card_union_of_disjoint sub,List.toFinset_card_of_nodup nd,List.length_cons,
      Nat.add_comm (l.length+1) s.card,← Nat.add_assoc,harmonic,Nat.cast_succ]
    ring


theorem exact (l r : List K) (k : K) (nd : l.Nodup) (nr : r.Nodup)
    (a : k ∉ l) (b : k ∉ r) (path : Equiv.Perm K → List K)
    (h : ∀ p, Search p l r (path p)) :
    let d := mean (fun p => (promote p k (path p)).1)
    let z := mean (fun p => (promote p k (path p)).2)
    let u := mean (fun p => (path p).length)
    u = harmonic l.length + harmonic r.length ∧
    d = harmonic (l.length+1) + harmonic (r.length+1) - 2 ∧
    z = 2 - 1/((l.length:ℚ)+1) - 1/((r.length:ℚ)+1) ∧
    z < 2 ∧ u ≤ Nat.log 2 l.length + (Nat.log 2 r.length:ℚ) + 2 := by
  have mass (s : Finset K) (f : Equiv.Perm K → ℕ)
      (e : ∀ p, f p = both p s l r)
      (u : ∀ x ∈ l, x ∉ s) (v : ∀ x ∈ r, x ∉ s) :
      mean f = harmonic (s.card+l.length) - harmonic s.card +
        (harmonic (s.card+r.length) - harmonic s.card) := by
    rw [funext e,show (fun p => both p s l r) = (fun p => records p s l + records p s r)
      from rfl,add_mean,record_mean _ _ nd u,record_mean _ _ nr v]
  have cl (p) := account p k l r (path p) (h p) nd nr
  have u := mass ∅ (fun p => (path p).length) (fun p => (cl p).2.2) (by simp) (by simp)
  have c := mass ∅ (fun p => (promote p k (path p)).1 + (promote p k (path p)).2)
    (fun p => (cl p).2.1) (by simp) (by simp)
  have d := mass {k} (fun p => (promote p k (path p)).1) (fun p => (cl p).1)
    (by intro x hx he; exact a ((mem_singleton.mp he) ▸ hx))
    (by intro x hx he; exact b ((mem_singleton.mp he) ▸ hx))
  rw [add_mean] at c
  simp [harmonic] at u c
  simp only [card_singleton,Nat.add_comm 1,harmonic] at d
  norm_num at d
  dsimp only
  refine ⟨u,?_,?_,?_,?_⟩
  · simp only [harmonic,one_div]
    linarith
  · simp only [one_div]; linarith
  · have f : (0:ℚ) < 1/((l.length:ℚ)+1) := by positivity
    have g : (0:ℚ) < 1/((r.length:ℚ)+1) := by positivity
    simp only [one_div] at f g
    linarith
  · linarith [NutsBolts.harmonic_bound l.length,NutsBolts.harmonic_bound r.length]

end AlgorithmAnalysis.Treap
