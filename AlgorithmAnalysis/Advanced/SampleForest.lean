module
public import AlgorithmAnalysis.Graphs.Forests.Kruskal
public import AlgorithmAnalysis.Advanced.Boruvka
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-! Karger--Klein--Tarjan. Edge identifiers are in increasing weight
order with ties broken once globally. The order is a mathematical
indexing convention, not a sorting phase of the algorithm. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.SampleForest
open Finset Forest
open scoped Classical
variable {n m : ℕ} {G : EdgeArray n m} {f : Lab n} {s t r : Finset (Fin m)} {i j : Fin m}

abbrev Color (n : ℕ) := Fin n → Bool
def respects (f : Lab n) (p : Color n) := ∀ a b, f a=f b → p a=p b
def crosses (G : EdgeArray n m) (p : Color n) (e : Fin m) := p (G.x e) ≠ p (G.y e)
def Light (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) (e : Fin m) :=
  ∃ p, respects f p ∧ crosses G p e ∧ ∀ j∈s, j<e → ¬ crosses G p j

def msf (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) := s.filter (Light G f s)
def keep (G : EdgeArray n m) (f : Lab n) (s r : Finset (Fin m)) :=
  s.filter (Light G f (msf G f r))

theorem first (p : Color n) (l : respects f p) (h : i∈s) (e : crosses G p i) :
    ∃ j∈msf G f s, j ≤ i ∧ crosses G p j := by
  let z := s.filter (crosses G p)
  have u : z.Nonempty := ⟨i,mem_filter.mpr ⟨h,e⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp (min'_mem z u)
  refine ⟨_,mem_filter.mpr ⟨a,p,l,b,fun k t w d => ?_⟩,min'_le _ i (mem_filter.mpr ⟨h,e⟩),b⟩
  exact w.not_ge (min'_le z _ (mem_filter.mpr ⟨t,d⟩))

theorem thinner (u : t⊆s) (h : Light G f s i) : Light G f t i := by
  obtain ⟨p,a,b,r⟩ := h
  exact ⟨p,a,b,fun j l => r _ (u l)⟩

theorem certificate (l : msf G f s ⊆ t) (e : Light G f t i) : Light G f s i := by
  obtain ⟨p,a,b,u⟩ := e
  refine ⟨p,a,b,fun j h d g => ?_⟩
  obtain ⟨k,r,v,z⟩ := first p a h g
  exact u k (l r) (v.trans_lt d) z

theorem filter (h : r⊆s) : msf G f (keep G f s r) = msf G f s := by
  have a : keep G f s r ⊆ s := filter_subset _ _
  have l : msf G f s ⊆ keep G f s r := by
    intro i b
    obtain ⟨u,v⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨u,thinner ((filter_subset _ r).trans h) v⟩
  ext i
  exact ⟨fun z => mem_filter.mpr ⟨a (mem_filter.mp z).1,certificate l (mem_filter.mp z).2⟩,
    fun z => mem_filter.mpr ⟨l z,thinner a (mem_filter.mp z).2⟩⟩

theorem merged (p : Color n) :
    respects (merge G f i) p ↔ respects f p ∧ ¬crosses G p i := by
  constructor
  · intro l
    exact ⟨fun a b h => l _ _ (by simp [merge,h]),fun h => h (l _ _ (by simp [merge]))⟩
  rintro ⟨u,v⟩ a b h
  have e : p (G.x i)=p (G.y i) := not_not.mp v
  simp only [merge,cache_at] at h
  split at h <;> split at h
  · next x y => exact (u _ _ x).trans (u _ _ y).symm
  · next x _ => exact (u _ _ x).trans (e.symm.trans (u _ _ h))
  · next _ y => exact (u _ _ h).trans (e.trans (u _ _ y).symm)
  exact u _ _ h

theorem contract (e : i∈msf G f s) : msf G (merge G f i) s = (msf G f s).erase i := by
  obtain ⟨_,p,u,b,w⟩ := mem_filter.mp e
  ext j
  rw [mem_erase]
  constructor
  · intro l
    obtain ⟨r,q,t,h,a⟩ := mem_filter.mp l
    obtain ⟨z,y⟩ := (merged q).mp t
    exact ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨r,q,z,h,a⟩⟩
  rintro ⟨ne,v⟩
  obtain ⟨r,q,t,h,a⟩ := mem_filter.mp v
  refine mem_filter.mpr ⟨r,?_⟩
  by_cases z : crosses G q i
  · have g : j < i := lt_of_not_ge (fun l => a i (mem_filter.mp e).1
      (lt_of_le_of_ne l (Ne.symm ne)) z)
    let c := fun x => xor (q x) (p x)
    have H (k : Fin m) (l : k∈s) (f : k≤j) : crosses G c k ↔ crosses G q k := by
      have d : p (G.x k)=p (G.y k) := not_not.mp (w k l (f.trans_lt g))
      unfold crosses c; rw [d]; cases p (G.y k) <;> simp
    refine ⟨c,(merged _).mpr ⟨fun x y k => by unfold c; rw [u x y k,t x y k],?_⟩,
      (H j r le_rfl).mpr h,fun k l d v => a k l d ((H _ l d.le).mp v)⟩
    unfold crosses at z b ⊢; unfold c
    cases A : q (G.x i) <;> cases B : q (G.y i) <;>
      cases C : p (G.x i) <;> cases D : p (G.y i) <;> simp [A,B,C,D] at z b ⊢
  exact ⟨q,(merged _).mpr ⟨t,z⟩,h,a⟩

theorem scan_order (l : List (Fin m)) (p : l.Pairwise (· < ·)) (f : Lab n) :
    (scan G l f).2.toFinset = msf G f l.toFinset := by
  induction l generalizing f with
  | nil => ext; rw [msf,Finset.mem_filter]; simp [scan]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp p
    rw [scan,List.toFinset_cons]
    split
    next h =>
      rw [ih b]
      ext j
      simp only [msf,mem_filter,mem_insert]
      constructor
      · rintro ⟨q,c,u,g,r⟩
        exact ⟨.inr q,c,u,g,fun k e w => by
          rcases mem_insert.mp e with rfl|e
          · exact fun z => z (u _ _ h)
          exact r _ e w⟩
      rintro ⟨e,c,u,g,r⟩
      exact ⟨e.resolve_left (by rintro rfl; exact g (u _ _ h)),c,u,g,
        fun k d => r k (mem_insert_of_mem d)⟩
    next h =>
      let c := fun x => decide (f x=f (G.x i))
      have R : respects f c := fun x y e => by simp [c,e]
      have C : crosses G c i := by simp [crosses,c,Ne.symm h]
      have e : i ∈ msf G f (insert i l.toFinset) := by
        refine mem_filter.mpr ⟨mem_insert_self _ _,c,R,C,?_⟩
        intro j u v
        rcases mem_insert.mp u with rfl|m
        · omega
        exact ((a _ (List.mem_toFinset.mp m)).asymm v).elim
      have w : msf G (merge G f i) (insert i l.toFinset) = msf G (merge G f i) l.toFinset := by
        ext j
        simp only [msf,mem_filter,mem_insert]
        constructor
        · rintro ⟨d,c,u,g,r⟩
          exact ⟨d.resolve_left (by rintro rfl; exact (merged _ |>.mp u).2 g),c,u,g,
            fun k d => r k (mem_insert_of_mem d)⟩
        rintro ⟨d,c,u,g,r⟩
        exact ⟨.inr d,c,u,g,fun k m v => by
          rcases mem_insert.mp m with rfl|m
          · exact (merged _ |>.mp u).2
          exact r _ m v⟩
      simp only [List.toFinset_cons,ih b,← w,contract e,insert_erase e]


theorem size (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :
    (msf G f s).card ≤ rank f-1 := by
  have p := scan_order (G:=G) _ s.sortedLT_sort.pairwise f
  rw [sort_toFinset] at p
  rw [← p]
  apply (List.toFinset_card_le _).trans
  have v := (scan_spec G (s.sort) f).2.2.2.1
  by_cases e : n=0
  · subst n; simp [rank] at v ⊢; omega
  have z : 0<rank (scan G (s.sort) f).1 := card_pos.mpr
    ⟨_,mem_image_of_mem _ (mem_univ (⟨0,by omega⟩ : Fin n))⟩
  omega

theorem agrees (G : EdgeArray n m)
    (o : (ordered G).Pairwise (· < ·)) :
    (kruskal G).toFinset = msf G id univ ∧ Spanning G (kruskal G) ∧
    ∀ q, Spans G q → ∀ z, heavy G z (kruskal G) ≤ heavy G z q := by
  have e : (ordered G).toFinset=univ := by
    have p : (ordered G).Perm (List.finRange m) := List.mergeSort_perm _ _
    exact eq_univ_of_forall fun i => List.mem_toFinset.mpr (p.mem_iff.mpr (List.mem_finRange _))
  exact ⟨by rw [kruskal,scan_order _ o,e],minimum G⟩

abbrev Val (m : ℕ) := Finset (Fin m) → ℝ

def draw (p : ℝ) (F : Val m) : List (Fin m) → Val m
  | [],s => F s
  | i::l,s => p * draw p F l (insert i s) + (1-p)*draw p F l s

variable {p : ℝ} {F : Val m} {l : List (Fin m)}

theorem bound (a : 0≤p) (b : p≤1) {A : ℝ} (e : ∀ t, F t≤A)
    (l : List (Fin m)) (s : Finset (Fin m)) : draw p F l s ≤ A := by
  induction l generalizing s with
  | nil => exact e _
  | cons i l ih =>
    rw [draw]
    nlinarith [mul_le_mul_of_nonneg_left (ih (insert i s)) a,
      mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr b)]

theorem exchange (p : ℝ) (s : Finset (Fin m)) (F : Fin m → Val m)
    (l : List (Fin m)) (t : Finset (Fin m)) :
    draw p (fun r => ∑ i∈s, F i r) l t = ∑ i∈s, draw p (F i) l t := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih => simp only [draw,ih,mul_sum,sum_add_distrib]

theorem coin (p : ℝ) (d : ∀ s, F (insert i s)=F s) (u : i∈l) (v : l.Nodup) (e : i∉s) :
    draw p (fun t => if i∈t then F t else 0) l s = p * draw p F l s := by
  induction l generalizing s with
  | nil => simp at u
  | cons j l ih =>
    rw [draw,draw]
    rcases List.mem_cons.mp u with rfl|r
    · have q := v.notMem
      have o (l : List (Fin m)) (q : i∉l) (s : Finset (Fin m)) (e : i∉s) :
          draw p (fun t => if i∈t then F t else 0) l s=0 ∧
          draw p (fun t => if i∈t then F t else 0) l (insert i s) = draw p F l s ∧
          draw p F l (insert i s) = draw p F l s := by
        induction l generalizing s with
        | nil => simp [draw,d,e]
        | cons k l ih =>
          simp at q
          have t := ih q.2 s e
          have y := ih q.2 (insert k s) (by simp [e,q.1])
          simp only [draw,insert_comm k i,t.1,t.2.1,t.2.2,y.1,y.2.1,y.2.2]
          simp
      obtain ⟨x,y,z⟩ := o l q s e
      rw [x,y,z]; ring
    rw [ih r v.of_cons (by simp [e,show i≠j from fun z => v.notMem (z ▸ r)]),ih r v.of_cons e]
    ring

theorem light_iff : Light G f (msf G f r) i ↔ Light G f r i :=
  ⟨certificate (Subset.refl _),thinner (filter_subset _ _)⟩

theorem stable : Light G f (insert i r) i ↔ Light G f r i := by
  refine ⟨thinner (subset_insert _ _),?_⟩
  rintro ⟨p,a,b,c⟩
  exact ⟨p,a,b,fun j e l => c j ((mem_insert.mp e).resolve_left l.ne) l⟩

theorem monotone (u : t⊆s) : (msf G f t).card ≤ (msf G f s).card := by
  let a := scan G t.sort f
  let b := scan G s.sort f
  have ca := scan_spec G t.sort f
  have cb := scan_spec G s.sort f
  have e : Coarser a.1 b.1 := ca.2.2.2.2 _ cb.1 (fun i h =>
    cb.2.1 _ ((mem_sort _).mpr (u ((mem_sort _).mp (ca.2.2.1.subset h)))))
  have q (s : Finset (Fin m)) : (msf G f s).card = (scan G s.sort f).2.length := by
    have p := scan_order (G:=G) _ s.sortedLT_sort.pairwise f
    rw [sort_toFinset] at p
    rw [← p]; exact List.toFinset_card_of_nodup ((s.sort_nodup (fun i j => i ≤ j)).sublist (scan_spec G s.sort f).2.2.1)
  rw [q,q]
  have v := rank_le e
  unfold a b at v; omega

def touched (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :=
  s.image (f ∘ G.x) ∪ s.image (f ∘ G.y)

def singleton (f : Lab n) (v : Fin n) : Color n := fun i => decide (f i=v)

def picks (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :=
  s.filter fun i => ∃ v, crosses G (singleton f v) i ∧
    ∀ j∈s, j < i → ¬crosses G (singleton f v) j

theorem safe : picks G f s ⊆ msf G f s := by
  intro i h
  obtain ⟨e,v,p,q⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨e,singleton f v,fun i j r => by simp [singleton,r],p,q⟩

theorem covered (l : i∈s) (v : Fin n) (h : crosses G (singleton f v) i) :
    v∈touched G f (picks G f s) := by
  let r := s.filter (crosses G (singleton f v))
  have e : r.Nonempty := ⟨i,mem_filter.mpr ⟨l,h⟩⟩
  let j := r.min' e
  obtain ⟨a,b⟩ := mem_filter.mp (min'_mem r e)
  have u : j∈picks G f s := mem_filter.mpr ⟨a,v,b,fun k w z t =>
    z.not_ge (min'_le r _ (mem_filter.mpr ⟨w,t⟩))⟩
  by_cases q : f (G.x j)=v
  · exact mem_union_left _ (mem_image.mpr ⟨j,u,q⟩)
  have t : f (G.y j)=v := by
    by_contra p
    exact b (by change singleton f v (G.x j)=singleton f v (G.y j); simp [singleton,p,q])
  exact mem_union_right _ (mem_image.mpr ⟨j,u,t⟩)

theorem covers_size (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :
    (msf G f s).card ≤ 2*(picks G f s).card := by
  by_cases r : n=0
  · subst n; have e := size G f s; simpa [rank] using e.trans (show rank f-1≤_ by simp [rank])
  let v := (⟨0,by omega⟩ : Fin n)
  let A := touched G f (picks G f s)
  let g := fun i => if f i∈A then f i else f v
  have bound : rank g ≤ 2*(picks G f s).card + 1 := by
    have h : univ.image g ⊆ insert (f v) A := by
      intro _ e
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      unfold g; split <;> simp_all only [mem_insert] <;> tauto
    have q : A.card ≤ (picks G f s).card+(picks G f s).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by omega))
  have sub : msf G f s ⊆ msf G g s := by
    intro i h
    obtain ⟨a,p,b,c,d⟩ := mem_filter.mp h
    let q := fun i => if f i∈A then p i else p v
    have keep (j) (t : j∈s) : crosses G q j ↔ crosses G p j := by
      by_cases w : f (G.x j)=f (G.y j)
      · simp [crosses,q,w,b _ _ w]
      have l : f (G.x j)∈A := covered t _ (by simp [crosses,singleton,Ne.symm w])
      have u : f (G.y j)∈A := covered t _ (by simp [crosses,singleton,w])
      simp [crosses,q,l,u]
    refine mem_filter.mpr ⟨a,q,?_,(keep _ a).mpr c,fun j l u w => d j l u ((keep j l).mp w)⟩
    intro x y e
    unfold g at e; unfold q
    split_ifs at * <;> first | rfl | exact b _ _ e
  have := (card_le_card sub).trans (size G g s)
  omega

theorem batch (t : Finset (Fin m)) (f : Lab n) (h : t⊆msf G f s) :
    ∃ g, msf G g s = msf G f s \ t := by
  induction t using Finset.induction_on generalizing f with
  | empty => exact ⟨f,by simp⟩
  | @insert i t l ih =>
    have e := contract (h (mem_insert_self _ _))
    have u : t⊆msf G (merge G f i) s := by
      rw [e]
      exact fun j m => mem_erase.mpr ⟨by rintro rfl; contradiction,h (mem_insert_of_mem m)⟩
    obtain ⟨g,p⟩ := ih _ u
    exact ⟨g,by rw [p,e]; ext; simp; tauto⟩

theorem round (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :
    ∃ g, msf G g s = msf G f s \ picks G f s ∧
      2*(msf G g s).card ≤ (msf G f s).card := by
  obtain ⟨g,e⟩ := batch _ f (safe (G:=G) (f:=f) (s:=s))
  exact ⟨g,e,by rw [e,card_sdiff_of_subset safe]; have := covers_size G f s; omega⟩

theorem sampling (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) (a : 0≤p) (b : p≤1) :
    p * draw p (fun r => ((keep G f s r).card:ℝ)) s.toList ∅ ≤ ((msf G f s).card:ℝ) := by
  let F := fun i r => if Light G f r i then (1:ℝ) else 0
  let H := fun i r => if i∈r then F i r else 0
  have eq : (fun r => ((keep G f s r).card:ℝ)) = fun r => ∑ i∈s, F i r := by
    funext r
    simp [F,keep,light_iff,sum_boole]
  rw [eq,exchange,mul_sum]
  have c (i : Fin m) (l : i∈s) : p*draw p (F i) s.toList ∅=draw p (H i) s.toList ∅ :=
    (coin p (F:=F i) (fun r => by simp [F,stable]) (by simp [l]) s.nodup_toList
      (notMem_empty _)).symm
  rw [sum_congr rfl c,← exchange]
  apply bound a b
  intro r
  have e : (∑ i∈s, H i r) = ((s.filter (fun i => i∈r ∧ Light G f r i)).card:ℝ) := by
    simp [H,F,sum_boole]; congr 1; ext; simp [and_assoc]
  rw [e]
  exact_mod_cast (card_le_card (show s.filter (fun i => i∈r ∧ Light G f r i) ⊆ msf G f (s ∩ r) from
    fun _ h => by
      obtain ⟨a,b,c⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨a,b⟩,thinner inter_subset_right c⟩)).trans
        (monotone inter_subset_left)



theorem volume (p : ℝ) (s : Finset (Fin m)) :
    draw p (fun r => ((s∩r).card:ℝ)) s.toList ∅ = p*s.card := by
  let H := fun (i : Fin m) (r : Finset (Fin m)) => if i∈r then (1:ℝ) else 0
  have eq : (fun r : Finset (Fin m) => ((s∩r).card:ℝ)) = fun r => ∑ i∈s, H i r := by
    funext r
    simp [H]
  have c (i : Fin m) (l : i∈s) : draw p (H i) s.toList ∅=p := by
    have o (l : List (Fin m)) (t : Finset (Fin m)) : draw p (fun _ => 1) l t=1 := by
      induction l generalizing t with
      | nil => rfl
      | cons j l ih => rw [draw,ih,ih]; ring
    exact (coin p (F:=fun _ => 1) (i:=i) (fun _ => rfl) (by simp [l]) s.nodup_toList
      (notMem_empty _)).trans (by rw [o,mul_one])
  rw [eq,exchange,sum_congr rfl c,sum_const,nsmul_eq_mul,mul_comm]

theorem avg {X Y Z : Val m} {A : ℝ}
    (h : ∀ r, X r ≤ A+2*Y r+2*Z r) (l : List (Fin m)) (s : Finset (Fin m)) :
    draw (1/2) X l s ≤ A+2*draw (1/2) Y l s+2*draw (1/2) Z l s := by
  induction l generalizing s with
  | nil => exact h _
  | cons j l ih =>
    rw [draw,draw,draw]
    linarith only [ih (insert j s),ih s]

def next (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :=
  (round G f s).choose

def twice (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :=
  next G (next G f s) s

theorem quarter (G : EdgeArray n m) (f : Lab n) (s : Finset (Fin m)) :
    4*(msf G (twice G f s) s).card ≤ (msf G f s).card ∧
    picks G f s ∪ picks G (next G f s) s ∪ msf G (twice G f s) s=msf G f s := by
  have a := (round G f s).choose_spec
  have b := (round G (next G f s) s).choose_spec
  change msf G (next G f s) s = _ ∧ 2*(msf G (next G f s) s).card ≤ _ at a
  change msf G (twice G f s) s = _ ∧ 2*(msf G (twice G f s) s).card ≤ _ at b
  refine ⟨by omega,?_⟩
  have e := safe (G:=G) (f:=f) (s:=s)
  have l := safe (G:=G) (f:=next G f s) (s:=s)
  rw [union_assoc,b.1,union_sdiff_of_subset l,a.1,union_sdiff_of_subset e]

/-- The two calls at a node: first solve the sample, then filter the
full edge set with its minimum forest and solve what survives. -/
theorem recursive_step (h : r⊆s) :
    let g := twice G f s
    picks G f s ∪ picks G (next G f s) s ∪ msf G g (keep G g s r)=msf G f s ∧
    4*(msf G g r).card ≤ (msf G f s).card ∧
    4*(msf G g (keep G g s r)).card ≤ (msf G f s).card := by
  intro g
  rw [filter h]
  exact ⟨(quarter ..).2,(Nat.mul_le_mul_left 4 (monotone h)).trans (quarter ..).1,
    (quarter ..).1⟩

/-- One unit for each edge and each remaining forest edge in a
linear pass. An implementation-specific constant prices the fixed
number of passes, including the linear filtering primitive. -/
def work (G : EdgeArray n m) : ℕ → Lab n → Finset (Fin m) → ℝ
  | 0,_,s => s.card
  | k+1,f,s =>
    let g := twice G f s
    s.card + ((msf G f s).card:ℝ) +
      draw (1/2) (fun r => work G k g (s∩r) + work G k g (keep G g s r)) s.toList ∅

theorem linear (G : EdgeArray n m) (k : ℕ) (f : Lab n) (s : Finset (Fin m)) :
    work G k f s ≤ 2*s.card + 4*(msf G f s).card := by
  induction k generalizing f s with
  | zero => rw [work]; linarith [Nat.cast_nonneg (α:=ℝ) s.card,Nat.cast_nonneg (α:=ℝ) (msf G f s).card]
  | succ k ih =>
    let g := twice G f s
    have a : 4*((msf G g s).card:ℝ)≤(msf G f s).card := by exact_mod_cast (quarter G f s).1
    have e (t : Finset (Fin m)) (u : t⊆s) :
        work G k g t ≤ 2*t.card + 4*(msf G g s).card := by
      have l : ((msf G g t).card:ℝ)≤(msf G g s).card := by exact_mod_cast monotone u
      linarith only [l,ih g t]
    have h := avg (A:=8*(msf G g s).card)
      (X:=fun r => work G k g (s∩r) + work G k g (keep G g s r))
      (Y:=fun r => ((s∩r).card:ℝ)) (Z:=fun r => ((keep G g s r).card:ℝ))
      (fun r => by linarith only [e (s∩r) inter_subset_left,e (keep G g s r) (filter_subset _ _)])
      s.toList ∅
    rw [volume] at h
    have b := sampling G g s (p:=1/2) (by norm_num) (by norm_num)
    rw [work]; dsimp only; unfold g at *
    linarith only [a,b,h]

theorem kkt (G : EdgeArray n m) (k : ℕ) :
    work G k id univ ≤ 2*m + 4*n := by
  have a := size G id univ
  rw [identity_rank] at a
  have e : ((msf G id univ).card:ℝ)≤n := by exact_mod_cast a.trans (Nat.sub_le _ _)
  have h := linear G k id univ
  rw [card_univ,Fintype.card_fin] at h; linarith


def solve (G : EdgeArray n m) (coins : ℕ → Lab n → Finset (Fin m) → Finset (Fin m)) :
    ℕ → Lab n → Finset (Fin m) → Finset (Fin m)
  | 0,_,_ => ∅
  | k+1,f,s =>
    let g := twice G f s
    let sample := solve G coins k g (s ∩ coins k f s)
    picks G f s ∪ picks G (next G f s) s ∪ solve G coins k g (s.filter (Light G g sample))

theorem correct (G : EdgeArray n m) (coins : ℕ → Lab n → Finset (Fin m) → Finset (Fin m))
    (k : ℕ) (f : Lab n) (s : Finset (Fin m)) (h : (msf G f s).card < 4^k) :
    solve G coins k f s=msf G f s := by
  induction k generalizing f s with
  | zero =>
    rw [solve]
    exact (card_eq_zero.mp (by rw [pow_zero] at h; omega)).symm
  | succ k ih =>
    let g := twice G f s
    let r := s ∩ coins k f s
    obtain ⟨e,a,b⟩ := recursive_step (G:=G) (f:=f) (show r⊆s from inter_subset_left)
    rw [pow_succ] at h
    rw [solve]; dsimp only
    rw [ih g r (by change 4*(msf G g r).card≤_ at a; omega)]
    exact (congrArg (fun x => picks G f s ∪ picks G (next G f s) s ∪ x)
      (ih g (keep G g s r) (by change 4*(msf G g (keep G g s r)).card≤_ at b; omega))).trans e

theorem full (G : EdgeArray n m) (o : (ordered G).Pairwise (· < ·))
    (coins : ℕ → Lab n → Finset (Fin m) → Finset (Fin m)) :
    solve G coins (Nat.log 4 n+1) id univ=(kruskal G).toFinset ∧
    work G (Nat.log 4 n+1) id univ ≤ 2*m+4*n := by
  have l := size G id univ
  rw [identity_rank] at l
  exact ⟨(correct G coins _ _ _ (l.trans_lt ((Nat.sub_le n 1).trans_lt
    (Nat.lt_pow_succ_log_self (by decide) n)))).trans (agrees G o).1.symm,kkt G _⟩

end AlgorithmAnalysis.SampleForest
end
