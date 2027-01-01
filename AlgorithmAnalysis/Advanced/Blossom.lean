module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-! Edmonds search on a forest of factor-critical outer blocks.
A matching is an inductively assembled disjoint union of edges
and exposed singletons. Its objective is to minimize the number
of exposed vertices. Shrinking uses even ears. -/
@[expose] public section
namespace AlgorithmAnalysis.Blossom
open Finset
open scoped Classical
abbrev V := Finset ℕ
abbrev Parts := Finset V
abbrev Graph := ℕ → ℕ → Prop
def edge (G : Graph) (a b : ℕ) := a ≠ b ∧ (G a b ∨ G b a)

inductive Pack (G : Graph) : V → ℕ → Prop
  | empty : Pack G ∅ 0
  | hole (x : ℕ) : Pack G {x} 1
  | pair {x y} : edge G x y → Pack G {x,y} 0
  | join {A B d e} : Pack G A d → Pack G B e → Disjoint A B → Pack G (A ∪ B) (d+e)

variable {G : Graph} {S T W B A : V} {a b x y i d e : ℕ} {O : Parts}
theorem flip (h : edge G x y) : edge G y x := ⟨h.1.symm,h.2.symm⟩
theorem parity (h : Pack G S d) : S.card%2=d%2 ∧ d≤S.card := by
  induction h with
  | empty => simp
  | hole => simp
  | pair g => simp [g.1]
  | join _ _ h i j => rw [card_union_of_disjoint h]; omega

theorem plus (h : Pack G S d) (k : Pack G T 0) (f : Disjoint S T) :
    Pack G (S ∪ T) d := h.join k f

def factor (G : Graph) (S : V) := S.Nonempty ∧ ∀ x∈S, Pack G (S.erase x) 0

theorem single (G : Graph) (a : ℕ) : factor G {a} :=
  ⟨singleton_nonempty _,by simp; exact Pack.empty⟩

theorem odd (h : factor G S) : S.card%2=1 := by
  obtain ⟨x,r⟩ := h.1
  have v := (parity (h.2 x r)).1
  rw [card_erase_of_mem r] at v
  have := card_pos.mpr h.1
  omega

/-- An even ear has two modes, depending on whether both ends are
used. Removing any internal vertex permits exposing it at one end. -/
structure Ear (G : Graph) (a b : ℕ) (W : V) : Prop where
  left : a∉W
  right : b∉W
  off : Pack G W 0
  onEdge : a ≠ b → Pack G (insert a (insert b W)) 0
  breakAt : ∀ z ∈ W, Pack G (insert a (W.erase z)) 0 ∨ Pack G (insert b (W.erase z)) 0

theorem direct (h : edge G a b) : Ear G a b ∅ :=
  ⟨notMem_empty _,notMem_empty _,Pack.empty,fun _ => Pack.pair h,by simp⟩

theorem swap (h : Ear G a b W) : Ear G b a W :=
  ⟨h.right,h.left,h.off,fun e => by rw [insert_comm]; exact h.onEdge e.symm,
    fun z l => (h.breakAt z l).symm⟩

local macro "separate" : tactic => `(tactic|
  (simp only [disjoint_left,mem_singleton,mem_union,mem_insert,mem_erase] at *; grind only))

theorem close (h : Ear G a b W) (f : factor G B) (u : a∈B) (v : b∈B)
    (d : Disjoint B W) : factor G (B∪W) := by
  refine ⟨⟨a,mem_union_left _ u⟩,?_⟩
  intro z w
  rcases mem_union.mp w with l|l
  · have e : (B∪W).erase z = (B.erase z)∪W := by ext; separate
    rw [e]
    exact plus (f.2 _ l) h.off (by separate)
  have glue (x : ℕ) (m : x∈B) (p : Pack G (insert x (W.erase z)) 0) :
      Pack G ((B∪W).erase z) 0 := by
    have e : (B∪W).erase z = B.erase x ∪ insert x (W.erase z) := by ext; separate
    rw [e]
    exact plus (f.2 _ m) p (by separate)
  exact (h.breakAt z l).elim (glue a u) (glue b v)

theorem attached (f : factor G B) (e : edge G i x) (u : x∈B) (m : i∉B) :
    Pack G (insert i B) 0 := by
  have t : insert i B = {i,x} ∪ B.erase x := by ext; separate
  rw [t]
  exact plus (Pack.pair e) (f.2 _ u) (by separate)

theorem extend (h : Ear G a b W) (f : factor G B) (u : a∈B)
    (v : b∉B) (q : x∉B) (z : x∉W) (m : i∉B) (l : i∉W) (r : b≠i)
    (d : Disjoint B W) (e : edge G x i) (k : edge G i y) (j : y∈B) :
    Ear G x b (insert i B ∪ W) := by
  have xi := e.1
  have ab : a≠b := by grind
  have nb := h.right
  have un := attached f k j m
  have both := h.onEdge ab
  have U : Pack G (insert b (B∪W)) 0 := by
    have t : insert b (B∪W) = B.erase a ∪ insert a (insert b W) := by ext; separate
    rw [t]
    exact plus (f.2 _ u) both (by separate)
  refine ⟨by separate,by separate,plus un h.off (by separate),?_,?_⟩
  · intro xb
    have t : insert x (insert b (insert i B ∪ W)) = {x,i} ∪ insert b (B∪W) := by ext; separate
    rw [t]
    exact plus (Pack.pair e) U (by separate)
  intro w hw
  simp only [mem_union,mem_insert] at hw
  rcases hw with (rfl|wB)|wW
  · right
    have t : (insert w B ∪ W).erase w = B∪W := by ext; separate
    rwa [t]
  · left
    have t : insert x ((insert i B ∪ W).erase w) = {x,i} ∪ (B.erase w ∪ W) := by ext; separate
    rw [t]
    exact plus (Pack.pair e) (plus (f.2 _ wB) h.off (by separate)) (by separate)
  rcases h.breakAt w wW with t|t
  · left
    have g : insert x ((insert i B ∪ W).erase w) =
        {x,i} ∪ (B.erase a ∪ insert a (W.erase w)) := by ext; separate
    rw [g]
    exact plus (Pack.pair e) (plus (f.2 _ u) t (by separate)) (by separate)
  right
  have g : insert b ((insert i B ∪ W).erase w) = insert i B ∪ insert b (W.erase w) := by
    ext; separate
  rw [g]
  exact plus un t (by separate)


def outer (O : Parts) (x : ℕ) := ∃ B ∈ O, x∈B

theorem added : outer (insert B O) x ↔ x∈B ∨ outer O x := by simp [outer]

inductive Forest (G : Graph) : V → Parts → ℕ → Prop
  | empty : Forest G ∅ ∅ 0
  | root {S : V} {O : Parts} {d : ℕ} {B : V} : Forest G S O d → factor G B → Disjoint S B →
      Forest G (S∪B) (insert B O) (d+1)
  | grow {S : V} {O : Parts} {d : ℕ} {B : V} {x i y : ℕ} : Forest G S O d → factor G B → Disjoint S (insert i B) →
      i∉B → outer O x → edge G x i → edge G i y → y∈B →
      Forest G (S∪insert i B) (insert B O) d

theorem part (h : Forest G S O d) (v : B∈O) : B⊆S ∧ factor G B := by
  induction h with
  | empty => simp at v
  | root _ f _ ih =>
    rcases mem_insert.mp v with rfl|v
    · exact ⟨subset_union_right,f⟩
    exact ⟨(ih v).1.trans subset_union_left,(ih v).2⟩
  | grow _ f _ _ _ _ _ _ ih =>
    rcases mem_insert.mp v with rfl|v
    · exact ⟨(subset_insert ..).trans subset_union_right,f⟩
    exact ⟨(ih v).1.trans subset_union_left,(ih v).2⟩

theorem inside (h : Forest G S O d) (v : outer O a) : a∈S := by
  obtain ⟨_,i,j⟩ := v
  exact (part h i).1 j

theorem fresh (h : Forest G S O d) (v : factor G B) (u : Disjoint S B) : B∉O := by
  intro j
  obtain ⟨a,b⟩ := v.1
  exact disjoint_left.mp u ((part h j).1 b) b

theorem unique (h : Forest G S O d) (p : A∈O) (q : B∈O) (u : a∈A) (v : a∈B) : A=B := by
  induction h with
  | empty => simp at p
  | root h f t ih =>
    rcases mem_insert.mp p with rfl|pp <;> rcases mem_insert.mp q with rfl|q
    · rfl
    · exact (disjoint_left.mp t ((part h q).1 v) u).elim
    · exact (disjoint_left.mp t ((part h pp).1 u) v).elim
    exact ih pp q
  | grow h f t _ _ _ _ _ ih =>
    rcases mem_insert.mp p with rfl|pp <;> rcases mem_insert.mp q with rfl|q
    · rfl
    · exact (disjoint_left.mp t ((part h q).1 v) (mem_insert_of_mem u)).elim
    · exact (disjoint_left.mp t ((part h pp).1 u) (mem_insert_of_mem v)).elim
    exact ih pp q

theorem pack (h : Forest G S O d) : Pack G S d := by
  induction h with
  | empty => exact Pack.empty
  | @root S O d B _ f t ih =>
    obtain ⟨x,l⟩ := f.1
    have p : Pack G B 1 := by
      have w := (Pack.hole (G:=G) x).join (f.2 x l) (by separate)
      simpa [l] using w
    exact ih.join p t
  | grow _ f t m _ _ e u ih => exact plus ih (attached f e u m) t

theorem expose (h : Forest G S O d) (v : outer O a) :
    0<d ∧ Pack G (S.erase a) (d-1) := by
  induction h generalizing a with
  | empty => simp [outer] at v
  | @root S O d B h f t ih =>
    refine ⟨by omega,?_⟩
    rcases added.mp v with u|u
    · rw [show (S∪B).erase a = S∪B.erase a by ext; separate]
      exact plus (pack h) (f.2 a u) (by separate)
    have z := inside h u
    obtain ⟨l,w⟩ := ih u
    have pb : Pack G B 1 := by
      simpa using pack (Forest.root Forest.empty f (by simp))
    rw [show (S∪B).erase a = S.erase a ∪ B by ext; separate,
      show d+1-1=d-1+1 by omega]
    exact w.join pb (by separate)
  | @grow S O d B x i y h f t m b e j g ih =>
    rcases added.mp v with u|u
    · have z := inside h b
      obtain ⟨l,w⟩ := ih b
      rw [show (S∪insert i B).erase a = S.erase x ∪ ({x,i} ∪ B.erase a) by ext; separate]
      exact ⟨l,plus w (plus (Pack.pair e) (f.2 a u) (by separate)) (by separate)⟩
    have z := inside h u
    obtain ⟨l,w⟩ := ih u
    rw [show (S∪insert i B).erase a = S.erase a ∪ insert i B by ext; separate]
    exact ⟨l,plus w (attached f j g m) (by separate)⟩


/-- A nonempty ear can be absorbed by a block. A bare edge
between different blocks must strictly decrease their count
unless it yields an augmentation. -/
def Result (G : Graph) (S : V) (O : Parts) (d : ℕ) (W : V) :=
  (∃ k < d, Pack G (S∪W) k) ∨
    ∃ C, Forest G (S∪W) C d ∧ C.card≤O.card ∧ (W=∅ → C.card<O.card) ∧
      ∀ x, outer O x ∨ x∈W → outer C x

theorem augment (h : Forest G S O d) (f : factor G B) (m : Disjoint S B)
    (w : Disjoint (S∪B) W) (u : a∈B) (v : outer O b) (r : Ear G a b W) :
    Result G (S∪B) (insert B O) (d+1) W := by
  have t := inside h v
  obtain ⟨z,q⟩ := expose h v
  have g := r.onEdge (show a≠b by separate)
  refine .inl ⟨d-1,by omega,?_⟩
  rw [show S ∪ B ∪ W = S.erase b ∪ (B.erase a ∪ insert a (insert b W)) by ext; separate]
  exact plus q (plus (f.2 _ u) g (by separate)) (by separate)

theorem absorb {D : V} (h : Forest G S O d) (f : factor G B) (m : Disjoint S B)
    (nw : W.Nonempty) (L : Forest G (D∪W) (insert (B∪W) O) e) :
    Result G D (insert B O) e W := by
  refine .inr ⟨_,L,?_,fun g => (nw.ne_empty g).elim,?_⟩
  · rw [card_insert_of_notMem (fresh h f m)]
    exact card_insert_le ..
  intro x r
  rcases r with r|r
  · exact added.mpr ((added.mp r).imp_left (mem_union_left _))
  exact added.mpr (.inl (mem_union_right _ r))

def Handles (G : Graph) (S : V) (O : Parts) (d : ℕ) :=
  ∀ {W : V} {a b : ℕ}, Disjoint S W → Ear G a b W → outer O a → outer O b →
    (∀ D∈O, a∈D → b∈D → W.Nonempty) → Result G S O d W

theorem peel (h : Forest G S O d) (f : factor G B) (m : Disjoint S (insert i B))
    (t : i∉B) (p : outer O x) (e : edge G x i) (j : edge G i y) (k : y∈B)
    (ih : Handles G S O d) (w : Disjoint (S∪insert i B) W)
    (r : Ear G a b W) (u : a∈B) (v : outer O b) :
    Result G (S∪insert i B) (insert B O) d W := by
  have z := inside h p
  have l := inside h v
  have g := extend r f u (by separate) (by separate) (by separate) t
    (by separate) (by separate) (by separate) e j k
  have R := ih (by separate) g p v (fun _ _ _ _ => ⟨i,by simp⟩)
  unfold Result at R ⊢
  rw [← union_assoc] at R
  rcases R with a|⟨C,H,q,_,b⟩
  · exact .inl a
  refine .inr ⟨C,H,?_,?_,?_⟩
  · exact q.trans (card_le_card (subset_insert ..))
  · rw [card_insert_of_notMem (fresh h f (by separate))]
    omega
  intro a v'
  apply b
  rw [added] at v'
  simp only [mem_union,mem_insert]
  tauto


theorem shrink (h : Forest G S O d) : Handles G S O d := by
  induction h with
  | empty => intro W a b _ _ e; simp [outer] at e
  | @root S O d B h f m ih =>
    intro W a b w r u v n
    rcases added.mp u with u|u <;> rcases added.mp v with v|v
    · have l := close r f u v (by separate)
      have t := Forest.root h l (by separate)
      rw [← union_assoc] at t
      exact absorb h f m (n B (by simp) u v) t
    · exact augment h f m w u v r
    · exact augment h f m w v u (swap r)
    have e : Disjoint S W := by separate
    have L : Disjoint (S∪W) B := by separate
    have q := fresh h f m
    unfold Result
    rw [union_right_comm]
    rcases ih e r u v (fun D j => n D (mem_insert_of_mem j)) with ⟨k,g,t⟩|⟨C,H,g,j,T⟩
    · have pb : Pack G B 1 := by simpa using pack (Forest.root Forest.empty f (by simp))
      exact .inl ⟨k+1,by omega,t.join pb L⟩
    refine .inr ⟨_,H.root f L,?_,?_,?_⟩
    · rw [card_insert_of_notMem q,card_insert_of_notMem (fresh H f L)]
      omega
    · rw [card_insert_of_notMem q,card_insert_of_notMem (fresh H f L)]
      intro e; specialize j e; omega
    intro x a
    rw [added] at a ⊢
    specialize T x
    tauto
  | @grow S O d B x i y h f m t p e j k ih =>
    intro W a b w r u v n
    have D : Disjoint S B := by separate
    rcases added.mp u with u|u <;> rcases added.mp v with v|v
    · have l := close r f u v (by separate)
      have z := Forest.grow h l (by separate) (by separate) p e j (mem_union_left _ k)
      rw [show S∪insert i (B∪W) = S∪insert i B∪W by ext; separate] at z
      exact absorb h f D (n B (by simp) u v) z
    · exact peel h f m t p e j k ih w r u v
    · exact peel h f m t p e j k ih w (swap r) v u
    have a' : Disjoint S W := by separate
    have L : Disjoint (S∪W) (insert i B) := by separate
    unfold Result
    rw [union_right_comm]
    rcases ih a' r u v (fun D j => n D (mem_insert_of_mem j)) with ⟨z,g,T⟩|⟨C,H,g,J,T⟩
    · exact .inl ⟨z,g,plus T (attached f j k t) L⟩
    refine .inr ⟨_,H.grow f L t (T x (.inl p)) e j k,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fresh h f D),card_insert_of_notMem (fresh H f (by separate))]
      omega
    · rw [card_insert_of_notMem (fresh h f D),card_insert_of_notMem (fresh H f (by separate))]
      intro b; specialize J b; omega
    intro y a
    rw [added] at a ⊢
    specialize T y
    tauto


noncomputable def inner (S : V) (O : Parts) := S.filter fun x => ¬outer O x

theorem balance (h : Forest G S O d) :
    O.card = (inner S O).card + d ∧ O.card ≤ S.card := by
  induction h with
  | empty => simp [inner]
  | @root S O d B h f m ih =>
    have e : inner (S∪B) (insert B O) = inner S O := by
      ext
      simp only [inner,mem_filter,added]
      separate
    rw [e,card_insert_of_notMem (fresh h f m),card_union_of_disjoint m]
    have := card_pos.mpr f.1
    omega
  | @grow S O d B x i y h f m t p e j k ih =>
    have n : i∉S := by separate
    have b : i∉inner S O := fun l => n (mem_filter.mp l).1
    have q : ¬outer O i := fun a => n (inside h a)
    have a : inner (S∪insert i B) (insert B O) = insert i (inner S O) := by
      ext
      simp only [inner,mem_insert,mem_filter,added]
      separate
    rw [a,card_insert_of_notMem (fresh h f (by separate)),card_insert_of_notMem b,
      card_union_of_disjoint m,card_insert_of_notMem t]
    omega

def score (O : Parts) (T : V) := ∑ B∈O, (B∩T).card%2

theorem subadd (O : Parts) (f : Disjoint S T) :
    score O (S∪T) ≤ score O S + score O T := by
  rw [score,score,score,← sum_add_distrib]
  apply sum_le_sum
  intro B _
  rw [inter_union_distrib_left,card_union_of_disjoint (f.mono inter_subset_right inter_subset_right)]
  omega

theorem point (h : Forest G S O d) (x : ℕ) : score O {x} ≤ 1 := by
  by_cases v : outer O x
  · obtain ⟨B,g,u⟩ := v
    rw [score,sum_eq_single_of_mem B g]
    · omega
    intro A q r
    have e : x∉A := fun l => r (unique h q g l u)
    simp [e]
  have e : ∀ B∈O, x∉B := fun B q r => v ⟨B,q,r⟩
  have f : score O {x} = 0 := by
    apply sum_eq_zero
    intro B q
    simp [e B q]
  omega

/-- At exhaustion every edge leaving a block meets an inner vertex. -/
def closed (G : Graph) (T S : V) (O : Parts) :=
  ∀ B∈O, ∀ x∈B, ∀ y∈T, edge G x y → y∈B ∨ y∈inner S O

theorem dual (h : Forest G S O d) (c : closed G T S O) {L : V}
    (k : Pack G L e) (m : L⊆T) : score O L ≤ (inner S O ∩ L).card + e := by
  induction k with
  | empty => simp [score]
  | hole x => exact (point h x).trans (by omega)
  | @join X Y i j _ _ f a b =>
    have l := a (subset_union_left.trans m)
    have r := b (subset_union_right.trans m)
    rw [inter_union_distrib_left,card_union_of_disjoint (f.mono inter_subset_right inter_subset_right)]
    have := subadd O f
    omega
  | @pair x y g =>
    have a : x∈T := m (by simp)
    have b : y∈T := m (by simp)
    have xy := g.1
    have low (x : ℕ) (q : x∈inner S O) : score O {x}=0 := by
      apply sum_eq_zero
      intro B u
      have r : x∉B := fun l => (mem_filter.mp q).2 ⟨B,u,l⟩
      simp [r]
    have j := subadd O (show Disjoint ({x}:V) {y} by simp [xy])
    rw [singleton_union] at j
    by_cases u : x∈inner S O
    · have r : 0 < (inner S O ∩ {x,y}).card := card_pos.mpr ⟨x,by simp [u]⟩
      have := low _ u
      have := point h y
      omega
    by_cases v : y∈inner S O
    · have r : 0 < (inner S O ∩ {x,y}).card := card_pos.mpr ⟨y,by simp [v]⟩
      have := low _ v
      have := point h x
      omega
    have z : score O {x,y}=0 := by
      apply sum_eq_zero
      intro B p
      by_cases l : x∈B
      · have f := (c B p x l y b g).resolve_right v
        rw [inter_eq_right.mpr (show ({x,y}:V) ⊆ B by intro z; simp; grind)]
        simp [xy]
      have r : y∉B := fun t => l ((c B p y t x a (flip g)).resolve_right u)
      rw [show B ∩ ({x,y}:V) = ∅ by ext; simp; grind]
      simp
    omega

theorem optimal (h : Forest G S O d) (c : closed G T S O) (m : S⊆T)
    (k : Pack G T e) : d ≤ e := by
  have u : score O T = O.card := by
    unfold score
    calc
      _ = ∑ _B∈O, 1 := by
        apply sum_congr rfl
        intro B b
        rw [inter_eq_left.mpr ((part h b).1.trans m)]
        exact odd (part h b).2
      _ = _ := by simp
  have v := dual h c k Subset.rfl
  have := card_le_card (inter_subset_left (s₁:=inner S O) (s₂:=T))
  have := balance h
  omega


theorem extract (p : Pack G S d) : ∃ H⊆S, H.card=d ∧ Pack G (S \ H) 0 := by
  induction p with
  | empty => exact ⟨∅,Subset.rfl,rfl,Pack.empty⟩
  | hole x => exact ⟨{x},Subset.rfl,by simp,by simpa using Pack.empty⟩
  | pair e => exact ⟨∅,empty_subset _,rfl,by simpa using Pack.pair e⟩
  | @join X Y i j _ _ f a b =>
    obtain ⟨H,u,rfl,l⟩ := a
    obtain ⟨K,v,rfl,r⟩ := b
    refine ⟨H∪K,union_subset_union u v,card_union_of_disjoint (f.mono u v),?_⟩
    have e : (X∪Y) \ (H∪K) = (X\H) ∪ (Y\K) := by
      ext
      simp only [mem_sdiff,mem_union]
      simp only [subset_iff,disjoint_left] at u v f
      grind
    rw [e]
    exact plus l r (f.mono sdiff_subset sdiff_subset)

theorem roots (G : Graph) (S : V) : ∃ O, Forest G S O S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,Forest.empty⟩
  | @insert a S e ih =>
    obtain ⟨O,h⟩ := ih
    have v := h.root (single G a) (by simp [e])
    rw [card_insert_of_notMem e]
    exact ⟨_,by simpa using v⟩

theorem mate (h : Pack G S d) (z : d=0) (u : a∈S) :
    ∃ b∈S, edge G a b ∧ Pack G ((S.erase a).erase b) 0 := by
  induction h with
  | empty => simp at u
  | hole => contradiction
  | @pair x y e =>
    have v := e.1
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · exact ⟨y,by simp,e,by rw [show (({a,y}:V).erase a).erase y = ∅ by ext; simp; grind]; exact Pack.empty⟩
    exact ⟨x,by simp,flip e,by rw [show (({x,a}:V).erase a).erase x = ∅ by ext; simp; grind]; exact Pack.empty⟩
  | @join X Y i j l r f a' b' =>
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    rcases mem_union.mp u with u|u
    · obtain ⟨b,t,e,k⟩ := a' rfl u
      refine ⟨b,mem_union_left _ t,e,?_⟩
      rw [show ((X∪Y).erase a).erase b = (X.erase a).erase b ∪ Y by ext; separate]
      exact plus k r (by separate)
    obtain ⟨b,t,e,k⟩ := b' rfl u
    refine ⟨b,mem_union_right _ t,e,?_⟩
    rw [show ((X∪Y).erase a).erase b = X ∪ (Y.erase a).erase b by ext; separate]
    exact plus l k (by separate)

def improves (G : Graph) (T : V) (d k : ℕ) := Pack G T k ∧
  (k < d ∨ ∀ e, Pack G T e → d ≤ e)

/-- One complete scan of the edge list per stage. An outer--outer
edge is resolved by shrink. An outer--unseen edge grows the forest. -/
inductive Search (G : Graph) (T : V) (d : ℕ) : V → Parts → ℕ → ℕ → ℕ → Prop
  | stop {S : V} {O : Parts} : closed G T S O → Search G T d S O d 0 0
  | hit {S : V} {O : Parts} {k : ℕ} : (∃ x y, outer O x ∧ outer O y ∧ edge G x y) →
      k<d → Pack G S k → Search G T d S O k 0 0
  | contract {S : V} {O C : Parts} {k b r : ℕ} :
      (∃ x y, outer O x ∧ outer O y ∧ edge G x y) →
      C.card<O.card → Forest G S C d → Search G T d S C k b r →
      Search G T d S O k b (r+1)
  | grow {S : V} {O : Parts} {x i j k b r : ℕ} :
      outer O x → i∈T\S → j∈T\S → edge G x i → edge G i j →
      Search G T d (S ∪ insert i {j}) (insert {j} O) k b r →
      Search G T d S O k (b+1) r

theorem explore (h : Forest G S O d) (u : S⊆T) (m : Pack G (T\S) 0)
    (f : ℕ) (l : (T\S).card + O.card ≤ f) :
    ∃ k b r, Search G T d S O k b r ∧ improves G T d k ∧ b+r ≤ f := by
  induction f using Nat.strong_induction_on generalizing S O with
  | ind f ih =>
    by_cases stop : closed G T S O
    · have v := plus (pack h) m disjoint_sdiff_self_right
      rw [union_sdiff_of_subset u] at v
      exact ⟨_,_,_,.stop stop,⟨v,.inr (fun _ a => optimal h stop u a)⟩,by omega⟩
    unfold closed at stop
    push Not at stop
    obtain ⟨B,g,x,t,i,w,e,n,z⟩ := stop
    have a : outer O x := ⟨B,g,t⟩
    by_cases v : i∈S
    · have b : outer O i := by
        by_contra q
        exact z (mem_filter.mpr ⟨v,q⟩)
      have diff : ∀ D∈O, x∈D → i∈D → (∅:V).Nonempty := by
        intro D j y k
        exact (n ((unique h j g y t) ▸ k)).elim
      have c : ∃ x y, outer O x ∧ outer O y ∧ edge G x y := ⟨_,_,a,b,e⟩
      have R := shrink h (by simp) (direct e) a b diff
      simp only [Result,union_empty] at R
      rcases R with ⟨k,j,r⟩|⟨C,H,_,p,_⟩
      · have y := plus r m disjoint_sdiff_self_right
        rw [union_sdiff_of_subset u] at y
        exact ⟨_,_,_,.hit c j r,⟨y,.inl j⟩,by omega⟩
      specialize p trivial
      obtain ⟨k,j,r,o,y,q⟩ := ih ((T\S).card+C.card) (by omega) H u m le_rfl
      exact ⟨_,_,_,.contract c p H o,y,by omega⟩
    have b := mem_sdiff.mpr ⟨w,v⟩
    obtain ⟨j,p,k,M⟩ := mate m rfl b
    have q := (mem_sdiff.mp p).2
    have jT := (mem_sdiff.mp p).1
    have jn := k.1
    have H := h.grow (single G j) (by separate) (by simp [jn]) a e k (by simp)
    have D : T\(S∪insert i {j}) = ((T\S).erase i).erase j := by
      ext; simp only [mem_sdiff,mem_erase,mem_union,mem_insert,mem_singleton]; grind
    rw [← D] at M
    have L : S∪insert i {j} ⊆ T := union_subset u (insert_subset w (singleton_subset_iff.mpr jT))
    have E := card_insert_le {j} O
    have Y : (T\(S∪insert i {j})).card+(insert {j} O).card < f := by
      have r := card_pos.mpr (show ((T\S).erase i).Nonempty from
        ⟨j,mem_erase.mpr ⟨jn.symm,p⟩⟩)
      rw [D,card_erase_of_mem (mem_erase.mpr ⟨jn.symm,p⟩),card_erase_of_mem b]
      rw [card_erase_of_mem b] at r
      omega
    obtain ⟨k',b',r',o,y,t'⟩ := ih _ Y H L M le_rfl
    exact ⟨_,_,_,.grow a b p e k o,y,by omega⟩


def phase (G : Graph) (T : V) (d k b r : ℕ) :=
  ∃ S O, S⊆T ∧ S.card=d ∧ Forest G S O d ∧ Pack G (T\S) 0 ∧ Search G T d S O k b r

theorem complete (h : Pack G T d) :
    ∃ k b r, phase G T d k b r ∧ improves G T d k ∧ b+r ≤ T.card := by
  obtain ⟨S,u,v,m⟩ := extract h
  obtain ⟨O,H⟩ := roots G S
  rw [v] at H
  have a := (balance H).2
  obtain ⟨k,b,r,z,p,q⟩ := explore H u m T.card (by
    rw [card_sdiff_of_subset u]; have := card_le_card u; omega)
  exact ⟨k,b,r,⟨S,O,u,v,H,m,z⟩,p,q⟩

inductive Run (G : Graph) (T : V) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | finish {d b r : ℕ} : phase G T d d b r → Run G T d d 1 b r
  | next {d k e p b r l j : ℕ} : phase G T d k b r → k<d → Run G T k e p l j →
      Run G T d e (p+1) (b+l) (r+j)

theorem solve (h : Pack G T d) :
    ∃ k p b r, Run G T d k p b r ∧ Pack G T k ∧ (∀ e, Pack G T e → k ≤ e) ∧
      p ≤ d/2+1 ∧ b+r ≤ p*T.card := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨k,b,r,q,⟨v,l⟩,a⟩ := complete h
    by_cases m : k<d
    · obtain ⟨e,p,i,j,w,y,z,u,t⟩ := ih _ m v
      have := (parity v).1
      have := (parity h).1
      exact ⟨_,_,_,_,.next q m w,y,z,by omega,by rw [Nat.succ_mul]; omega⟩
    have f : ∀ e, Pack G T e → d≤e := l.resolve_left m
    have E : k=d := by
      obtain ⟨S,O,u,c,t,M,z⟩ := q
      have bound {S : V} {O : Parts} {k i j : ℕ} (v : Search G T d S O k i j) : k≤d := by
        induction v with
        | stop => exact le_rfl
        | hit _ l _ => exact l.le
        | grow _ _ _ _ _ _ a => exact a
        | contract _ _ _ _ a => exact a
      exact le_antisymm (bound z) (f k v)
    subst k
    exact ⟨_,_,_,_,.finish q,v,f,by omega,by simpa⟩

theorem blanks (G : Graph) (T : V) : Pack G T T.card := by
  obtain ⟨O,h⟩ := roots G T
  exact pack h

/-- Scanning the entire edge list on every restart avoids assuming
a constant-time dynamic representative or LCA oracle. -/
def scans (m p b r : ℕ) := (p+b+r)*m

theorem edmonds (G : Graph) (T : V) (m : ℕ) :
    ∃ k p b r, Run G T T.card k p b r ∧ Pack G T k ∧ (∀ e, Pack G T e → k ≤ e) ∧
      r ≤ (T.card/2+1)*T.card ∧ scans m p b r ≤ (T.card/2+1)*(T.card+1)*m := by
  obtain ⟨k,p,b,r,h,v,l,q,u⟩ := solve (blanks G T)
  have w := u.trans (Nat.mul_le_mul_right _ q)
  refine ⟨_,_,_,_,h,v,l,by omega,Nat.mul_le_mul_right _ ?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

end AlgorithmAnalysis.Blossom
