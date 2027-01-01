module
public import Mathlib.Data.List.Nodup

/-! Dynamic Euler tours. Each vertex owns a unique marker (a,a).
The handles (a,b) and (b,a) are different leaves. In the represented
graph every nonloop edge has a separating cut. -/
@[expose] public section
namespace AlgorithmAnalysis.EulerTrees
open List
abbrev Word := List (ℕ × ℕ)
variable {a b c d u v : ℕ} {x y z : Word} {p : ℕ → Prop}

inductive Walk : ℕ → Word → ℕ → Prop
  | nil {i} : Walk i [] i
  | step {i j k s} : Walk j s k → Walk i ((i,j)::s) k

theorem append (g : Walk a x b) (h : Walk b y c) : Walk a (x++y) c := by
  induction g with
  | nil => exact h
  | step _ ih => exact .step (ih h)

theorem split (g : Walk a (x++y) b) : ∃ c, Walk a x c ∧ Walk c y b := by
  induction x generalizing a with
  | nil => exact ⟨_,.nil,g⟩
  | cons e x ih =>
    rw [cons_append] at g
    cases g with
    | step g =>
      obtain ⟨c,u,w⟩ := ih g
      exact ⟨_,.step u,w⟩

def Mark (x : Word) (a : ℕ) := (a,a)∈x
def Side (x : Word) (p : ℕ → Prop) := ∀ i j, (i,j)∈x → (p i ↔ p j)
def Split (x : Word) (a b : ℕ) (p : ℕ → Prop) :=
  p a ∧ ¬p b ∧ ∀ i j, (i,j)∈x → (i,j)≠(a,b) → (i,j)≠(b,a) → (p i ↔ p j)

structure Good (x : Word) : Prop where
  unique : x.Nodup
  back : ∀ i j, (i,j)∈x → (j,i)∈x
  mark : ∀ i j, (i,j)∈x → Mark x i
  tree : ∀ i j, (i,j)∈x → i≠j → ∃ p, Split x i j p

theorem travel (g : Walk a x b) (h : Side x p) :
    (p a ↔ p b) ∧ ∀ i j, (i,j)∈x → (p a ↔ p i) := by
  induction g with
  | nil => simp
  | @step i j k s _ ih =>
    have e := h i j (by simp)
    obtain ⟨v,w⟩ := ih (fun _ _ l => h _ _ (mem_cons_of_mem _ l))
    refine ⟨e.trans v,fun y z l => ?_⟩
    rcases mem_cons.mp l with m|m
    · cases m; rfl
    exact e.trans (w _ _ m)

theorem rotate (g : Good (x++y)) (w : Walk a (x++y) a) :
    Good (y++x) ∧ ∃ c, Walk c (y++x) c := by
  obtain ⟨c,u,v⟩ := split w
  have m : ∀ e, e∈y++x ↔ e∈x++y := fun _ => by simp [or_comm]
  have z := nodup_append.mp g.unique
  refine ⟨⟨nodup_append.mpr ⟨z.2.1,z.1,fun _ h _ t => (z.2.2 _ t _ h).symm⟩,
    fun i j h => (m _).mpr (g.back _ _ ((m _).mp h)),
    fun i j h => (m _).mpr (g.mark _ _ ((m _).mp h)),?_⟩,c,append v u⟩
  intro i j h e
  obtain ⟨p,t,r,f⟩ := g.tree _ _ ((m _).mp h) e
  exact ⟨p,t,r,fun _ _ l => f _ _ ((m _).mp l)⟩

theorem atHandle (g : Good x) (w : Walk a x a) (m : (u,v)∈x) :
    ∃ l r, x=l++(u,v)::r ∧ Good ((u,v)::r++l) ∧ Walk v (r++l) u := by
  obtain ⟨l,r,rfl⟩ := append_of_mem m
  obtain ⟨h,c,t⟩ := rotate g w
  rw [cons_append] at t
  cases t with
  | step t => exact ⟨_,_,rfl,h,t⟩

def link (u v : ℕ) (x y : Word) := ((u,v)::y) ++ ((v,u)::x)
def Apart (x y : Word) := ∀ i, Mark x i → ¬Mark y i

theorem member : (a,b)∈link u v x y ↔
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) ∨ (a,b)∈x ∨ (a,b)∈y := by
  simp [link]; tauto

theorem part (g : Good (link u v x y)) (_h : u≠v) (t : Split (link u v x y) u v p)
    (s : Walk u x u) (w : Walk v y v) :
    (∀ a b, (a,b)∈x → p a ∧ p b) ∧ (∀ a b, (a,b)∈y → ¬p a ∧ ¬p b) := by
  have z := nodup_append.mp g.unique
  have A : Side x p := by
    intro a b r
    have m : (a,b)∈(v,u)::x := mem_cons_of_mem _ r
    exact t.2.2 _ _ (member.mpr (.inr (.inr (.inl r))))
      (z.2.2 (u,v) (by simp) _ m).symm (by rintro q; cases q; exact z.2.1.notMem r)
  have B : Side y p := by
    intro a b r
    exact t.2.2 _ _ (member.mpr (.inr (.inr (.inr r))))
      (by rintro q; cases q; exact z.1.notMem r)
      (z.2.2 _ (mem_cons_of_mem _ r) (v,u) (by simp))
  refine ⟨fun a b l => ?_,fun a b l => ?_⟩
  · have m := ((travel s A).2 _ _ l).mp t.1
    exact ⟨m,(A _ _ l).mp m⟩
  have m := mt ((travel w B).2 _ _ l).mpr t.2.1
  exact ⟨m,mt (B _ _ l).mpr m⟩

theorem cut (g : Good (link u v x y)) (h : u≠v) (w : Walk u (link u v x y) u) :
    Good x ∧ Good y ∧ Walk u x u ∧ Walk v y v ∧ Mark x u ∧ Mark y v ∧ Apart x y := by
  obtain ⟨p,t⟩ := g.tree u v (member.mpr (by simp)) h
  obtain ⟨c,l,r⟩ := split w
  cases r with
  | step r =>
    cases l with
    | step l =>
      have z := nodup_append.mp g.unique
      obtain ⟨a,b⟩ := part g h t r l
      have L (i j) (e : (i,j)∈link u v x y) (u' : p i) (v' : p j) : (i,j)∈x := by
        rcases member.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e|e
        · exact (t.2.1 v').elim
        · exact (t.2.1 u').elim
        · exact e
        exact ((b _ _ e).1 u').elim
      have R (i j) (e : (i,j)∈link u v x y) (u' : ¬p i) (v' : ¬p j) : (i,j)∈y := by
        rcases member.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e|e
        · exact (u' t.1).elim
        · exact (v' t.1).elim
        · exact (u' (a _ _ e).1).elim
        exact e
      have X (i j) (e : (i,j)∈x) : (i,j)∈link u v x y := member.mpr (.inr (.inr (.inl e)))
      have Y (i j) (e : (i,j)∈y) : (i,j)∈link u v x y := member.mpr (.inr (.inr (.inr e)))
      refine ⟨⟨z.2.1.of_cons,fun i j e => L _ _ (g.back _ _ (X _ _ e)) (a _ _ e).2 (a _ _ e).1,
        fun i j e => L _ _ (g.mark _ _ (X _ _ e)) (a _ _ e).1 (a _ _ e).1,?_⟩,
        ⟨z.1.of_cons,fun i j e => R _ _ (g.back _ _ (Y _ _ e)) (b _ _ e).2 (b _ _ e).1,
        fun i j e => R _ _ (g.mark _ _ (Y _ _ e)) (b _ _ e).1 (b _ _ e).1,?_⟩,r,l,
        L _ _ (g.mark u v (member.mpr (by simp))) t.1 t.1,
        R _ _ (g.mark v u (member.mpr (by simp))) t.2.1 t.2.1,
        fun i d e => (b _ _ e).1 (a _ _ d).1⟩
      · intro i j e f
        obtain ⟨q,s,t,m⟩ := g.tree _ _ (X _ _ e) f
        exact ⟨q,s,t,fun _ _ g => m _ _ (X _ _ g)⟩
      intro i j e f
      obtain ⟨q,s,t,m⟩ := g.tree _ _ (Y _ _ e) f
      exact ⟨q,s,t,fun _ _ g => m _ _ (Y _ _ g)⟩


theorem unique (g : Good x) (h : Good y) (l : Mark x u) (r : Mark y v)
    (d : Apart x y) : (link u v x y).Nodup := by
  have A : ¬ Mark y u := d _ l
  have B : ¬ Mark x v := fun m => d _ m r
  have s : u≠v := by rintro rfl; contradiction
  refine nodup_append.mpr ⟨nodup_cons.mpr ⟨fun t => A (h.mark _ _ t),h.unique⟩,
    nodup_cons.mpr ⟨fun t => B (g.mark _ _ t),g.unique⟩,?_⟩
  rintro ⟨i,j⟩ a _ b rfl
  rcases mem_cons.mp a with e|e <;> rcases mem_cons.mp b with f|f
  · cases e; cases f; contradiction
  · cases e; exact B (g.mark _ _ (g.back _ _ f))
  · cases f; exact A (h.mark _ _ (h.back _ _ e))
  exact d _ (g.mark _ _ f) (h.mark _ _ e)

theorem connect (g : Good x) (h : Good y) (l : Mark x u) (r : Mark y v)
    (d : Apart x y) : Split (link u v x y) u v (Mark x) := by
  refine ⟨l,fun z => d _ z r,?_⟩
  intro i j z e f
  rcases member.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|m|m
  · contradiction
  · contradiction
  · exact iff_of_true (g.mark _ _ m) (g.mark _ _ (g.back _ _ m))
  exact iff_of_false (fun t => d _ t (h.mark _ _ m))
    (fun t => d _ t (h.mark _ _ (h.back _ _ m)))

theorem extend (g : Good x) (h : Good y) (l : Mark x u) (r : Mark y v)
    (d : Apart x y) (e : (a,b)∈x) (s : a≠b) :
    ∃ p, Split (link u v x y) a b p := by
  classical
  obtain ⟨p,A,B,z⟩ := g.tree a b e s
  let q := fun i => if Mark x i then p i else p u
  have X (i : ℕ) (w : Mark x i) : q i=p i := ite_eq_left w
  have Y (i : ℕ) (w : Mark y i) : q i=p u := ite_eq_right (fun m => d _ m w)
  refine ⟨q,by rwa [X _ (g.mark _ _ e)],by rwa [X _ (g.mark _ _ (g.back _ _ e))],?_⟩
  intro i j w m n
  rcases member.mp w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|t|t
  · rw [X _ l,Y _ r]
  · rw [X _ l,Y _ r]
  · rw [X _ (g.mark _ _ t),X _ (g.mark _ _ (g.back _ _ t))]
    exact z _ _ t m n
  rw [Y _ (h.mark _ _ t),Y _ (h.mark _ _ (h.back _ _ t))]

theorem linking (g : Good x) (h : Good y) (l : Mark x u) (r : Mark y v)
    (d : Apart x y) (s : Walk u x u) (t : Walk v y v) :
    Good (link u v x y) ∧ Walk u (link u v x y) u := by
  have swap (i j) : (i,j)∈link u v x y → (i,j)∈link v u y x := by
    rw [member,member]; tauto
  have lift (a b : ℕ) (p : ℕ → Prop) (w : Split (link v u y x) a b p) :
      Split (link u v x y) a b p := ⟨w.1,w.2.1,fun i j e => w.2.2 _ _ (swap i j e)⟩
  have D : Apart y x := fun i a b => d i b a
  refine ⟨⟨unique g h l r d,?_,?_,?_⟩,append (.step t) (.step s)⟩
  · intro i j e
    rw [member] at e ⊢
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|f|f
    · simp
    · simp
    · exact .inr (.inr (.inl (g.back _ _ f)))
    exact .inr (.inr (.inr (h.back _ _ f)))
  · intro i j e
    unfold Mark
    rw [member] at e ⊢
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|f|f
    · exact .inr (.inr (.inl l))
    · exact .inr (.inr (.inr r))
    · exact .inr (.inr (.inl (g.mark _ _ f)))
    exact .inr (.inr (.inr (h.mark _ _ f)))
  intro i j e m
  rcases member.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|f|f
  · exact ⟨_,connect g h l r d⟩
  · exact ⟨_,lift _ _ _ (connect h g r l D)⟩
  · exact extend g h l r d f m
  obtain ⟨p,P⟩ := extend h g r l D f m
  exact ⟨p,lift _ _ p P⟩

theorem singleton (a : ℕ) : Good [(a,a)] ∧ Walk a [(a,a)] a := by
  refine ⟨⟨by simp,?_,?_,?_⟩,.step .nil⟩ <;> simp [Mark]

theorem component (h : Walk a x a) (m : Mark x u) (n : Mark x v) :
    ∀ p, Side x p → (p u ↔ p v) :=
  fun _ f => ((travel h f).2 _ _ m).symm.trans ((travel h f).2 _ _ n)

theorem cutAt (g : Good z) (w : Walk a z a) (m : (u,v)∈z) (h : u≠v) :
    ∃ l r x y, z=l++(u,v)::r ∧ r++l=y++(v,u)::x ∧
      Good x ∧ Good y ∧ Walk u x u ∧ Walk v y v ∧ Mark x u ∧ Mark y v ∧ Apart x y := by
  obtain ⟨l,r,e,q,t⟩ := atHandle g w m
  have b := q.back u v (by simp)
  rw [cons_append,mem_cons] at b
  obtain ⟨y,x,k⟩ := append_of_mem (b.resolve_left (by simp [Ne.symm h]))
  rw [cons_append,k] at q
  rw [k] at t
  exact ⟨l,r,x,y,e,k,cut q h (.step t)⟩

theorem reroot (g : Good x) (w : Walk a x a) (m : Mark x u) :
    ∃ l r, x=l++(u,u)::r ∧ Good ((u,u)::r++l) ∧ Walk u ((u,u)::r++l) u := by
  obtain ⟨l,r,z,h,t⟩ := atHandle g w m
  exact ⟨l,r,z,h,.step t⟩

end AlgorithmAnalysis.EulerTrees
