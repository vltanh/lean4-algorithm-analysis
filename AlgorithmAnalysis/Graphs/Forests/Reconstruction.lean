module
public import AlgorithmAnalysis.Graphs.Forests.Disjoint

/-!
# Kruskal reconstruction forests

Each successful union creates an internal node dated by the position
of the edge in the stream. The two subtrees below it describe the
components just before the merge. Union by size supplies an auxiliary
forest with the same partitions at every threshold.
-/
@[expose] public section
namespace AlgorithmAnalysis.Disjoint
variable {V : Type} {f g h : V → V} {es fs : List (V × V)}

theorem ClosureOf.chain (a : ClosureOf f g es) (b : ClosureOf g h fs) :
    ClosureOf f h (es ++ fs) := by
  refine ⟨fun i j e => b.1 _ _ (a.1 _ _ e),?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with l|r
    · exact b.1 _ _ (a.2.1 _ l)
    · exact b.2.1 _ r
  · intro R eq u v
    exact b.2.2 R eq (a.2.2 R eq u (fun _ he => v _ (List.mem_append_left _ he)))
      (fun _ he => v _ (List.mem_append_right _ he))

theorem ClosureOf.snoc (a : ClosureOf id f es) {x y : V}
    (b : ∀ i j, g i = g j ↔ Joined f x y i j) :
    ClosureOf id g (es ++ [(x,y)]) :=
  a.chain ((show ClosureOf g g [] from
    ⟨fun _ _ e => e, by simp, fun _ _ base _ => base⟩).cons b)

theorem ClosureOf.early (a : ClosureOf id f es) {x y : V} {k : ℕ}
    (p : Connected (es.take k) x y) : f x = f y := by
  induction p with
  | rel i j e => exact a.2.1 (i,j) (List.mem_of_mem_take e)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ p q => exact p.trans q

namespace Reconstruction
open Measured

inductive Tree (V : Type)
  | leaf (v : V)
  | fork (time : ℕ) (left right : Tree V)
  deriving Repr

def contains (x : V) : Tree V → Prop
  | .leaf v => x=v
  | .fork _ l r => contains x l ∨ contains x r

/-- The two leaves have a common ancestor of timestamp at most k.
Leaves themselves have timestamp zero. -/
def together (k : ℕ) (x y : V) : Tree V → Prop
  | .leaf v => x=v ∧ y=v
  | .fork d l r => if d ≤ k then
      (contains x l ∨ contains x r) ∧ (contains y l ∨ contains y r)
    else together k x y l ∨ together k x y r

theorem diagonal (k : ℕ) (x : V) (s : Tree V) : together k x x s ↔ contains x s := by
  induction s with
  | leaf => simp [together,contains]
  | fork d l r left right => rw [together,contains]; split <;> simp [left,right]

structure Index (V : Type) where
  table : Table V
  day : V → ℕ
  tree : V → Tree V

def barrier (s : Index V) (k : ℕ) (x : V) := s.table.parent x = x ∨ k < s.day x

variable [Fintype V] [DecidableEq V] {s : Index V}

structure History (es : List (V × V)) (s : Index V) (f : V → V) : Prop where
  dsu : Valid s.table f
  classes : ClosureOf id f es
  dates : ∀ x, s.day x ≤ es.length
  paths : ∀ k x, s.day x ≤ k → Connected (es.take k) x (s.table.parent x)
  separate : ∀ k x y, barrier s k x → barrier s k y → Connected (es.take k) x y → x=y
  split : ∀ r, f r = r → ∀ k x y,
    together k x y (s.tree r) ↔ Connected (es.take k) x y ∧ f x = r

theorem History.mem (a : History es s f) {r : V} (hr : f r = r) (x : V) :
    contains x (s.tree r) ↔ f x = r := by
  rw [← diagonal 0,a.split _ hr]
  exact and_iff_right (.refl _)

def initial (V : Type) : Index V := ⟨empty V,fun _ => 0,.leaf⟩

theorem initial_spec (V : Type) [Fintype V] [DecidableEq V] :
    History [] (initial V) id := by
  have a : ClosureOf (id : V → V) id [] := ⟨fun _ _ e => e,by simp, fun _ _ b _ => b⟩
  refine ⟨valid_empty _,a,fun _ => Nat.le_refl _,fun _ _ _ => .refl _,
    fun _ _ _ _ _ e => a.early e,?_⟩
  intro r _ k x y
  simp only [initial,together,List.take_nil,← a.connected_iff,id_eq]
  grind

theorem History.extra (a : History es s f) {x y : V} (same : f x = f y) :
    History (es ++ [(x,y)]) s f := by
  have b := a.classes.snoc (g := f) (x := x) (y := y) (by intros; unfold Joined; grind)
  have e (k : ℕ) (i j : V) :
      Connected ((es ++ [(x,y)]).take k) i j ↔ Connected (es.take k) i j := by
    by_cases h : k ≤ es.length
    · rw [List.take_append_of_le_length h]
    · rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by omega),
        ← b.connected_iff,← a.classes.connected_iff]
  exact ⟨a.dsu,b,fun i => by have := a.dates i; simp; omega,
    fun k i h => (e _ _ _).mpr (a.paths k i h),
    fun k i j u v h => a.separate k i j u v ((e _ _ _).mp h),
    fun r hr k i j => by rw [e,a.split r hr]⟩

def join (s : Index V) (d : ℕ) (u v : V) : Index V :=
  ⟨link s.table u v,Function.update s.day u d,
    Function.update s.tree v (.fork d (s.tree u) (s.tree v))⟩

theorem History.merge (a : History es s f) {x y u v : V}
    (hu : f u = u) (hv : f v = v) (ne : u ≠ v) (small : s.table.size u ≤ s.table.size v)
    (joinEq : ∀ i j, relabel f u v i = relabel f u v j ↔ Joined f x y i j) :
    History (es ++ [(x,y)]) (join s (es.length+1) u v) (relabel f u v) := by
  have b := a.classes.snoc joinEq
  have d := a.dsu.link_valid hu hv ne small
  have dates (i : V) : (join s (es.length+1) u v).day i ≤ (es ++ [(x,y)]).length := by
    have := a.dates i
    by_cases e : i=u <;> simp [join,e]; omega
  refine ⟨d,b,dates,?_,?_,?_⟩
  · intro k i he
    by_cases h : k ≤ es.length
    · rw [List.take_append_of_le_length h]
      have e : i ≠ u := by rintro rfl; simp [join] at he; omega
      simp only [join,link,Function.update_of_ne e] at he ⊢
      exact a.paths _ _ he
    · rw [List.take_of_length_le (by simp; omega),← b.connected_iff]
      exact (d.same _).symm
  · intro k i j hi hj he
    by_cases h : k ≤ es.length
    · have old (z : V) (p : barrier (join s (es.length+1) u v) k z) : barrier s k z := by
        by_cases e : z=u
        · subst z; exact .inl ((a.dsu.root _).mpr hu)
        · simpa [barrier,join,link,e] using p
      rw [List.take_append_of_le_length h] at he
      exact a.separate _ _ _ (old _ hi) (old _ hj) he
    · have fix (z : V) (p : barrier (join s (es.length+1) u v) k z) : relabel f u v z = z := by
        apply (d.root _).mp
        refine p.resolve_right (by have := dates z; simp at this; omega)
      rw [List.take_of_length_le (by simp; omega),← b.connected_iff,fix i hi,fix j hj] at he
      exact he
  · intro r hr k i j
    obtain ⟨fr,nr⟩ := (relabel_fixed ne hv).mp hr
    by_cases rv : r=v
    · subst r
      simp only [join,Function.update_self,together]
      split
      next le =>
        rw [List.take_of_length_le (by simp; omega),← b.connected_iff,a.mem hu,a.mem hv,
          a.mem hu,a.mem hv]
        unfold relabel
        split <;> split <;> grind
      next lt =>
        rw [List.take_append_of_le_length (by omega),a.split u hu,a.split v hv]
        unfold relabel
        split <;> grind
    · simp only [join,Function.update_of_ne rv,a.split r fr]
      by_cases h : k ≤ es.length
      · rw [List.take_append_of_le_length h]
        unfold relabel
        split <;> grind
      · rw [List.take_of_length_le (by omega),List.take_of_length_le (by simp; omega),
          ← a.classes.connected_iff,← b.connected_iff]
        unfold relabel
        split <;> split <;> grind

def update (s : Index V) (d : ℕ) (x y : V) : Measured Read (Index V) :=
  (find s.table x).bind fun u => (find s.table y).map fun v =>
    if u=v then s else if s.table.size u ≤ s.table.size v then join s d u v else join s d v u

def budget (V : Type) [Fintype V] := 1 + Nat.log 2 (Fintype.card V)

theorem History.update_spec (a : History es s f) (x y : V) :
    (update s (es.length+1) x y).Ensures (2 * budget V)
      fun u => ∃ g, History (es ++ [(x,y)]) u g := by
  simp only [update,Measured.bind,Measured.map,a.dsu.find_eq,Ensures]
  refine ⟨by unfold budget; have := (a.dsu.find_spec x).1; have := (a.dsu.find_spec y).1; omega,?_⟩
  split
  next e => exact ⟨_,a.extra e⟩
  next ne =>
    split
    next le => exact ⟨_,a.merge (a.dsu.fixed _) (a.dsu.fixed _) ne le (relabel_eq f x y)⟩
    next gt =>
      exact ⟨_,a.merge (a.dsu.fixed _) (a.dsu.fixed _) (Ne.symm ne) (le_of_not_ge gt)
        (fun i j => (relabel_eq f y x i j).trans (joined_swap f y x i j))⟩

def process : List (V × V) → ℕ → Index V → Measured Read (Index V)
  | [],_,s => .pure s
  | (x,y)::fs,d,s => (update s (d+1) x y).bind (process fs (d+1))

theorem History.process_spec (a : History es s f) (fs : List (V × V)) :
    (process fs es.length s).Ensures (2*fs.length*budget V)
      fun u => ∃ g, History (es ++ fs) u g := by
  induction fs generalizing es f s with
  | nil => exact ⟨Nat.zero_le _,_,by simpa⟩
  | cons e fs ih =>
    obtain ⟨x,y⟩ := e
    rw [process,List.length_cons,Nat.mul_succ,Nat.add_comm (2*fs.length),Nat.add_mul]
    apply (a.update_spec x y).bind
    rintro t ⟨g,h⟩
    simpa using ih h

def build (es : List (V × V)) := process es 0 (initial V)

theorem build_spec (es : List (V × V)) :
    (build es).Ensures (2*es.length*budget V) (fun s => ∃ f, History es s f) :=
  (initial_spec V).process_spec es

end Reconstruction
end AlgorithmAnalysis.Disjoint
