module
public import AlgorithmAnalysis.DataStructures.Subtree
public import AlgorithmAnalysis.DataStructures.Fenwick

/-!
# Subtree sums from child lists

A preorder traversal assigns a half-open interval to each occurrence
and builds the ordered forest used by the path-based representation.
Distinct labels let us interpret interval containment as reachability
in the original adjacency lists. Fenwick cells store vertex weights.
-/
@[expose] public section
namespace AlgorithmAnalysis.SubtreeIndex
open Reroot Forest Measured
variable {α : Type}

structure Entry (α : Type) where
  key : α
  lo : ℕ
  hi : ℕ
  deriving Repr, DecidableEq

structure Order (α : Type) where
  shape : Forest
  len : ℕ
  emit : List (Entry α) → List (Entry α)

variable (row : α → List α)

/-- Height fuel limits descent. Traversing siblings does not consume it. -/
def traverse : ℕ → List α → ℕ → Measured Visit (Order α)
  | 0,_,_ | _+1,[],_ => .pure ⟨nil,0,id⟩
  | d+1,x::xs,i =>
    (traverse d (row x) (i+1)).bind fun a =>
    let j := i+1+a.len
    (traverse (d+1) xs j).bind fun b =>
    tick Visit ⟨cons a.shape b.shape,1+a.len+b.len,fun tail => ⟨x,i,j⟩ :: a.emit (b.emit tail)⟩
termination_by d xs => (d,xs.length)

inductive Layout : List α → Forest → ℕ → List (Entry α) → Prop
  | nil {i} : Layout [] nil i []
  | cons {x xs l r i a b} :
      Layout (row x) l (i+1) a → Layout xs r (i+1+a.length) b →
      Layout (x::xs) (cons l r) i (⟨x,i,i+1+a.length⟩ :: (a++b))

variable {row} {t : Forest} {xs : List α} {i : ℕ} {es : List (Entry α)}

theorem Layout.length (s : Layout row xs t i es) : es.length = size t := by
  induction s <;> simp [size, *]; omega

theorem Layout.numbered (s : Layout row xs t i es) :
    es.map Entry.lo = List.range' i es.length := by
  induction s with
  | nil => rfl
  | cons a b hl hr => simp only [List.map_cons,List.map_append,hl,hr,List.range'_append_1,
      List.length_cons,List.length_append,List.range'_succ]

theorem Layout.bounds (s : Layout row xs t i es) {e} (h : e ∈ es) :
    i ≤ e.lo ∧ e.lo < e.hi ∧ e.hi ≤ i + es.length := by
  induction s with
  | nil => contradiction
  | cons a b hl hr =>
    simp only [List.length_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | v
    · simp; omega
    · rcases List.mem_append.mp v with u|u
      · have := hl u; omega
      · have := hr u; omega

/-- A decreasing natural rank bounds the number of rows on a path. -/
theorem traverse_spec (rank : α → ℕ) (down : ∀ x y, y ∈ row x → rank y < rank x)
    (d : ℕ) (top : ∀ x ∈ xs, rank x < d) (i : ℕ) :
    let run := traverse row d xs i
    let z := run.value
    let a := z.emit []
    Layout row xs z.shape i a ∧ run.cost = a.length ∧ z.len = a.length ∧
    ∀ tail, z.emit tail = a ++ tail := by
  induction d generalizing xs i with
  | zero =>
    cases xs with
    | nil => rw [traverse]; exact ⟨.nil,rfl,rfl,fun _ => rfl⟩
    | cons x xs => have := top x (by simp); omega
  | succ d ih =>
    induction xs generalizing i with
    | nil => rw [traverse]; exact ⟨.nil,rfl,rfl,fun _ => rfl⟩
    | cons x xs hi =>
      obtain ⟨l,lc,ll,le⟩ := ih (xs:=row x) (fun y m => by
        have := top x (by simp); have := down x y m; omega) (i+1)
      obtain ⟨r,rc,rl,re⟩ := hi (fun y m => top y (List.mem_cons_of_mem _ m))
        (i+1+((traverse row d (row x) (i+1)).value.emit []).length)
      rw [traverse]
      simp only [Measured.bind,tick,ll,lc,rc,rl]
      generalize traverse row d (row x) (i+1) = p at *
      generalize traverse row (d+1) xs _ = q at *
      simp only [le (q.value.emit []),List.length_cons,List.length_append]
      refine ⟨.cons l r,by omega,by omega,fun tail => ?_⟩
      rw [le (q.value.emit tail),re tail,List.cons_append,List.append_assoc]

/-- The entry times agree with the stamps in the ordered forest. -/
theorem Layout.intervals (s : Layout row xs t i es) (out : List (ℤ × ℤ)) :
    (emitIntervals (cache t) i out).value =
      es.map (fun e => ((e.lo : ℤ),(e.hi : ℤ))) ++ out := by
  induction s generalizing out with
  | nil => rfl
  | @cons x xs l r i a b u v hl hr =>
    have eq : n l = a.length := by rw [u.length,size_eq]; rfl
    simp only [cache,emitIntervals,Measured.bind,tick,eq,← add_assoc]
    simp only [Nat.cast_add,Nat.cast_one] at hl hr
    simp [hl,hr,List.append_assoc]

inductive Reach (row : α → List α) : α → α → Prop
  | self {x} : Reach row x x
  | next {x y z} : y ∈ row x → Reach row y z → Reach row x z

theorem Layout.keys (s : Layout row xs t i es) (z : α) :
    z ∈ es.map Entry.key ↔ ∃ x ∈ xs, Reach row x z := by
  induction s with
  | nil => simp
  | cons _ _ hl hr =>
    simp only [List.map_cons,List.map_append,List.mem_cons,List.mem_append,hl,hr]
    constructor
    · rintro (rfl|⟨x,h,r⟩|⟨x,h,r⟩)
      · exact ⟨_,.inl rfl,.self⟩
      · exact ⟨_,.inl rfl,.next h r⟩
      · exact ⟨x,.inr h,r⟩
    · rintro ⟨x,rfl|h,r⟩
      · cases r with
        | self => exact .inl rfl
        | next h r => exact .inr (.inl ⟨_,h,r⟩)
      · exact .inr (.inr ⟨x,h,r⟩)

theorem Layout.descendants (s : Layout row xs t i es) {e : Entry α} (u : e ∈ es) (z : α) :
    Reach row e.key z ↔ ∃ f ∈ es, f.key = z ∧ e.lo ≤ f.lo ∧ f.lo < e.hi := by
  induction s with
  | nil => contradiction
  | @cons x xs l r i a b left right hl hr =>
    rcases List.mem_cons.mp u with rfl|u
    · constructor
      · intro reach
        cases reach with
        | self => exact ⟨_,List.mem_cons_self,rfl,le_rfl,by dsimp; omega⟩
        | next h t =>
          obtain ⟨f,v,w⟩ := List.mem_map.mp ((left.keys z).mpr ⟨_,h,t⟩)
          have := left.bounds v
          exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ v),w,by dsimp; omega,by dsimp; omega⟩
      · rintro ⟨f,m,w,_,v⟩
        subst z
        rcases List.mem_cons.mp m with rfl|m
        · exact .self
        rcases List.mem_append.mp m with m|m
        · obtain ⟨_,u,t⟩ := (left.keys _).mp (List.mem_map_of_mem (f:=Entry.key) m)
          exact .next u t
        · exact absurd v (Nat.not_lt.mpr (right.bounds m).1)
    · rcases List.mem_append.mp u with u|u
      · rw [hl u]
        constructor
        · rintro ⟨f,h,t⟩
          exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ h),t⟩
        · rintro ⟨f,m,w,lo,hi⟩
          have := left.bounds u
          rcases List.mem_cons.mp m with rfl|m
          · dsimp at lo; omega
          rcases List.mem_append.mp m with m|m
          · exact ⟨f,m,w,lo,hi⟩
          · have := right.bounds m; omega
      · rw [hr u]
        constructor
        · rintro ⟨f,h,t⟩
          exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ h),t⟩
        · rintro ⟨f,m,w,lo,hi⟩
          have := right.bounds u
          rcases List.mem_cons.mp m with rfl|m
          · dsimp at lo; omega
          rcases List.mem_append.mp m with m|m
          · have := left.bounds m; omega
          · exact ⟨f,m,w,lo,hi⟩

theorem Layout.subtree (s : Layout row xs t i es) (tree : (es.map Entry.key).Nodup)
    {e f : Entry α} (u : e ∈ es) (v : f ∈ es) :
    Reach row e.key f.key ↔ e.lo ≤ f.lo ∧ f.lo < e.hi := by
  rw [s.descendants u]
  refine ⟨?_,fun h => ⟨_,v,rfl,h⟩⟩
  rintro ⟨g,w,eq,h⟩
  obtain rfl := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ tree)).mp tree g w f v eq
  exact h

theorem Layout.address (s : Layout row xs t 0 es) {j : ℕ} (hj : j < es.length) :
    es[j].lo = j := by
  have h := congrArg (fun l : List ℕ => l[j]?) s.numbered
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,
    List.getElem?_range' hj,Nat.one_mul,Nat.zero_add,Option.some.injEq] using h

open Fenwick RankCarry Finset

def read (es : List (Entry α)) (w : α → ℤ) (j : ℕ) : ℤ :=
  (es[j]?.map fun f => w f.key).getD 0

def build (es : List (Entry α)) (w : α → ℤ) := buildFrom es.length (read es w)

theorem build_spec (es : List (Entry α)) (w : α → ℤ) :
    Represents (build es w).value es.length (read es w) ∧
    (build es w).cost = es.length - pop es.length := by
  obtain ⟨h,c⟩ := buildFrom_spec es.length (read es w)
  exact ⟨h, by unfold build; omega⟩

def subtree (f : Tree) (e : Entry α) := query f e.lo e.hi

theorem subtree_spec (s : Layout row xs t 0 es) (tree : (es.map Entry.key).Nodup)
    {e : Entry α} (u : e ∈ es) {f : Tree} {w : α → ℤ}
    (rep : Represents f es.length (read es w)) :
    let z := subtree f e
    z.cost = pop e.lo + pop e.hi ∧ z.cost ≤ 2 * bits es.length ∧
      ∃ js : Finset ℕ, (∀ j, j ∈ js ↔ ∃ a, es[j]? = some a ∧ Reach row e.key a.key) ∧
        z.value = ∑ j ∈ js, read es w j := by
  obtain ⟨_,l,r⟩ := s.bounds u
  obtain ⟨eq,c,b⟩ := rep.query_spec l.le (show e.hi ≤ es.length by omega)
  refine ⟨c,b,Ico e.lo e.hi,fun j => ?_,eq⟩
  rw [mem_Ico]
  constructor
  · intro hj
    have m : j < es.length := by omega
    exact ⟨_,List.getElem?_eq_getElem m,(s.subtree tree u (List.getElem_mem m)).mpr
      (by rw [s.address m]; exact hj)⟩
  · rintro ⟨a,h,q⟩
    obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp h
    simpa only [s.address m] using (s.subtree tree u (List.getElem_mem m)).mp q

def change (f : Tree) (e : Entry α) (δ : ℤ) := add f e.lo δ

theorem change_spec [DecidableEq α] (s : Layout row xs t 0 es)
    (tree : (es.map Entry.key).Nodup) {e : Entry α} (u : e ∈ es) {f : Tree} {w : α → ℤ}
    (rep : Represents f es.length (read es w)) (δ : ℤ) :
    let z := change f e δ
    Represents z.value es.length (read es (fun v => if e.key = v then w v + δ else w v)) ∧
      z.cost ≤ bits es.length := by
  obtain ⟨v,c,_⟩ := rep.add_spec e.lo δ
  refine ⟨v.congr ?_,c⟩
  intro j hj
  have eq : e.lo = j ↔ e.key = es[j].key := by
    constructor
    · intro h
      obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp u
      rw [s.address m] at h
      subst i; rfl
    · intro h
      have := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ tree)).mp tree
        e u _ (List.getElem_mem hj) h
      rw [this,s.address hj]
  simp [RangeSums.bump,eq,read,hj]

end AlgorithmAnalysis.SubtreeIndex
