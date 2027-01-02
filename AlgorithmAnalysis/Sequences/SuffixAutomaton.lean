module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Suffix automata and distinct substrings

A state is the set of continuations that complete the current word to a
suffix. Equal sets share a row. Distinct sets are distinguished by a word
in their symmetric difference. The nonempty sets form a laminar family
of subsets of the suffixes.

The compiler counts state and letter pairs expanded. Set operations and
searches in the construction dictionary are separate from this count.
The compiled rows use integer pointers for matching.
-/
@[expose] public section
namespace AlgorithmAnalysis.SuffixAutomaton
open Finset
variable {b : ℕ}

abbrev Word (b : ℕ) := List (Fin b)
abbrev State (b : ℕ) := Finset (Word b)

def start (w : Word b) : State b := w.tails.toFinset

def step (q : State b) (c : Fin b) : State b :=
  (q.filter (fun x => x.head? = some c)).image List.tail

def read (q : State b) (p : Word b) := p.foldl step q
def state (w p : Word b) := read (start w) p

@[simp] theorem mem_step {q : State b} {c : Fin b} {u : Word b} :
    u ∈ step q c ↔ c::u ∈ q := by
  simp only [step,mem_image,mem_filter]
  constructor
  · rintro ⟨(_ | ⟨x,v⟩),⟨h,eq⟩,rfl⟩
    · simp at eq
    · simpa using (show x = c from by simpa using eq) ▸ h
  · intro h
    exact ⟨_,⟨h,rfl⟩,rfl⟩

@[simp] theorem mem_read {q : State b} {p u : Word b} : u ∈ read q p ↔ p ++ u ∈ q := by
  induction p generalizing q with
  | nil => simp [read]
  | cons x p ih =>
    change u ∈ read (step q x) p ↔ _
    simp [ih]

theorem mem_state {w p u : Word b} : u ∈ state w p ↔ p ++ u <:+ w := by
  simp [state,start,List.mem_tails]

theorem distinguish {q r : State b} (ne : q ≠ r) :
    ∃ p, ¬ ([] ∈ read q p ↔ [] ∈ read r p) := by
  by_contra! same
  exact ne (Finset.ext (fun p => by simpa using same p))

def prefixes (q : State b) : State b := q.biUnion fun s => s.inits.toFinset

theorem mem_prefixes {p : Word b} {q : State b} :
    p ∈ prefixes q ↔ ∃ v, p ++ v ∈ q := by
  simp only [prefixes,mem_biUnion,List.mem_toFinset,List.mem_inits,List.IsPrefix]
  constructor
  · rintro ⟨t,h,v,rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨_,h,v,rfl⟩

theorem factor {p w : Word b} :
    p ∈ prefixes (start w) ↔ p <:+: w := by
  simp only [mem_prefixes,start,List.mem_toFinset,List.mem_tails,List.IsSuffix,List.IsInfix]
  constructor
  · rintro ⟨v,u,rfl⟩
    exact ⟨u,v,List.append_assoc _ _ _⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨v,u,(List.append_assoc _ _ _).symm⟩

theorem factor_iff {p w : Word b} : (state w p).Nonempty ↔ p <:+: w := by
  rw [← factor,mem_prefixes]
  simp only [Finset.Nonempty,state,mem_read]

private theorem left_suffix {p r u : Word b} (h : p ++ u <:+ r ++ u) : p <:+ r := by
  obtain ⟨v,h⟩ := h
  exact ⟨v,List.append_cancel_right ((List.append_assoc _ _ _).trans h)⟩

theorem suffix_link {p r : Word b} (h : p <:+ r) (w : Word b) : state w r ⊆ state w p := by
  intro u hu
  rw [mem_state] at *
  obtain ⟨v,rfl⟩ := h
  exact List.IsSuffix.trans ⟨v,(List.append_assoc _ _ _).symm⟩ hu

theorem nested (w p r : Word b) : state w p ⊆ state w r ∨ state w r ⊆ state w p ∨
    Disjoint (state w p) (state w r) := by
  by_cases dis : Disjoint (state w p) (state w r)
  · exact .inr (.inr dis)
  obtain ⟨u,left,right⟩ := not_disjoint_iff.mp dis
  rcases List.suffix_or_suffix_of_suffix (mem_state.mp left) (mem_state.mp right) with h | h
  · exact .inr (.inl (suffix_link (left_suffix h) _))
  · exact .inl (suffix_link (left_suffix h) _)

/-- A laminar family of nonempty subsets of a nonempty finite set has at
most twice the ground set size minus one members. -/
theorem laminar_bound {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (f : Finset (Finset α)) (inside : ∀ x ∈ f, x.Nonempty ∧ x ⊆ s)
    (tree : ∀ x ∈ f, ∀ y ∈ f, x ⊆ y ∨ y ⊆ x ∨ Disjoint x y) :
    f.card + 1 ≤ 2 * s.card := by
  let proper := f.filter (· ≠ s)
  by_cases h : proper.Nonempty
  · obtain ⟨t,ht,maximal⟩ := exists_max_image proper card h
    obtain ⟨mem,ne⟩ := mem_filter.mp ht
    obtain ⟨pos,sub⟩ := inside t mem
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have size := card_sdiff_of_subset sub
    have small := card_pos.mpr pos
    let part (u : Finset α) := f.filter (· ⊆ u)
    have recur (u : Finset α) (non : u.Nonempty) (less : u.card < s.card) :
        (part u).card + 1 ≤ 2 * u.card := by
      apply laminar_bound u non
      · intro x hx
        obtain ⟨a,b⟩ := mem_filter.mp hx
        exact ⟨(inside _ a).1,b⟩
      · exact fun x hx y hy => tree x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have cover : f ⊆ insert s (part t ∪ part (s \ t)) := by
      intro x hx
      by_cases eq : x = s
      · exact mem_insert.mpr (.inl eq)
      apply mem_insert.mpr
      right
      simp only [part,mem_union,mem_filter,hx,true_and]
      rcases tree x hx t mem with le | le | d
      · exact .inl le
      · have e := eq_of_subset_of_card_le le (maximal x (mem_filter.mpr ⟨hx,eq⟩))
        exact .inl e.symm.subset
      · exact .inr (subset_sdiff.mpr ⟨(inside _ hx).2,d⟩)
    have a := recur t pos lt
    have c := recur (s \ t) (card_pos.mp (by omega)) (by omega)
    have u := card_union_le (part t) (part (s \ t))
    have i := (card_le_card cover).trans (card_insert_le _ _)
    omega
  · have sub : f ⊆ {s} := fun x hx => mem_singleton.mpr (by
      by_contra ne
      exact h ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩)
    have le := card_le_card sub
    rw [card_singleton] at le
    have := card_pos.mpr hs
    omega
termination_by s.card


theorem states_bound (w : Word b) (f : Finset (State b))
    (reach : ∀ q ∈ f, q = ∅ ∨ ∃ p, q = state w p) :
    f.card ≤ 2 * w.length + 2 := by
  have ground : (start w).Nonempty := ⟨w,by simp [start,List.mem_tails]⟩
  have sub (q : State b) (h : q ∈ f.erase ∅) : ∃ p, q = state w p :=
    (reach q (mem_erase.mp h).2).resolve_left (mem_erase.mp h).1
  have small := laminar_bound (start w) ground (f.erase ∅)
    (by
      intro q h
      refine ⟨ne_empty_iff_nonempty.mp (mem_erase.mp h).1,?_⟩
      obtain ⟨p,rfl⟩ := sub q h
      exact suffix_link List.nil_suffix w)
    (by
      intro q h r k
      obtain ⟨p,rfl⟩ := sub q h
      obtain ⟨u,rfl⟩ := sub r k
      exact nested w p u)
  have size : (start w).card ≤ w.length + 1 :=
    w.tails.toFinset_card_le.trans_eq (List.length_tails _)
  rw [card_erase_eq_ite] at small
  split at small <;> omega

theorem prefix_count (q : State b) (live : q.Nonempty) :
    (prefixes q).card = 1 + ∑ c : Fin b, (prefixes (step q c)).card := by
  let parts (c : Fin b) := (prefixes (step q c)).image (c::·)
  have fresh : [] ∉ univ.biUnion parts := by simp [parts]
  have eq : prefixes q = insert [] (univ.biUnion parts) := by
    ext u
    cases u with
    | nil => simpa [mem_prefixes,Finset.Nonempty] using live
    | cons c u => simp [parts,mem_prefixes]
  have dis : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint parts := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u x y
    obtain ⟨a,_,rfl⟩ := mem_image.mp x
    obtain ⟨a,_,e⟩ := mem_image.mp y
    exact ne (List.cons.inj e).1.symm
  rw [eq,card_insert_of_notMem fresh,card_biUnion dis,Nat.add_comm]
  congr 1
  exact sum_congr rfl fun c _ => card_image_of_injective _ fun _ _ h => (List.cons.inj h).2

structure Row (b : ℕ) where
  key : State b
  next : Vector ℕ b
  count : ℕ

abbrev Store (b : ℕ) := List (Row b)
def dead (b : ℕ) : Row b := ⟨∅,Vector.replicate b 0,0⟩
def keys (t : Store b) := t.map Row.key
def ptr (t : Store b) (q : State b) := (keys t).idxOf q
def get (t : Store b) (i : ℕ) := t[i]?.getD (dead b)

/-- The construction dictionary holds the state for each pointer.
Pointers are assigned in postorder, so all child counts are available. -/
def make (t : Store b) (q : State b) (child : Vector (State b) b) : Row b :=
  let edges := child.map (ptr t)
  ⟨q,edges,1 + ∑ c : Fin b, (get t edges[c]).count⟩

inductive Work | transition

def visit (f : Fin b → Store b → Measured Work (Store b)) :
    List (Fin b) → Store b → Measured Work (Store b)
  | [],t => .pure t
  | c::cs,t => (f c t).bind (visit f cs)

def fill : ℕ → State b → Store b → Measured Work (Store b)
  | 0,_,t => .pure t
  | h+1,q,t =>
    if q ∈ keys t then .pure t else
    let child := Vector.ofFn (step q)
    let z := visit (fun c => fill h child[c]) (List.finRange b) t
    ⟨z.value ++ [make z.value q child], z.cost + b⟩

structure Valid (w : Word b) (t : Store b) : Prop where
  sink : (∅ : State b) ∈ keys t
  nodup : (keys t).Nodup
  reachable : ∀ q ∈ keys t, q = ∅ ∨ ∃ p, q = state w p
  edges : ∀ r ∈ t, ∀ c : Fin b,
    r.next[c] < t.length ∧ (get t r.next[c]).key = step r.key c
  counts : ∀ r ∈ t, r.count = (prefixes r.key).card

variable {w : Word b} {q : State b} {t u : Store b}

theorem Valid.bound (ok : Valid w t) : t.length ≤ 2*w.length+2 := by
  have h := states_bound w (keys t).toFinset
    (fun q m => ok.reachable q (List.mem_toFinset.mp m))
  rwa [List.toFinset_card_of_nodup ok.nodup,keys,List.length_map] at h

theorem valid_dead (w : Word b) : Valid w [dead b] := by
  constructor <;> simp [keys,dead,get,prefixes,step]

theorem get_mem {i : ℕ} (lt : i < t.length) : get t i ∈ t := by
  simp [get,List.getElem?_eq_getElem lt]

theorem at_ptr (m : q ∈ keys t) : ptr t q < t.length ∧ (get t (ptr t q)).key = q := by
  have eq := List.idxOf_lt_length_iff.mpr m
  have lt : ptr t q < t.length := by simpa [ptr,keys] using eq
  refine ⟨lt,?_⟩
  rw [get,List.getElem?_eq_getElem lt]
  unfold keys at eq
  have val := List.getElem_idxOf eq
  rw [List.getElem_map] at val
  exact val

theorem child_ptr (child : Vector (State b) b) (c : Fin b) :
    (make t q child).next[c] = ptr t child[c] := by simp [make]


private theorem new_edges (q : State b) (t : Store b) (c : Fin b) :
    (make t q (Vector.ofFn (step q))).next[c] = ptr t (step q c) := by simp [make]

theorem Valid.extend (ok : Valid w t) (p : Word b) (reach : q = state w p)
    (fresh : q ∉ keys t) (ready : ∀ c, step q c ∈ keys t) :
    Valid w (t ++ [make t q (Vector.ofFn (step q))]) := by
  have non : q.Nonempty := ne_empty_iff_nonempty.mp (by rintro rfl; exact fresh ok.sink)
  let r := make t q (Vector.ofFn (step q))
  have eq : keys (t ++ [r]) = keys t ++ [q] := by simp [keys,r,make]
  constructor
  · exact (List.prefix_append t [r] |>.map Row.key).subset ok.sink
  · rw [eq,List.nodup_append_comm,List.singleton_append,List.nodup_cons]
    exact ⟨fresh,ok.nodup⟩
  · rw [eq]
    intro s h
    rcases List.mem_append.mp h with mem | m
    · exact ok.reachable s mem
    · exact .inr ⟨p,(List.mem_singleton.mp m).trans reach⟩
  · intro v mem c
    have h : v.next[c] < t.length ∧ (get t v.next[c]).key = step v.key c := by
      rcases List.mem_append.mp mem with m | m
      · exact ok.edges _ m _
      · rw [List.mem_singleton.mp m,new_edges]
        exact at_ptr (ready c)
    exact ⟨h.1.trans_le (List.prefix_append _ _).length_le,
      by rw [get,List.getElem?_append_left h.1]; exact h.2⟩
  · intro v mem
    rcases List.mem_append.mp mem with m | m
    · exact ok.counts _ m
    · rw [List.mem_singleton.mp m]
      change 1 + ∑ c : Fin b, (get t r.next[c]).count = (prefixes q).card
      rw [prefix_count q non]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [show r.next[c] = _ from new_edges q t c]
      obtain ⟨lt,key⟩ := at_ptr (ready c)
      rw [ok.counts _ (get_mem lt),key]

def height (q : State b) := q.sup List.length

theorem shorter {c : Fin b} (ne : step q c ≠ ∅) : height (step q c) < height q := by
  obtain ⟨u,mem,eq⟩ := exists_mem_eq_sup _ (ne_empty_iff_nonempty.mp ne) List.length
  unfold height
  rw [eq]
  exact le_sup (f:=List.length) (mem_step.mp mem)

structure Growth (w : Word b) (t : Store b) (h : ℕ) (z : Measured Work (Store b)) : Prop where
  valid : Valid w z.value
  extendsStore : t <+: z.value
  small : ∀ r ∈ keys z.value, r ∈ keys t ∨ height r < h
  cost : z.cost + t.length*b = z.value.length*b

private theorem idle (ok : Valid w t) (h : ℕ) : Growth w t h (.pure t) :=
  ⟨ok,List.prefix_refl _,fun _ m => .inl m,Nat.zero_add _⟩

private theorem traverse_spec {f : Fin b → Store b → Measured Work (Store b)}
    (child : ∀ c u, Valid w u → Growth w u (height q) (f c u) ∧ step q c ∈ keys (f c u).value)
    (ok : Valid w t) (cs : List (Fin b)) :
    let z := visit f cs t
    Growth w t (height q) z ∧ ∀ c ∈ cs, step q c ∈ keys z.value := by
  induction cs generalizing t with
  | nil => exact ⟨idle ok _,by simp⟩
  | cons c cs ih =>
    obtain ⟨left,found⟩ := child c t ok
    obtain ⟨right,rest⟩ := ih left.valid
    refine ⟨⟨right.valid,left.extendsStore.trans right.extendsStore,?_,?_⟩,?_⟩
    · intro r m
      exact (right.small _ m).elim (left.small _) .inr
    · simp only [visit,Measured.bind]
      have a := left.cost
      have z := right.cost
      omega
    · intro d h
      rcases List.mem_cons.mp h with rfl | m
      · exact (right.extendsStore.map Row.key).subset found
      · exact rest _ m

theorem fill_spec (w p : Word b) (fuel : ℕ) (ok : Valid w t)
    (room : state w p = ∅ ∨ height (state w p) < fuel) :
    let q := state w p
    let z := fill fuel q t
    Growth w t (height q+1) z ∧ q ∈ keys z.value := by
  induction fuel generalizing t p with
  | zero =>
    have e := room.resolve_right (Nat.not_lt_zero _)
    exact ⟨idle ok _,e.symm ▸ ok.sink⟩
  | succ fuel ih =>
    let q := state w p
    change Growth w t (height q+1) (fill _ q t) ∧ q ∈ keys (fill _ q t).value
    rw [fill]
    by_cases mem : q ∈ keys t
    · rw [ite_eq_left mem]
      exact ⟨idle ok _,mem⟩
    rw [ite_eq_right mem]
    have hq : height q < fuel+1 := room.resolve_left (by intro e; apply mem; change q = ∅ at e; rw [e]; exact ok.sink)
    let children := Vector.ofFn (step q)
    let f := fun c : Fin b => fill fuel children[c]
    have child (c : Fin b) (u : Store b) (valid : Valid w u) :
        Growth w u (height q) (f c u) ∧ step q c ∈ keys (f c u).value := by
      have eq : state w (p ++ [c]) = step q c := by simp [q,state,read]
      simp only [f,children,show (Vector.ofFn (step q))[c] = step q c by simp]
      by_cases empty : step q c = ∅
      · rw [empty]
        cases fuel with
        | zero => exact ⟨idle valid _,valid.sink⟩
        | succ k =>
          rw [fill,ite_eq_left valid.sink]
          exact ⟨idle valid _,valid.sink⟩
      have lt := shorter empty
      have prev := ih (p++[c]) valid (.inr (by rw [eq]; omega))
      rw [eq] at prev
      obtain ⟨grow,atKey⟩ := prev
      refine ⟨⟨grow.valid,grow.extendsStore,?_,grow.cost⟩,atKey⟩
      intro r h
      exact (grow.small _ h).imp_right (by omega)
    let z := visit f (List.finRange b) t
    obtain ⟨g,all⟩ := traverse_spec child ok (List.finRange b)
    have fresh : q ∉ keys z.value :=
      fun h => (g.small q h).elim mem (Nat.lt_irrefl _)
    have valid := g.valid.extend p (q:=q) rfl fresh (fun c => all c (List.mem_finRange c))
    let r := make z.value q children
    have eq : keys (z.value ++ [r]) = keys z.value ++ [q] := by simp [r,keys,make]
    refine ⟨⟨valid,g.extendsStore.trans (List.prefix_append z.value [r]),?_,?_⟩,?_⟩
    · intro v h
      change v ∈ keys (z.value ++ [r]) at h
      rw [eq] at h
      rcases List.mem_append.mp h with h | h
      · exact (g.small v h).imp_right (by omega)
      · exact .inr (by rw [List.mem_singleton.mp h]; omega)
    · change z.cost + b + t.length*b = (z.value ++ [r]).length*b
      have cost : z.cost + t.length*b = z.value.length*b := g.cost
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      omega
    · change q ∈ keys (z.value ++ [r])
      simp [eq]


/-- Compiled nodes retain no words or sets. -/
structure Node (b : ℕ) where
  accept : Bool
  live : Bool
  count : ℕ
  next : Vector ℕ b

def pack (r : Row b) : Node b := ⟨decide ([] ∈ r.key),decide (r.key ≠ ∅),r.count,r.next⟩

structure Index (b : ℕ) where
  nodes : Array (Node b)
  root : ℕ

def compact (w : Word b) (t : Store b) : Index b :=
  ⟨(t.map pack).toArray,ptr t (start w)⟩

def build (w : Word b) := (fill (w.length+1) (start w) [dead b]).map (compact w)

def Indexed (w : Word b) (a : Index b) : Prop :=
  ∃ t, Valid w t ∧ start w ∈ keys t ∧ a = compact w t

theorem build_spec (w : Word b) :
    let z := build w
    Indexed w z.value ∧ z.cost = (z.value.nodes.size - 1)*b ∧
    z.cost ≤ (2*w.length+1)*b := by
  have ht : height (state w []) ≤ w.length := by
    apply Finset.sup_le
    intro u hu
    simpa using (mem_state.mp hu).length_le
  obtain ⟨g,present⟩ := fill_spec w [] (w.length+1) (valid_dead w) (.inr (Nat.lt_succ_of_le ht))
  let z := fill (w.length+1) (start w) [dead b]
  have cost : z.cost + b = z.value.length*b := by simpa [state,read,z] using g.cost
  have size : z.value.length ≤ 2*w.length+2 := g.valid.bound
  have eq : z.cost = (z.value.length - 1)*b := by rw [Nat.sub_mul,Nat.one_mul]; omega
  refine ⟨⟨z.value,g.valid,present,rfl⟩,?_,eq.le.trans (Nat.mul_le_mul_right _ (by omega))⟩
  simpa only [build,Measured.map,compact,List.size_toArray,List.length_map] using eq

def node (a : Index b) (i : ℕ) : Node b := a.nodes[i]?.getD (pack (dead b))

def follow (a : Index b) : Word b → ℕ → Measured Work ℕ
  | [],i => .pure i
  | c::p,i => (Measured.tick Work (node a i).next[c]).bind (follow a p)

/-- Return suffix and substring membership in that order. -/
def matchWord (a : Index b) (p : Word b) := (follow a p a.root).map fun i =>
  let r := node a i
  (r.accept,r.live)

def distinct (a : Index b) := (node a a.root).count - 1

theorem node_compact (t : Store b) (i : ℕ) (w : Word b) :
    node (compact w t) i = pack (get t i) := by
  simp only [node,compact,List.getElem?_toArray,List.getElem?_map,get]
  cases t[i]? <;> rfl

theorem Valid.follow_spec (ok : Valid w t) (p : Word b) (i : ℕ) (lt : i < t.length) :
    let z := follow (compact w t) p i
    z.cost = p.length ∧ (get t z.value).key = read (get t i).key p := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons c p ih =>
    obtain ⟨small,eq⟩ := ok.edges _ (get_mem lt) c
    obtain ⟨cost,key⟩ := ih _ small
    rw [eq] at key
    simp only [follow,node_compact,pack,Measured.bind,Measured.tick,cost,
      List.length_cons,Nat.add_comm 1]
    exact ⟨trivial,key⟩

theorem Indexed.match_spec {a : Index b} (ok : Indexed w a) (p : Word b) :
    let z := matchWord a p
    (z.value.1 = true ↔ p <:+ w) ∧ (z.value.2 = true ↔ p <:+: w) ∧ z.cost = p.length := by
  obtain ⟨t,valid,root,rfl⟩ := ok
  obtain ⟨lt,eq⟩ := at_ptr root
  obtain ⟨cost,key⟩ := valid.follow_spec p _ lt
  rw [eq] at key
  change (get t (follow (compact w t) p (compact w t).root).value).key = state w p at key
  refine ⟨?_,?_,cost⟩
  · simp only [matchWord,Measured.map,node_compact,pack,decide_eq_true_eq,key,
      mem_state,List.append_nil]
  · simp only [matchWord,Measured.map,node_compact,pack,decide_eq_true_eq,key,
      ne_empty_iff_nonempty,factor_iff]

theorem Indexed.distinct_spec {a : Index b} (ok : Indexed w a) :
    distinct a = ((prefixes (start w)).erase []).card := by
  obtain ⟨t,valid,root,rfl⟩ := ok
  obtain ⟨lt,eq⟩ := at_ptr root
  have size := valid.counts _ (get_mem lt)
  rw [eq] at size
  have mem := factor.mpr (List.nil_infix (l:=w))
  change (node (compact w t) (ptr t (start w))).count - 1 = _
  rw [node_compact,card_erase_eq_ite,ite_eq_left mem]
  exact congrArg (· - 1) size

theorem distinct_words (w : Word b) :
    let f := (prefixes (start w)).erase []
    distinct (build w).value = f.card ∧ ∀ p, p ∈ f ↔ p ≠ [] ∧ p <:+: w :=
  ⟨(build_spec w).1.distinct_spec,fun _ => mem_erase.trans (and_congr_right fun _ => factor)⟩

theorem Indexed.distinguishable {a : Index b} (ok : Indexed w a) (i j : ℕ)
    (hi : i < a.nodes.size) (hj : j < a.nodes.size) (ne : i ≠ j) :
    ∃ p, (node a (follow a p i).value).accept ≠ (node a (follow a p j).value).accept := by
  obtain ⟨t,valid,_,rfl⟩ := ok
  simp only [compact,List.size_toArray,List.length_map] at hi hj
  have unique : (get t i).key ≠ (get t j).key := by
    intro h
    have nd : (t.map Row.key).Nodup := valid.nodup
    apply ne
    apply (nd.getElem_inj_iff (i:=i) (j:=j) (hi:=by simpa) (hj:=by simpa)).mp
    simpa only [get,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some,List.getElem_map] using h
  obtain ⟨p,d⟩ := distinguish unique
  refine ⟨p,fun h => d ?_⟩
  simp only [node_compact,pack,(valid.follow_spec p i hi).2,
    (valid.follow_spec p j hj).2] at h
  simpa only [decide_eq_true_eq] using iff_of_eq (congrArg (· = true) h)

end AlgorithmAnalysis.SuffixAutomaton
