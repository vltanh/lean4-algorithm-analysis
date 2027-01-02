module
public import AlgorithmAnalysis.Sequences.Mo
public import AlgorithmAnalysis.DataStructures.RangeRank
public import Mathlib.Data.Finset.Card

/-!
# Distinct values in a moving window

The cursor first expands to the interval spanning the old and requested
windows. It then contracts to the new window. This order lets disjoint and
empty ranges use the same add and remove operations. A change of one
endpoint by one unit edits one frequency, including in a crossed gap.
-/

@[expose] public section
namespace AlgorithmAnalysis.MoDistinct
open MoGrid Measured Finset RangeRank

structure State where
  counts : Array ℕ
  distinct : ℕ

def zero (k : ℕ) : State := ⟨Array.replicate k 0,0⟩

structure Tracks (s : State) (k : ℕ) (xs : List ℕ) : Prop where
  size : s.counts.size = k
  counts : ∀ x < k, s.counts[x]? = some (xs.count x)
  card : s.distinct = xs.toFinset.card

variable {s : State} {k : ℕ} {xs : List ℕ}

theorem empty (k : ℕ) : Tracks (zero k) k [] :=
  ⟨Array.size_replicate,fun x hx => by simp [zero,hx],by simp [zero]⟩

theorem Tracks.perm (v : Tracks s k xs) {ys : List ℕ} (p : xs.Perm ys) : Tracks s k ys := by
  have e : xs.toFinset = ys.toFinset := by ext; simp [p.mem_iff]
  exact ⟨v.size,fun x hx => by rw [v.counts x hx,p.count_eq],by rw [v.card,e]⟩

def put (s : State) (x : ℕ) : State :=
  let c := s.counts[x]?.getD 0
  ⟨s.counts.setIfInBounds x (c+1),s.distinct + if c=0 then 1 else 0⟩

def erase (s : State) (x : ℕ) : State :=
  let c := s.counts[x]?.getD 0
  ⟨s.counts.setIfInBounds x (c-1),s.distinct - if c=1 then 1 else 0⟩

theorem Tracks.put_spec (v : Tracks s k xs) {x : ℕ} (hx : x < k) :
    Tracks (put s x) k (x::xs) := by
  refine ⟨by simp [put,v.size],?_,?_⟩
  · intro y hy
    simp only [put,v.counts x hx,Option.getD_some,Array.getElem?_setIfInBounds,v.size,
      List.count_cons,beq_iff_eq,ite_eq_left hx]
    split
    · subst y; rfl
    · rw [v.counts y hy,Nat.add_zero]
  · simp only [put,v.counts x hx,Option.getD_some,v.card,List.toFinset_cons,List.count_eq_zero]
    by_cases mem : x ∈ xs
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr mem),ite_eq_right (not_not.mpr mem),Nat.add_zero]
    · rw [card_insert_of_notMem (fun h => mem (List.mem_toFinset.mp h)),ite_eq_left mem]

theorem Tracks.erase_spec {x : ℕ} (v : Tracks s k (x::xs)) (hx : x < k) :
    Tracks (erase s x) k xs := by
  refine ⟨by simp [erase,v.size],?_,?_⟩
  · intro y hy
    simp only [erase,v.counts x hx,Option.getD_some,Array.getElem?_setIfInBounds,v.size,
      List.count_cons,beq_iff_eq,ite_eq_left hx,ite_true,Nat.add_sub_cancel]
    by_cases e : x=y
    · subst y; simp
    · simp [e,v.counts y hy]
  · simp only [erase,v.counts x hx,Option.getD_some,v.card,List.toFinset_cons,List.count_cons,
      beq_self_eq_true,ite_true,Nat.add_eq_right,List.count_eq_zero]
    by_cases mem : x ∈ xs
    · simp [mem,insert_eq_of_mem (List.mem_toFinset.mpr mem)]
    · simp [mem,card_insert_of_notMem (show x ∉ xs.toFinset by simpa)]

inductive Edit | frequency

def enter (s : State) : List ℕ → Measured Edit State
  | [] => .pure s
  | x::l => (enter s l).bind fun t => tick Edit (put t x)

def leave (s : State) : List ℕ → Measured Edit State
  | [] => .pure s
  | x::l => (tick Edit (erase s x)).bind fun t => leave t l

theorem Tracks.enter_spec (v : Tracks s k xs) {ys : List ℕ} (keys : ∀ y ∈ ys, y < k) :
    Tracks (enter s ys).value k (ys++xs) ∧ (enter s ys).cost = ys.length := by
  induction ys with
  | nil => exact ⟨v,rfl⟩
  | cons y ys ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp keys
    obtain ⟨a,c⟩ := ih q
    exact ⟨a.put_spec p,by rw [enter]; simp [Measured.bind,c]⟩

theorem Tracks.leave_spec {ys : List ℕ} (v : Tracks s k (ys++xs)) (keys : ∀ y ∈ ys, y < k) :
    Tracks (leave s ys).value k xs ∧ (leave s ys).cost = ys.length := by
  induction ys generalizing s with
  | nil => exact ⟨v,rfl⟩
  | cons y ys ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp keys
    rw [List.cons_append] at v
    obtain ⟨a,c⟩ := ih (v.erase_spec p) q
    exact ⟨a,by simp [leave,Measured.bind,c,tick,Nat.add_comm]⟩

def segment (a : Array ℕ) (l r : ℕ) := (a.extract l r).toList

theorem segment_eq (a : Array ℕ) (l r : ℕ) : segment a l r = slice a.toList l r := by
  rw [segment,Array.toList_extract,List.extract_eq_take_drop,slice,List.drop_take]

theorem join {a : Array ℕ} {i j l : ℕ} (ij : i ≤ j) (jl : j ≤ l) :
    segment a i j ++ segment a j l = segment a i l := by
  simp only [segment_eq,slice,List.drop_take]
  have h := List.take_add (l:=a.toList.drop i) (i:=j-i) (j:=l-j)
  rw [List.drop_drop,Nat.add_sub_of_le ij,show j-i+(l-j)=l-i by omega] at h
  exact h.symm

theorem segment_length {a : Array ℕ} {l r : ℕ} (hr : r ≤ a.size) :
    (segment a l r).length = r-l := by
  rw [segment_eq,slice_length (by simpa using hr)]

def move (a : Array ℕ) (p q : Point) (s : State) : Measured Edit State :=
  let l := min p.1 q.1
  let r := max p.2 q.2
  (enter s (segment a l p.1)).bind fun u =>
    (enter u (segment a p.2 r)).bind fun v =>
      (leave v (segment a l q.1)).bind fun w =>
        leave w (segment a q.2 r)

theorem move_spec (a : Array ℕ) (keys : ∀ x ∈ a.toList, x < k) {p q : Point}
    (hp : Mo.Valid a.size p) (hq : Mo.Valid a.size q)
    (v : Tracks s k (segment a p.1 p.2)) :
    Tracks (move a p q s).value k (segment a q.1 q.2) ∧ (move a p q s).cost = dist p q := by
  let l := min p.1 q.1
  let r := max p.2 q.2
  have seg (i j : ℕ) : ∀ x ∈ segment a i j, x < k := by
    rw [segment_eq]
    exact fun x h => keys x (List.mem_of_mem_take (List.mem_of_mem_drop h))
  obtain ⟨u,c⟩ := v.enter_spec (seg l p.1)
  rw [join (min_le_left _ _) hp.1] at u
  obtain ⟨w,d⟩ := u.enter_spec (seg p.2 r)
  have b := w.perm List.perm_append_comm
  rw [join ((min_le_left _ _).trans hp.1) (le_max_left _ _),
      ← join ((min_le_right _ _).trans hq.1) (le_max_right _ _),
      ← join (min_le_right _ _) hq.1,List.append_assoc] at b
  obtain ⟨y,e⟩ := b.leave_spec (seg l q.1)
  obtain ⟨z,f⟩ := (y.perm List.perm_append_comm).leave_spec (seg q.2 r)
  refine ⟨z,?_⟩
  have le : r ≤ a.size := max_le hp.2 hq.2
  rw [segment_length (hp.1.trans hp.2)] at c
  rw [segment_length le] at d f
  rw [segment_length (hq.1.trans hq.2)] at e
  simp only [move,Measured.bind,dist]
  unfold l r at *
  omega

def visit (a : Array ℕ) (p : Point) (s : State) :
    List Point → Measured Edit (List (Point × ℕ))
  | [] => .pure []
  | q::qs => (move a p q s).bind fun u =>
    (visit a q u qs).map ((q,u.distinct)::·)

def result (a : Array ℕ) (q : Point) := (q,(slice a.toList q.1 q.2).toFinset.card)

theorem visit_spec (a : Array ℕ) (keys : ∀ x ∈ a.toList, x < k) {p : Point}
    (hp : Mo.Valid a.size p) (v : Tracks s k (segment a p.1 p.2))
    {qs : List Point} (valid : ∀ q ∈ qs, Mo.Valid a.size q) :
    (visit a p s qs).value = qs.map (result a) ∧ (visit a p s qs).cost = walk p qs := by
  induction qs generalizing p s with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨hq,t⟩ := List.forall_mem_cons.mp valid
    obtain ⟨u,d⟩ := move_spec a keys hp hq v
    obtain ⟨b,c⟩ := ih hq u t
    simp only [visit,Measured.bind,Measured.map,b,c,d,u.card,segment_eq,List.map_cons,result,walk]
    exact ⟨trivial,trivial⟩

def solve (k B : ℕ) (a : Array ℕ) (qs : List Point) :=
  visit a (0,0) (zero k) (Mo.schedule B qs).value

theorem solve_spec (a : Array ℕ) (keys : ∀ x ∈ a.toList, x < k)
    {B : ℕ} (pos : 0 < B) {qs : List Point} (valid : ∀ q ∈ qs, Mo.Valid a.size q) :
    let z := solve k B a qs
    z.value.Perm (qs.map (result a)) ∧
    z.cost = walk (0,0) (Mo.schedule B qs).value ∧
    z.cost ≤ Mo.budget a.size B qs.length ∧
    (Mo.schedule B qs).cost ≤ Frequency.sortBudget qs.length := by
  obtain ⟨p,c,b⟩ := Mo.schedule_spec a.size B pos qs valid
  have h : Tracks (zero k) k (segment a 0 0) := by simpa [segment_eq,slice] using empty k
  obtain ⟨eq,e⟩ := visit_spec a keys (p:=(0,0)) (by simp [Mo.Valid]) h
    (qs:=(Mo.schedule B qs).value) (fun q hq => valid q (p.mem_iff.mp hq))
  exact ⟨eq ▸ p.map _,e,e.le.trans b,c⟩

end AlgorithmAnalysis.MoDistinct
