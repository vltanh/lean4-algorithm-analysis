module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-! A continuation-state ε-NFA. Each occurrence in the syntax gives
one state, sharing identical continuations. A configuration consists
of that state and the remaining input, represented by an input offset.
Cycles through nullable stars are handled by marking configurations. -/

@[expose] public section
namespace AlgorithmAnalysis.Regex

inductive R
  | fail
  | eps
  | lit (x : ℕ)
  | alt (a b : R)
  | seq (a b : R)
  | star (a : R)
  deriving DecidableEq

def size : R → ℕ
  | .alt a b | .seq a b => 1 + size a + size b
  | .star a => 1 + size a
  | _ => 1

abbrev Word := List ℕ
abbrev State := List R
abbrev Config := State × Word

inductive Matches : R → Word → Prop
  | eps : Matches .eps []
  | lit (x) : Matches (.lit x) [x]
  | left {a b w} (m : Matches a w) : Matches (.alt a b) w
  | right {a b w} (m : Matches b w) : Matches (.alt a b) w
  | seq {a b u v} (x : Matches a u) (y : Matches b v) : Matches (.seq a b) (u++v)
  | nil {a} : Matches (.star a) []
  | more {a u v} (x : Matches a u) (y : Matches (.star a) v) : Matches (.star a) (u++v)

def states : R → State → List State
  | .alt a b,q => (.alt a b::q)::(states a q ++ states b q)
  | .seq a b,q => (.seq a b::q)::(states a (b::q) ++ states b q)
  | .star a,q => (.star a::q)::states a (.star a::q)
  | a,q => [a::q]

def next : Config → List Config
  | (.eps::q,w) => [(q,w)]
  | (.lit x::q,y::w) => if x = y then [(q,w)] else []
  | (.alt a b::q,w) => [(a::q,w),(b::q,w)]
  | (.seq a b::q,w) => [(a::b::q,w)]
  | (.star a::q,w) => [(q,w),(a::.star a::q,w)]
  | _ => []

theorem count (r : R) (q : State) : (states r q).length = size r := by
  induction r generalizing q <;> simp_all [states,size] <;> omega

theorem degree (z : Config) : (next z).length ≤ 2 := by
  obtain ⟨q,w⟩ := z
  cases q with
  | nil => simp [next]
  | cons r q =>
    cases r <;> cases w <;> simp [next]
    split <;> simp

theorem entry (r : R) (q : State) : r::q ∈ states r q := by cases r <;> simp [states]

theorem closed (r : R) (q : State) {s t : State} {u v : Word}
    (mem : s ∈ states r q) (move : (t,v) ∈ next (s,u)) :
    (t = q ∨ t ∈ states r q) ∧ v <:+ u := by
  induction r generalizing q s t u v with
  | fail => simp [states] at mem; simp [mem,next] at move
  | eps =>
    simp [states] at mem
    simp [mem,next] at move
    simp [move.1,move.2]
  | lit x =>
    simp [states] at mem
    subst s
    cases u with
    | nil => simp [next] at move
    | cons y u =>
      rw [next] at move
      split at move <;> simp at move
      exact ⟨.inl move.1,move.2.symm ▸ List.suffix_cons _ _⟩
  | alt a b ih jh =>
    simp only [states,List.mem_cons,List.mem_append] at mem ⊢
    rcases mem with rfl|m|m
    · simp [next] at move
      rcases move with e|e <;> simp [e.1,e.2,entry]
    · have := ih q m move; tauto
    · have := jh q m move; tauto
  | seq a b ih jh =>
    simp only [states,List.mem_cons,List.mem_append] at mem ⊢
    rcases mem with rfl|m|m
    · simp [next] at move
      simp [move.1,move.2,entry]
    · have := ih (b::q) m move
      have := entry b q
      grind
    · have := jh q m move; tauto
  | star a ih =>
    simp only [states,List.mem_cons] at mem ⊢
    rcases mem with rfl|m
    · simp [next] at move
      rcases move with e|e <;> simp [e.1,e.2,entry]
    · have := ih (.star a::q) m move; tauto

inductive Accept : Config → Prop
  | endOfInput : Accept ([],[])
  | step {x y} (h : y ∈ next x) (a : Accept y) : Accept x

theorem push {r : R} {u : Word} (m : Matches r u) (q : State) (v : Word)
    (endState : Accept (q,v)) : Accept (r::q,u++v) := by
  induction m generalizing q v with
  | eps => exact .step (by simp [next]) endState
  | lit => exact .step (by simp [next]) endState
  | left _ ih => exact .step (by simp [next]) (ih q v endState)
  | right _ ih => exact .step (by simp [next]) (ih q v endState)
  | seq _ _ ih jh =>
    rw [List.append_assoc]
    exact .step (by simp [next]) (ih _ _ (jh q v endState))
  | nil => exact .step (by simp [next]) endState
  | more _ _ ih jh =>
    rw [List.append_assoc]
    exact .step (by simp [next]) (ih _ _ (jh q v endState))

def Parse : State → Word → Prop
  | [],u => u = []
  | r::q,w => ∃ u v, w = u++v ∧ Matches r u ∧ Parse q v

theorem pull {z : Config} (a : Accept z) : Parse z.1 z.2 := by
  induction a with
  | endOfInput => rfl
  | @step x y h a ih =>
    obtain ⟨q,w⟩ := x
    cases q with
    | nil => simp [next] at h
    | cons r q =>
      cases r with
      | fail => simp [next] at h
      | eps =>
        simp [next] at h
        subst y
        exact ⟨[],w,rfl,.eps,ih⟩
      | lit i =>
        cases w with
        | nil => simp [next] at h
        | cons j v =>
          rw [next] at h
          split at h <;> simp at h
          subst y; subst j
          exact ⟨[i],v,rfl,.lit i,ih⟩
      | alt r s =>
        simp [next] at h
        rcases h with rfl|rfl <;> simp only [Parse] at ih
        · obtain ⟨u,v,e,m,p⟩ := ih; exact ⟨u,v,e,.left m,p⟩
        · obtain ⟨u,v,e,m,p⟩ := ih; exact ⟨u,v,e,.right m,p⟩
      | seq r s =>
        simp [next] at h
        subst y
        simp only [Parse] at ih
        obtain ⟨u,_,rfl,m,v,t,rfl,p,b⟩ := ih
        exact ⟨u++v,t,(List.append_assoc _ _ _).symm,.seq m p,b⟩
      | star r =>
        simp [next] at h
        rcases h with rfl|rfl
        · exact ⟨[],w,rfl,.nil,ih⟩
        · simp only [Parse] at ih
          obtain ⟨u,_,rfl,m,v,t,rfl,p,b⟩ := ih
          exact ⟨u++v,t,(List.append_assoc _ _ _).symm,.more m p,b⟩

theorem language (r : R) (w : Word) : Accept ([r],w) ↔ Matches r w := by
  refine ⟨fun h => ?_, fun h => by simpa using push h [] [] .endOfInput⟩
  simpa [Parse] using pull h


def pool (r : R) (w : Word) :=
  ([] :: states r []).toFinset ×ˢ w.tails.toFinset

theorem pool_size (r : R) (w : Word) :
    (pool r w).card ≤ (size r+1)*(w.length+1) := by
  rw [pool,Finset.card_product]
  simpa [count] using Nat.mul_le_mul (List.toFinset_card_le ([]::states r []))
    (List.toFinset_card_le w.tails)

theorem transition (r : R) (w : Word) (x : Config) (hx : x ∈ pool r w)
    (y : Config) (hy : y ∈ next x) : y ∈ pool r w := by
  obtain ⟨s,u⟩ := x
  obtain ⟨t,v⟩ := y
  simp only [pool,Finset.mem_product,List.mem_toFinset,List.mem_cons,List.mem_tails] at hx ⊢
  rcases hx with ⟨h,g⟩
  rcases h with h|h
  · subst s; simp [next] at hy
  · obtain ⟨a,b⟩ := closed r [] h hy
    exact ⟨a,b.trans g⟩

/-- A fuel unit permits one worklist pop. Only the first pop of a
configuration adds its successors. -/
def explore : ℕ → List Config → Finset Config → Finset Config × ℕ
  | 0,_,m => (m,0)
  | _+1,[],m => (m,0)
  | k+1,x::q,m =>
    let a := if x ∈ m then explore k q m else explore k (next x ++ q) (insert x m)
    (a.1,a.2+1)

def Closed (m : Finset Config) := ∀ x ∈ m, ∀ y ∈ next x, y ∈ m

theorem terminal {m : Finset Config} (h : Closed m) {x : Config} (hx : x ∈ m)
    (a : Accept x) : ([],[]) ∈ m := by
  induction a with
  | endOfInput => exact hx
  | step move _ ih => exact ih (h _ hx _ move)

theorem search (P : Finset Config) (cl : Closed P) (start : Config)
    (k : ℕ) (q : List Config) (m : Finset Config)
    (rem : 3*(P.card-m.card) + q.length ≤ k)
    (sub : m ⊆ P) (todo : ∀ x ∈ q, x ∈ P)
    (sound : ∀ x, x ∈ m ∨ x ∈ q → Accept x → Accept start)
    (front : ∀ x ∈ m, ∀ y ∈ next x, y ∈ m ∨ y ∈ q) :
    let z := explore k q m
    z.2 ≤ k ∧ m ⊆ z.1 ∧ (∀ x ∈ q, x ∈ z.1) ∧ Closed z.1 ∧
      (∀ x ∈ z.1, Accept x → Accept start) := by
  induction k generalizing q m with
  | zero =>
    have e : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst q
    simp only [explore]
    exact ⟨le_rfl,Finset.Subset.refl _,by simp,by simpa [Closed] using front,
      fun x h => sound x (.inl h)⟩
  | succ k ih =>
    cases q with
    | nil =>
      simp only [explore]
      exact ⟨by omega,Finset.Subset.refl _,by simp,by simpa [Closed] using front,
        fun x h => sound x (.inl h)⟩
    | cons x q =>
      rw [List.length_cons] at rem
      simp only [explore]
      by_cases h : x ∈ m
      · simp only [h,ite_true]
        obtain ⟨a,b,c,d,e⟩ := ih q m (by omega) sub
          (fun y hy => todo y (by simp [hy]))
          (fun y hy => sound y (by simp; tauto)) (by
            intro u hu v hv
            have := front u hu v hv
            simp only [List.mem_cons] at this
            grind)
        exact ⟨by omega,b,by simp only [List.forall_mem_cons]; exact ⟨b h,c⟩,d,e⟩
      · simp only [h,ite_false]
        have sub' : insert x m ⊆ P := Finset.insert_subset (todo x (by simp)) sub
        have card := Finset.card_le_card sub'
        rw [Finset.card_insert_of_notMem h] at card
        have bound : 3*(P.card-(insert x m).card) + (next x ++ q).length ≤ k := by
          rw [List.length_append,Finset.card_insert_of_notMem h]
          have := degree x
          omega
        obtain ⟨a,b,c,d,e⟩ := ih (next x ++ q) (insert x m) bound sub' (by
          intro u hu
          rcases List.mem_append.mp hu with v|v
          · exact cl x (todo x (by simp)) u v
          · exact todo u (by simp [v])) (by
          intro u hu accept
          simp only [Finset.mem_insert,List.mem_append] at hu
          rcases hu with (rfl|p)|(p|p)
          · exact sound _ (.inr (by simp)) accept
          · exact sound _ (.inl p) accept
          · exact sound x (.inr (by simp)) (.step p accept)
          · exact sound _ (.inr (by simp [p])) accept) (by
          intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl|p
          · simp [hv]
          · have := front u p v hv
            simp only [List.mem_cons] at this
            simp only [Finset.mem_insert,List.mem_append]; tauto)
        refine ⟨by omega, (Finset.subset_insert _ _).trans b,?_,d,e⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|p
        · exact b (Finset.mem_insert_self _ _)
        · exact c u (by simp [p])

def simulate (r : R) (w : Word) :=
  explore (3*((size r+1)*(w.length+1))+1) [([r],w)] ∅

theorem simulation (r : R) (w : Word) :
    (([],[]) ∈ (simulate r w).1 ↔ Matches r w) ∧
    (simulate r w).2 ≤ 3*((size r+1)*(w.length+1))+1 := by
  obtain ⟨a,_,c,d,e⟩ := search (pool r w) (transition r w) ([r],w)
    (3*((size r+1)*(w.length+1))+1) [([r],w)] ∅
    (by simp; have := pool_size r w; omega) (by simp)
    (by simp [pool,entry,List.mem_tails]) (by simp) (by simp)
  rw [← language]
  exact ⟨⟨fun h => e _ h .endOfInput,terminal d (c _ (by simp))⟩,a⟩


/-- The literal state has one labeled arc, whether or not the current
input enables it. Other arcs are unconditional epsilon transitions. -/
def arcs : State → ℕ
  | [] | .fail::_ => 0
  | .alt _ _::_ | .star _::_ => 2
  | _ => 1

theorem compilation (r : R) :
    ([]::states r []).length = size r + 1 ∧
    (([]::states r []).map arcs).sum ≤ 2*size r := by
  have aux (qs : List State) : (qs.map arcs).sum ≤ 2*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have h : arcs q ≤ 2 := by
        cases q with
        | nil => decide
        | cons a q => cases a <;> simp [arcs]
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa only [List.length_cons,count,List.map_cons,List.sum_cons,
    show arcs [] = 0 from rfl,zero_add,true_and] using
    (show (states r []).length = size r ∧ ((states r []).map arcs).sum ≤ 2*size r
      from ⟨count _ _,by simpa [count] using aux (states r [])⟩)

end AlgorithmAnalysis.Regex
