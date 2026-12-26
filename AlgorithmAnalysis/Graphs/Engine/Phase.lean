module
public import AlgorithmAnalysis.Graphs.Engine.Flow

@[expose] public section

/-! Maximum adjacency search with a simultaneous cut invariant, valid for
every tie choice, including disconnected graphs with zero capacities. -/
namespace SW.Graph
open Engine Finset Function Nagamochi1992
open scoped Classical
noncomputable section
variable (G : Graph)

def adj (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if G.src i = x then i :: adj x i else adj x i

theorem mem_adj {x j i : ℕ} (h : i ∈ G.adj x j) : i < j ∧ G.src i = x := by
  induction j with
  | zero => simp [adj] at h
  | succ j ih =>
    rw [adj] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by omega,by assumption⟩
      · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

def net : Network where
  n := G.n
  adj x := G.adj x G.m
  dst := G.dst
  wt := G.wt
  seed _ := 0
  valid _ _ i h := (G.valid i (G.mem_adj h).1).2

theorem total (j : ℕ) (hj : j ≤ G.m) : (∑ x ∈ range G.n, (G.adj x j).length) = j := by
  induction j with
  | zero => simp [adj]
  | succ j ih =>
    have e (x) : (G.adj x (j+1)).length = (G.adj x j).length + if G.src j = x then 1 else 0 := by
      rw [adj]; split <;> simp
    simp_rw [e]
    rw [sum_add_distrib,ih (by omega),sum_ite_eq,ite_eq_left (mem_range.mpr (G.valid j hj).1)]

theorem count : G.net.m = G.m := G.total _ le_rfl

def delta (y : ℕ) (l : List ℕ) := (l.map fun i => if G.dst i = y then G.wt i else 0).sum

theorem delta_eq (x y : ℕ) : G.delta y (G.adj x G.m) = G.row x y := by
  suffices ∀ j, G.delta y (G.adj x j) =
      ∑ i ∈ range j, if G.src i = x ∧ G.dst i = y then G.wt i else 0 by
    rw [this G.m]; unfold row flow
    apply sum_congr rfl; intro i _; split_ifs <;> rfl
  intro j
  induction j with
  | zero => simp [delta,adj]
  | succ j ih =>
    unfold delta at *
    rw [sum_range_succ,adj]
    split <;> simp_all [add_comm]

variable {G} {x a b : ℕ} {Y X : Finset ℕ} {r s : Keys} {p q : Parents}
theorem batch {l} (h : Batch attach G.net x Y l r p s q)
    (sub : ∀ i ∈ l, i < G.m) (y : ℕ) :
    s y = r y + if y ∈ Y then G.delta y l else 0 := by
  induction h with
  | nil => simp [delta]
  | @cons i l r p u v s q ch _ ih =>
    rw [ih (fun k hk => sub k (List.mem_cons_of_mem i hk))]
    have w := G.pos i (sub _ List.mem_cons_self)
    change Change x (G.dst i) (r (G.dst i) + G.wt i) Y r p u v at ch
    have step : u y = r y + if y ∈ Y then (if G.dst i = y then G.wt i else 0) else 0 := by
      by_cases e : y = G.dst i
      · subst y
        rcases ch.form with ⟨ur,_⟩ | ⟨mem,_,ur,_⟩
        · rw [ur]
          by_cases m : G.dst i ∈ Y
          · have h := ch.covers m
            rw [ur] at h
            simp only [m,ite_true]
            exact le_antisymm (le_add_of_nonneg_right w) h
          · simp [m]
        · simp [ur,mem]
      · rcases ch.form with ⟨ur,_⟩ | ⟨_,_,ur,_⟩ <;> simp [ur,e,Ne.symm e]
    rw [step]
    by_cases hy : y ∈ Y <;> simp [delta,hy,add_assoc]

structure Invariant (G : Graph) (X : Finset ℕ) (r : Keys) (a b : ℕ) : Prop where
  accurate : ∀ y ∈ X, r y = G.key X y
  bound : ∀ c : Side, ∀ y ∈ X, c a ≠ c y → G.key X y ≤ G.paid X c + G.inc X c y
  last : X.card < G.n → a < G.n ∧ a ∉ X
  finalPair : X = ∅ → 2 ≤ G.n → b < G.n ∧ a ≠ b ∧ r a = G.cut (· = a) ∧
      ∀ c : Side, c b ≠ c a → r a ≤ G.cut c

theorem invariant (sym : G.Symmetric) (T : Trace attach G.net X r p a b) :
    Invariant G X r a b := by
  induction T with
  | start ini =>
    refine ⟨fun y hy => (ini y (mem_range.mp hy)).trans (G.key_initial y).symm,?_,?_,?_⟩
    · intro c y _ _
      change G.key (range G.n) _ ≤ _
      rw [key_initial]
      exact add_nonneg (G.nonneg _ _) (G.nonneg _ _)
    · simp [net]
    · intro h n
      have := congrArg Finset.card h
      simp [net] at this
      omega
  | @step X r p a b x s q T hx best updates ih =>
    have xn : x < G.n := T.sub x hx
    have B := batch updates (fun _ h => (G.mem_adj h).1)
    refine ⟨?_,?_,fun _ => ⟨xn,notMem_erase _ _⟩,?_⟩
    · intro y hy
      rw [B,ite_eq_left hy,ih.accurate _ (mem_of_mem_erase hy),G.key_step hx]
      exact congrArg _ (G.delta_eq x y)
    · intro c y hy ne
      exact G.dominates sym hx hy (by rw [← ih.accurate _ hx,← ih.accurate _ (mem_of_mem_erase hy)]
                                      exact best y (mem_of_mem_erase hy)) c a (ih.bound c) ne
    · intro emp n
      have eq : X = {x} := by rw [← insert_erase hx,emp]; rfl
      obtain ⟨an,na⟩ := ih.last (by rw [eq,card_singleton]; omega)
      have ne : x ≠ a := fun h => na (h ▸ hx)
      rw [B,ite_eq_right (notMem_erase _ _),add_zero,ih.accurate x hx]
      refine ⟨an,ne,?_,?_⟩
      · rw [eq]; simp [key,cut]
      intro c diff
      have h := ih.bound c x hx diff
      rw [← G.paid_step sym hx,emp] at h
      simpa [paid,cut] using h

structure Result (G : Graph) (s : Memory) : Prop where
  last : s.nat "x" < G.n
  prev : s.nat "pen" < G.n
  ne : s.nat "x" ≠ s.nat "pen"
  value : s.realArray "r" (s.nat "x") = G.cut (· = s.nat "x")
  light : ∀ c : Side, c (s.nat "pen") ≠ c (s.nat "x") →
    s.realArray "r" (s.nat "x") ≤ G.cut c

theorem phase (sym : G.Symmetric) (n : 2 ≤ G.n) {m : Memory} (inp : Input G.net m) :
    Within (greedy attach) m (time G.n G.m) (Result G) := by
  refine (greedy_spec attach inp).mono (by rw [G.count]; exact le_rfl) ?_
  intro t h
  have I := invariant sym h
  exact ⟨(I.last (by simp; omega)).1,I.finalPair rfl n |>.1,
    (I.finalPair rfl n).2.1,(I.finalPair rfl n).2.2.1,(I.finalPair rfl n).2.2.2⟩
end
end SW.Graph
