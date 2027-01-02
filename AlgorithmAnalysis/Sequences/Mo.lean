module
public import AlgorithmAnalysis.Sequences.Frequency
public import AlgorithmAnalysis.Sequences.MoGrid
public import Mathlib.Order.Prod.Lex.Basic

/-! Cost of the offline block order. Sorting comparisons and endpoint
movement are separate. Answer extraction and window maintenance are external. -/
@[expose] public section
namespace AlgorithmAnalysis.Mo
open MoGrid AlgorithmAnalysis.Ordering

abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ
def key (B : ℕ) (p : Point) : Key := toLex (p.1/B,toLex (p.2,p.1))
def point (k : Key) : Point := ((ofLex (ofLex k).2).2,(ofLex (ofLex k).2).1)
def schedule (B : ℕ) (ps : List Point) :=
  (mergeSort (ps.map (key B))).map (List.map point)

def Valid (n : ℕ) (p : Point) := p.1 ≤ p.2 ∧ p.2 ≤ n
def credit (n B : ℕ) (p : Point) := p.1+p.2 + 2*n*(p.1/B)
def budget (n B q : ℕ) := 2*n*(n/B+1) + q*(2*(B-1))

theorem step (n B : ℕ) (pos : 0 < B) {p q : Point} (hp : Valid n p)
    (le : key B p ≤ key B q) :
    credit n B p + dist p q ≤ credit n B q + 2*(B-1) := by
  simp only [key,Prod.Lex.toLex_le_toLex] at le
  unfold credit dist
  rcases le with lt|⟨eq,h⟩
  · have a : p.1 < q.1 := by
      by_contra! e
      exact Nat.not_le_of_gt lt (Nat.div_le_div_right e)
    have c := Nat.mul_le_mul_left (2*n) (show p.1/B+1 ≤ q.1/B from lt)
    rw [Nat.mul_succ] at c
    unfold Valid at hp
    omega
  · have a := Nat.div_add_mod p.1 B
    have b := Nat.div_add_mod q.1 B
    have := Nat.mod_lt p.1 pos
    rw [eq] at a ⊢
    omega

theorem movement (n B : ℕ) (pos : 0 < B) (ps : List Point) (p : Point)
    (valid : ∀ x ∈ p::ps, Valid n x)
    (sorted : ((p::ps).map (key B)).Pairwise (· ≤ ·)) :
    credit n B p + walk p ps ≤ budget n B ps.length := by
  induction ps generalizing p with
  | nil =>
    obtain ⟨a,b⟩ := valid p (by simp)
    have e := Nat.mul_le_mul_left (2*n) (Nat.div_le_div_right (c:=B) (a.trans b))
    simp only [credit,walk,budget,List.length_nil,Nat.mul_succ]
    omega
  | cons q ps ih =>
    rw [List.map_cons,List.pairwise_cons] at sorted
    have s := step n B pos (valid p (by simp)) (q:=q) (sorted.1 _ (by simp))
    have e := ih q (fun x h => valid x (List.mem_cons_of_mem _ h)) sorted.2
    rw [walk,List.length_cons,budget,Nat.succ_mul ps.length]
    unfold budget at e
    omega

theorem schedule_spec (n B : ℕ) (pos : 0 < B) (ps : List Point)
    (valid : ∀ x ∈ ps, Valid n x) :
    let z := schedule B ps
    z.value.Perm ps ∧ z.cost ≤ Frequency.sortBudget ps.length ∧
      walk (0,0) z.value ≤ budget n B ps.length := by
  obtain ⟨hp,sorted⟩ := (mergeSort_spec (ps.map (key B))).2
  have perm : (schedule B ps).value.Perm ps := by
    simpa [schedule,Measured.map,Function.comp_def,point,key] using hp.map point
  refine ⟨perm,?_,?_⟩
  · have c := mergeSort_comparisons (ps.map (key B))
    rw [List.length_map] at c
    unfold schedule Measured.map Frequency.sortBudget
    dsimp only
    omega
  · have ordered : ((schedule B ps).value.map (key B)).Pairwise (· ≤ ·) := by
      have inv : ∀ k ∈ (mergeSort (ps.map (key B))).value, key B (point k) = k := by
        intro k hk
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hk)
        rfl
      unfold schedule
      simp only [Measured.map,List.map_map,List.pairwise_map]
      exact sorted.imp_of_mem (fun a b e => by simp [inv _ a,inv _ b,e])
    have start : (((0,0)::(schedule B ps).value).map (key B)).Pairwise (· ≤ ·) := by
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ordered⟩
      intro k hk
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
      simp only [key,Prod.Lex.toLex_le_toLex,Nat.zero_div]
      have := Nat.zero_le (p.1/B); omega
    have v : ∀ p ∈ (0,0)::(schedule B ps).value, Valid n p := by
      intro p h
      rcases List.mem_cons.mp h with rfl|e
      · simp [Valid]
      · exact valid _ (perm.mem_iff.mp e)
    have h := movement n B pos _ _ v start
    simpa [credit,perm.length_eq] using h

end AlgorithmAnalysis.Mo
