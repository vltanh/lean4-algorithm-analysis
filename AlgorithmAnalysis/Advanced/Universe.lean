module
public import AlgorithmAnalysis.Advanced.TreeSpace

/-! Dense van Emde Boas predecessor arrays. At each level a cached
minimum selects one recursive call, either into the current cluster
or into the summary. A cached maximum answers the latter case.
The universe size is 2 raised to 2^h. -/

@[expose] public section
namespace AlgorithmAnalysis.Universe
open Finset

def width (h : ℕ) := 2^(2^h)
theorem square (h : ℕ) : width (h+1) = width h * width h := by
  unfold width; rw [pow_succ,mul_two,pow_add]

def positions (u : ℕ) (f : ℕ → Bool) (i : ℕ) :=
  (range u).filter fun j => f (u*i+j)
def minimum (s : Finset ℕ) (u : ℕ) := if h : s.Nonempty then s.min' h else u
def maximum (s : Finset ℕ) := if h : s.Nonempty then s.max' h else 0
def summary (u : ℕ) (f : ℕ → Bool) (i : ℕ) :=
  decide (positions u f i).Nonempty

inductive Index
  | bit (b : Bool)
  | node (u : ℕ) (lo hi : Fin u → ℕ) (top : Index) (sub : Fin u → Index)

def build : ℕ → (ℕ → Bool) → Index
  | 0,f => .bit (f 0)
  | h+1,f =>
    let u := width h
    .node u (fun i => minimum (positions u f i) u)
      (fun i => maximum (positions u f i)) (build h (summary u f))
      (fun i => build h (fun j => f (u*i+j)))

def maxAt {u : ℕ} (hi : Fin u → ℕ) (i : ℕ) :=
  if e : i < u then hi ⟨i,e⟩ else 0

def search : Index → ℕ → Option ℕ × ℕ
  | .bit b,x => (if b ∧ 0 < x then some 0 else none,1)
  | .node u lo hi top sub,x =>
    let i := x/u
    let j := x%u
    if e : i < u then
      if lo ⟨i,e⟩ < j then
        let r := search (sub ⟨i,e⟩) j
        (r.1.map (fun l => u*i+l), r.2+1)
      else
        let r := search top i
        (r.1.map (fun a => u*a+maxAt hi a), r.2+1)
    else (none,1)

def Best (f : ℕ → Bool) (x : ℕ) : Option ℕ → Prop
  | none => ∀ y < x, f y ≠ true
  | some a => a < x ∧ f a = true ∧ ∀ y < x, f y = true → y ≤ a

theorem cutoff (s : Finset ℕ) (u j : ℕ) (hj : j < u) :
    minimum s u < j ↔ ∃ l ∈ s, l < j := by
  unfold minimum
  split
  · rename_i h
    exact ⟨fun e => ⟨_,min'_mem s h,e⟩,fun ⟨l,m,v⟩ => (min'_le s l m).trans_lt v⟩
  · rename_i h
    exact ⟨fun e => by omega,fun ⟨l,m,_⟩ => (h ⟨l,m⟩).elim⟩

theorem from_cluster (u i j : ℕ) (hj : j < u) (f : ℕ → Bool)
    (z : Option ℕ) (lo : minimum (positions u f i) u < j)
    (best : Best (fun k => f (u*i+k)) j z) :
    Best f (u*i+j) (z.map (fun l => u*i+l)) := by
  cases z with
  | none =>
    obtain ⟨l,m,e⟩ := (cutoff _ _ _ hj).mp lo
    exact (best l e (mem_filter.mp m).2).elim
  | some l =>
    obtain ⟨a,b,g⟩ := best
    simp only [Option.map_some,Best]
    refine ⟨by omega,b,?_⟩
    intro y hy fy
    by_cases e : y < u*i
    · omega
    have v := g (y-u*i) (by omega) (by simpa [Nat.add_sub_of_le (by omega : u*i ≤ y)] using fy)
    omega

theorem from_summary (u i j : ℕ) (pos : 0 < u) (hj : j < u)
    (f : ℕ → Bool) (z : Option ℕ) (miss : ¬minimum (positions u f i) u < j)
    (best : Best (summary u f) i z) :
    Best f (u*i+j) (z.map fun a => u*a+maximum (positions u f a)) := by
  have prior (y : ℕ) (hy : y < u*i+j) (fy : f y = true) :
      y/u < i ∧ y%u ∈ positions u f (y/u) ∧ summary u f (y/u) = true := by
    have m := Nat.mod_lt y pos
    have eq := Nat.div_add_mod y u
    have part : y%u ∈ positions u f (y/u) := mem_filter.mpr
      ⟨mem_range.mpr m,by rw [eq]; exact fy⟩
    refine ⟨?_,part,by simp only [summary,decide_eq_true_eq]; exact ⟨_,part⟩⟩
    rcases lt_trichotomy (y/u) i with e|e|e
    · exact e
    · rw [e] at part eq
      exact (miss ((cutoff _ _ _ hj).mpr ⟨_,part,by omega⟩)).elim
    · have := Nat.mul_le_mul_left u (show i+1 ≤ y/u by omega)
      rw [Nat.mul_succ] at this
      omega
  cases z with
  | none =>
    intro y hy fy
    obtain ⟨a,_,b⟩ := prior y hy fy
    exact best _ a b
  | some a =>
    obtain ⟨lt,h,k⟩ := best
    have ne : (positions u f a).Nonempty := of_decide_eq_true h
    have m := mem_filter.mp (max'_mem _ ne)
    have v := mem_range.mp m.1
    simp only [Option.map_some,Best,maximum,ne,dite_eq_left]
    refine ⟨?_,m.2,?_⟩
    · have := Nat.mul_le_mul_left u lt
      rw [Nat.mul_succ] at this
      omega
    · intro y hy fy
      obtain ⟨l,t,g⟩ := prior y hy fy
      have eq := Nat.div_add_mod y u
      rcases (k _ l g).eq_or_lt with e|e
      · rw [e] at t eq
        have := le_max' _ _ t
        omega
      · have := Nat.mul_le_mul_left u e
        rw [Nat.mul_succ] at this
        have := Nat.mod_lt y pos
        omega


theorem correct (h : ℕ) (f : ℕ → Bool) (x : ℕ) (ok : x < width h) :
    Best f x (search (build h f) x).1 ∧ (search (build h f) x).2 = h+1 := by
  induction h generalizing f x with
  | zero =>
    change x < 2 at ok
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · simp [search,build,Best]
    · cases a : f 0 <;> simp [search,build,a,Best]
  | succ h ih =>
    let u := width h
    have pos : 0 < u := by unfold u width; positivity
    rw [square] at ok
    have hi : x/u < u := Nat.div_lt_of_lt_mul ok
    have hj := Nat.mod_lt x pos
    rw [build,search]
    dsimp only
    rw [dite_eq_left hi]
    split
    · rename_i lo
      obtain ⟨best,cost⟩ := ih (fun j => f (u*(x/u)+j)) (x%u) hj
      have e := from_cluster u (x/u) (x%u) hj f _ lo best
      rw [Nat.div_add_mod] at e
      exact ⟨e,congrArg Nat.succ cost⟩
    · rename_i miss
      obtain ⟨best,cost⟩ := ih (summary u f) (x/u) hi
      have e := from_summary u (x/u) (x%u) pos hj f _ miss best
      rw [Nat.div_add_mod] at e
      refine ⟨?_,congrArg Nat.succ cost⟩
      cases r : (search (build h (summary u f)) (x/u)).1 with
      | none =>
        rw [r] at e
        exact e
      | some i =>
        rw [r] at best e
        have lt : i < u := lt_trans best.1 hi
        simpa only [u,Option.map_some,maxAt,lt,dite_eq_left] using e

/-- One word for a bottom bit. Each internal index stores a width
word, a summary pointer and three words per cluster (minimum, maximum
and child pointer), plus the contents of all child arrays. -/
def space : Index → ℕ
  | .bit _ => 1
  | .node u _ _ top sub => 2+3*u + space top + ∑ i, space (sub i)

theorem linear (h : ℕ) (f : ℕ → Bool) :
    space (build h f) + 5 ≤ 6 * (width h - 1) := by
  induction h generalizing f with
  | zero => norm_num [space,build,width]
  | succ h ih =>
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i : Fin (width h) =>
      fun _ => ih (fun j => f (width h*i+j))
    rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin] at sum
    simp only [nsmul_eq_mul,Nat.cast_id] at sum
    have t := ih (summary (width h) f)
    have u : 2 ≤ width h := by
      unfold width
      exact Nat.le_self_pow (by positivity) _
    rw [build,space,square]
    have eq : width h - 1 + 1 = width h := by omega
    have lower : 1 ≤ width h * width h := by nlinarith
    have eq2 : width h * width h - 1 + 1 = width h * width h := by omega
    nlinarith

theorem cost (h : ℕ) (f : ℕ → Bool) (x : ℕ) (ok : x < width h) :
    (search (build h f) x).2 = Nat.log 2 (Nat.log 2 (width h)) + 1 := by
  rw [(correct h f x ok).2,width,Nat.log_pow (by decide),Nat.log_pow (by decide)]

end AlgorithmAnalysis.Universe
