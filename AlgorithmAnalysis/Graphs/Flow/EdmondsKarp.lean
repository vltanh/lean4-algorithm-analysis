module
public import Mathlib.Data.Fintype.Prod
public import AlgorithmAnalysis.Graphs.Flow.Route

@[expose] public section
/-! A bounded, strictly increasing potential for shortest augmentations.
Parity handles a one-level move without losing credit. Only oriented pairs
that can lie on a simple s-t path are charged. -/
namespace AlgorithmAnalysis.Flow
open Finset
variable {n : ℕ} {s t : Fin n} {c f g : Mat n} {l w : ℤ}

def support (c : Mat n) :=
  (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2 ∧ 0 < c e.1 e.2 + c e.2 e.1
def active (c : Mat n) (s t : Fin n) := (support c).filter fun e => e.1 ≠ t ∧ e.2 ≠ s
def limit (c : Mat n) (s t : Fin n) := (active c s t).card * ((n+1)/2)
def points (c f : Mat n) (d : Dist n) (i j : Fin n) :=
  d i / 2 + if d i < d j + d i % 2 ∧ f i j = c i j then 1 else 0
def score (c f : Mat n) (s t : Fin n) (d : Dist n) := ∑ e ∈ active c s t, points c f d e.1 e.2

theorem bounded (c f : Mat n) (s t : Fin n) :
    score c f s t (dist c f s) ≤ limit c s t := by
  have h := sum_le_card_nsmul (active c s t) (fun e => points c f (dist c f s) e.1 e.2)
    ((n+1)/2) (fun e _ => by
      have := level_le c f s e.1
      have := level_le c f s e.2
      simp only [points]; split <;> omega)
  simpa [limit, score] using h

theorem increase (F : Feasible c s t f) (P : Progress c f (dist c f s) s t l w g)
    (small : w ≠ l) :
    score c f s t (dist c f s) < score c g s t (dist c g s) := by
  have mono := levels_mono (fun i j h => (P.level i j h).1)
    (fun i j => (F.1 i j).1) (fun i j => (P.arc i j).1)
  have keep (i j) (h : dist c f s i ≤ dist c f s j) (e : g i j < f i j) : False := by
    have r := (P.level j i (by have := (F.1 i j).1; have := (P.arc i j).1; omega)).1
    omega
  apply sum_lt_sum
  · rintro ⟨i,j⟩ _
    have := mono i
    have := mono j
    have := P.arc i j
    have same : dist c f s i ≤ dist c f s j → f i j ≤ g i j := fun p => not_lt.mp (keep i j p)
    simp only [points]
    split_ifs <;> omega
  · obtain ⟨i,j,h,endpt,a,b⟩ := P.full.resolve_left small
    have ne : i ≠ j := by rintro rfl; omega
    have m : 0 < c i j + c j i := by
      have := (F.1 i j).1
      have := (F.1 j i).2
      omega
    have left : i ≠ t := by rintro rfl; omega
    have right : j ≠ s := by rintro rfl; have := base_dist c f j; omega
    refine ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,m⟩,left,right⟩,?_⟩
    have := mono i
    have := mono j
    simp only [points]; split_ifs <;> omega

def delta (c f : Mat n) (s : Fin n) := cut c (fun i => i == s) - div f s + 1
@[macro_inline] def advance (c f : Mat n) (s t : Fin n) : Mat n :=
  let d := Vector.ofFn (dist c f s)
  (route c f (fun i => d[i]'i.isLt) (d[t]'t.isLt) t (delta c f s)).2

theorem step (F : Feasible c s t f) (st : s ≠ t) (u : dist c f s t < n) :
    let g := advance c f s t
    Feasible c s t g ∧ div f s < div g s ∧ score c f s t (dist c f s) < score c g s t (dist c g s) := by
  have A : Sep s t (fun i => i == s) := by simp [Sep,st.symm]
  have p : 0 < delta c f s := by unfold delta; have := duality F A; omega
  let z := route c f (dist c f s) (dist c f s t) t (delta c f s)
  have H : Progress c f (dist c f s) s t (delta c f s) z.1 z.2 := route_spec F rfl u p
  have ok : Feasible c s t z.2 := by
    refine ⟨H.arc,?_⟩
    intro i a b
    simp [H.bal,a,b,F.2 i a b]
  have eq : div z.2 s = div f s + z.1 := by simp [H.bal,st]
  have e : advance c f s t = z.2 := by simp [advance,z]
  rw [e]
  have bound := duality ok A
  exact ⟨ok,by have := H.pos; omega,increase F H (by unfold delta; omega)⟩

/-- The second result is the number of BFS augmentations performed. -/
def search (c : Mat n) (s t : Fin n) : ℕ → Mat n → Result n × ℕ
  | 0, f => (answer c f s,0)
  | fuel+1, f =>
    if dist c f s t < n then
      let a := search c s t fuel (advance c f s t)
      (a.1,a.2+1)
    else (answer c f s,0)

theorem search_spec (st : s ≠ t) (F : Feasible c s t f) {b : ℕ}
    (room : limit c s t ≤ score c f s t (dist c f s) + b) :
    Optimal c s t (search c s t b f).1 ∧ (search c s t b f).2 ≤ b ∧
    (search c s t b f).2 ≤ (div (search c s t b f).1.f s - div f s).toNat := by
  induction b generalizing f with
  | zero =>
    have e : dist c f s t = n := by
      have := level_le c f s t
      by_contra! a
      have := (step F st (by omega)).2.2
      have := bounded c (advance c f s t) s t
      omega
    exact ⟨finish F e,le_refl 0,Nat.zero_le _⟩
  | succ b ih =>
    rw [search]
    split
    next u =>
      obtain ⟨a,z,k⟩ := step F st u
      obtain ⟨w,x,y⟩ := ih a (by omega)
      have := w.2.2.2.1 _ a
      exact ⟨w,Nat.succ_le_succ x,by dsimp only; omega⟩
    next u =>
      have e := le_antisymm (level_le c f s t) (not_lt.mp u)
      exact ⟨finish F e,Nat.zero_le _,Nat.zero_le _⟩

def budget (c : Mat n) (s t : Fin n) :=
  let zero : Mat n := fun _ _ => 0
  let d := levels c zero s
  limit c s t - score c zero s t (fun x => (d[x]'x.isLt).getD n)

theorem budget_le (c : Mat n) (s t : Fin n) : budget c s t ≤ limit c s t := Nat.sub_le _ _

def shortestFlow (c : Mat n) (s t : Fin n) := search c s t (budget c s t) (fun _ _ => 0)

theorem edmonds_karp (nonneg : ∀ i j, 0 ≤ c i j) (st : s ≠ t) :
    let r := shortestFlow c s t
    Optimal c s t r.1 ∧ r.2 ≤ min (budget c s t) (cut c r.1.side).toNat := by
  have F : Feasible c s t (fun _ _ => 0) := by simp [Feasible,div,nonneg]
  obtain ⟨a,b,e⟩ := search_spec st F (b := budget c s t) (by
    change limit c s t ≤ _ + (limit c s t - score c (fun _ _ => 0) s t (dist c (fun _ _ => 0) s))
    omega)
  refine ⟨a,le_min b ?_⟩
  unfold shortestFlow
  rw [← a.2.2.1]
  simpa [div] using e

/-- Any full candidate is accepted only if verified. Failed or exhausted
generators fall back to the proved shortest-augmentation program. -/
def maxFlow (gen : Mat n → Fin n → Fin n → Result n) (c : Mat n) (s t : Fin n)
    (h : ∀ i j, 0 ≤ c i j) (ne : s ≠ t) : {r // Optimal c s t r} :=
  let r := gen c s t
  if ok : check c s t r then ⟨r,verified ok⟩ else ⟨_,(edmonds_karp h ne).1⟩
end AlgorithmAnalysis.Flow
