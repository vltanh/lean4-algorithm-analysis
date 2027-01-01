module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import AlgorithmAnalysis.Graphs.Traversal.Cost

/-! Recover the actual residual path used by the proved shortest-flow
implementation. Candidate edges are listed backwards, so the first
pair is the final arc into the target. The artificial upper bound
passed to route is strictly above the path bottleneck. -/

@[expose] public section
namespace AlgorithmAnalysis.Augment
open Flow
variable {n : ℕ} {c f : Mat n} {s t x : Fin n} {k : ℕ}
abbrev Edges (n : ℕ) := List (Fin n × Fin n)

inductive Walk (c f : Mat n) (s : Fin n) : Fin n → Edges n → Prop
  | start : Walk c f s s []
  | last {y x p} (w : Walk c f s y p) (e : f y x < c y x) : Walk c f s x ((y,x)::p)

def back (c f : Mat n) (s : Fin n) : ℕ → Fin n → Edges n
  | 0,_ => []
  | j+1,x =>
    let y := predV c f (dist c f s) x j
    (y,x)::back c f s j y

def applyPath (f : Mat n) (a : ℤ) : Edges n → Mat n
  | [] => f
  | (x,y)::es => push (applyPath f a es) x y a

def width (c f : Mat n) : Edges n → ℤ → ℤ
  | [],b => b
  | (x,y)::es,b => width c f es (min b (c x y - f x y))

theorem compute (c f : Mat n) (s : Fin n) (k : ℕ) (x : Fin n) (l : ℤ) :
    route c f (dist c f s) k x l =
      let p := back c f s k x
      let a := width c f p l
      (a,applyPath f a p) := by
  induction k generalizing x l with
  | zero => rfl
  | succ k ih => rw [route,back]; simp only [ih,width,applyPath]

theorem shortest {p : Edges n} (w : Walk c f s x p) : dist c f s x ≤ p.length := by
  induction w with
  | start => simp [base_dist]
  | last _ e ih => exact (residual_step e).trans (Nat.succ_le_succ ih)

theorem path (h : dist c f s x = k) (b : k < n) :
    Walk c f s x (back c f s k x) ∧ (back c f s k x).length = k ∧
    ∀ e ∈ back c f s k x, dist c f s e.2 = dist c f s e.1 + 1 := by
  induction k generalizing x with
  | zero =>
    have e := zero_level h
    subst x
    exact ⟨.start,rfl,by simp [back]⟩
  | succ k ih =>
    obtain ⟨d,m⟩ := good_pred h b
    obtain ⟨w,a,e⟩ := ih d (by omega)
    rw [back]
    exact ⟨.last w m,congrArg Nat.succ a,by rw [List.forall_mem_cons]; exact ⟨h.trans (congrArg Nat.succ d.symm),e⟩⟩

theorem minimum (c f : Mat n) (p : Edges n) (l : ℤ) :
    width c f p l ≤ l ∧
    (∀ e ∈ p, width c f p l ≤ c e.1 e.2 - f e.1 e.2) ∧
    (width c f p l = l ∨ ∃ e ∈ p, width c f p l = c e.1 e.2 - f e.1 e.2) := by
  induction p generalizing l with
  | nil => simp [width]
  | cons e p ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨a,b,g⟩ := ih (min l (c x y-f x y))
    simp only [width,List.forall_mem_cons,List.exists_mem_cons_iff]
    refine ⟨by omega,⟨by omega,b⟩,?_⟩
    rcases g with h|h
    · by_cases lt : l ≤ c x y-f x y
      · exact .inl (h.trans (min_eq_left lt))
      · exact .inr (.inl (h.trans (min_eq_right (le_of_not_ge lt))))
    · exact .inr (.inr h)

def selected (c f : Mat n) (s t : Fin n) := back c f s (dist c f s t) t
def increaseBy (c f : Mat n) (s t : Fin n) := width c f (selected c f s t) (delta c f s)

theorem augmentation (ok : Feasible c s t f) (st : s ≠ t) (hit : dist c f s t < n) :
    let p := selected c f s t
    let w := increaseBy c f s t
    let g := advance c f s t
    Walk c f s t p ∧ (∀ q, Walk c f s t q → p.length ≤ q.length) ∧
    0 < w ∧ (∀ e ∈ p, w ≤ c e.1 e.2 - f e.1 e.2) ∧
    (∃ e ∈ p, w = c e.1 e.2 - f e.1 e.2) ∧
    g = applyPath f w p ∧ Feasible c s t g ∧ div g s = div f s + w := by
  let p := selected c f s t
  let w := increaseBy c f s t
  let g := advance c f s t
  have cutS : Flow.Sep s t (fun i => i == s) := by simp [Flow.Sep,st.symm]
  have pos : 0 < delta c f s := by unfold delta; have := duality ok cutS; omega
  have eg : g = applyPath f w p := by simp [g,advance,compute,w,increaseBy,p,selected]
  have progress : Progress c f (dist c f s) s t (delta c f s) w g := by
    have h := route_spec ok (x := t) (s := s) rfl hit pos
    rw [compute] at h
    rw [eg]
    exact h
  have valid := (step ok st hit).1
  have eq : div g s = div f s + w := by simp [progress.bal,st]
  have small : w < delta c f s := by
    have h : div g s ≤ cut c (fun i => i == s) := duality valid cutS
    unfold delta; omega
  obtain ⟨a,b,_⟩ := path (c := c) (f := f) (s := s) (x := t) rfl hit
  obtain ⟨_,e,z⟩ := minimum c f p (delta c f s)
  exact ⟨a,fun q h => b.trans_le (shortest h),progress.pos,e,z.resolve_left small.ne,
    eg,valid,eq⟩

end AlgorithmAnalysis.Augment
