module
public import AlgorithmAnalysis.Advanced.Inversions
public import Mathlib.Tactic.Linarith

/-! Adjacent suffix LCP lengths in text order, given predecessor access
through the suffix and inverse suffix arrays. The empty suffix is the
sentinel. A drop denotes an offset, charged as indexing in the text.
We count only comparisons between characters. -/

@[expose] public section
namespace AlgorithmAnalysis.Kasai
abbrev Word := List ℕ

def lcp : Word → Word → ℕ
  | x::xs,y::ys => if x = y then 1 + lcp xs ys else 0
  | _,_ => 0

def tests : Word → Word → ℕ
  | x::xs,y::ys => if x = y then 1 + tests xs ys else 1
  | _,_ => 0

theorem offset (a b : Word) (k : ℕ) (h : k ≤ lcp a b) :
    k + lcp (a.drop k) (b.drop k) = lcp a b ∧
    k + tests (a.drop k) (b.drop k) ≤ lcp a b + 1 := by
  induction a generalizing b k with
  | nil => simp [lcp] at h; simp [h,lcp,tests]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp] at h; simp [h,lcp,tests]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        cases k with
        | zero =>
          have z := ih ys 0 (by omega)
          simp [lcp,tests] at z ⊢
          omega
        | succ k =>
          simp [lcp] at h
          have := ih ys k (by omega)
          simp [lcp]
          omega
      · simp [lcp,eq] at h; simp [h,lcp,tests,eq]

theorem interval {a b c : Word} (u : a ≤ b) (v : b ≤ c) :
    lcp a c ≤ lcp b c := by
  induction a generalizing b c with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases c with
    | nil => simp [lcp]
    | cons z zs =>
      cases b with
      | nil => simp [List.le_nil] at u
      | cons y ys =>
        rw [List.cons_le_cons_iff] at u v
        by_cases e : x = z
        · have h : x = y ∧ y = z ∧ xs ≤ ys ∧ ys ≤ zs := by grind
          simpa [lcp,e,h.2.1] using ih h.2.2.1 h.2.2.2
        · simp [lcp,e]

def Index (w : Word) (p : Word → Word) :=
  ∀ s, s <:+ w → (p s <:+ w) ∧ (s = [] ∨ p s < s) ∧
    p s ≤ s ∧ ∀ a, a <:+ w → a < s → a ≤ p s

theorem carry {w : Word} {p : Word → Word} (idx : Index w p)
    (x : ℕ) (xs : Word) (h : x::xs <:+ w) :
    lcp (p (x::xs)) (x::xs) - 1 ≤ lcp (p xs) xs := by
  obtain ⟨a,b,_⟩ := idx _ h
  obtain ⟨_,_,c,d⟩ := idx xs ((List.suffix_cons x xs).trans h)
  rcases b with e|b
  · contradiction
  cases e : p (x::xs) with
  | nil => simp [lcp]
  | cons y ys =>
    rw [e,List.cons_lt_cons_iff] at b
    by_cases same : y = x
    · rw [e] at a
      have prev := d ys ((List.suffix_cons y ys).trans a) (by grind)
      simpa [lcp,same] using interval prev c
    · simp [lcp,same]

def answer (p : Word → Word) : Word → List ℕ
  | [] => []
  | x::xs => lcp (p (x::xs)) (x::xs) :: answer p xs

def scan (p : Word → Word) : Word → ℕ → List ℕ × ℕ
  | [],_ => ([],0)
  | x::xs,k =>
    let a := (p (x::xs)).drop k
    let b := (x::xs).drop k
    let z := k + lcp a b
    let r := scan p xs (z-1)
    (z::r.1,tests a b+r.2)

theorem amortized {w : Word} {p : Word → Word} (idx : Index w p)
    (s : Word) (h : s <:+ w) (k : ℕ) (hk : k ≤ lcp (p s) s) :
    (scan p s k).1 = answer p s ∧ (scan p s k).2 + k ≤ 2*s.length := by
  induction s generalizing k with
  | nil => cases e : p [] <;> simp [e,lcp] at hk <;> simp [hk,scan,answer]
  | cons x xs ih =>
    obtain ⟨eq,le⟩ := offset _ _ k hk
    obtain ⟨e,b⟩ := ih ((List.suffix_cons x xs).trans h) _ (carry idx x xs h)
    simp only [scan,eq,answer,e,List.length_cons,true_and]
    omega

theorem linear {w : Word} {p : Word → Word} (idx : Index w p) :
    (scan p w 0).1 = answer p w ∧ (scan p w 0).2 ≤ 2*w.length := by
  simpa using amortized idx w (List.suffix_refl _) 0 (Nat.zero_le _)


theorem unary (s : Word) (z : ∀ x ∈ s, x = 0) :
    (s = [] ∨ s.tail < s) ∧ s.tail ≤ s ∧ (∀ a, a < s → a ≤ s.tail) ∧
    lcp s.tail s = s.length-1 ∧
    2 * (answer List.tail s).sum = s.length * (s.length-1) := by
  induction s with
  | nil => simp [List.not_lt_nil,answer,lcp]
  | cons x xs ih =>
    have zx := z x (by simp)
    subst x
    obtain ⟨e,_,q,h,g⟩ := ih (fun y hy => z y (by simp [hy]))
    have prev : xs < 0::xs := by
      cases xs with
      | nil => exact List.nil_lt_cons _ _
      | cons y ys =>
        have zy := z y (by simp)
        subst y
        exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,by simpa using e⟩)
    have length : lcp xs (0::xs) = xs.length := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have zy := z y (by simp)
        subst y
        simp [lcp] at h ⊢
        omega
    refine ⟨.inr prev,List.le_of_lt prev,?_,by simp [length],?_⟩
    · intro a ha
      cases a with
      | nil => exact List.nil_le _
      | cons y ys =>
        rw [List.cons_lt_cons_iff] at ha
        have ye : y = 0 := by omega
        subst y
        have m := q ys (by simpa using ha)
        cases xs with
        | nil => simp [List.not_lt_nil] at ha
        | cons w ws =>
          have zw := z w (by simp)
          subst w
          exact List.cons_le_cons_iff.mpr (.inr ⟨rfl,m⟩)
    · simp only [answer,List.tail_cons,length,List.sum_cons,List.length_cons,Nat.add_sub_cancel]
      cases u : xs.length with
      | zero => rw [u] at g; simp at g; simp [g]
      | succ k => rw [u,Nat.add_sub_cancel] at g; nlinarith

theorem quadratic (n : ℕ) :
    Index (List.replicate n 0) List.tail ∧
    2 * (scan List.tail (List.replicate n 0) 0).1.sum = n*(n-1) ∧
    (scan List.tail (List.replicate n 0) 0).2 ≤ 2*n := by
  have z : ∀ x ∈ List.replicate n (0:ℕ), x = 0 :=
    fun _ hx => (List.mem_replicate.mp hx).2
  have idx : Index (List.replicate n 0) List.tail := by
    intro s hs
    obtain ⟨a,b,c,_⟩ := unary s (fun x hx => z x (hs.subset hx))
    refine ⟨?_,a,b,fun y _ e => c y e⟩
    cases s with
    | nil => exact hs
    | cons x xs => exact (List.suffix_cons x xs).trans hs
  obtain ⟨a,b⟩ := linear idx
  rw [a]
  exact ⟨idx,by simpa using (unary _ z).2.2.2.2,by simpa using b⟩

end AlgorithmAnalysis.Kasai
