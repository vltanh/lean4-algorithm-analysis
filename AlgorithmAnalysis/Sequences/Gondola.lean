module
public import AlgorithmAnalysis.Sequences.Frequency
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Two-seat packing by opposite cursors. A threshold assigns each rider
zero, one or two units. Every feasible boat has price at most two.
The greedy packing supplies a matching lower certificate up to rounding. -/
@[expose] public section
namespace AlgorithmAnalysis.Gondola
open Measured AlgorithmAnalysis.Ordering
variable {c x y k : ℕ} {xs ys : List ℕ}

inductive Packs (c : ℕ) : List ℕ → ℕ → Prop
  | empty : Packs c [] 0
  | single {x k : ℕ} {xs : List ℕ} : x ≤ c → Packs c xs k → Packs c (x::xs) (k+1)
  | pair {x y k : ℕ} {xs : List ℕ} : x+y ≤ c → Packs c xs k → Packs c (x::y::xs) (k+1)
  | perm {xs ys : List ℕ} {k : ℕ} : xs.Perm ys → Packs c xs k → Packs c ys k

def price (c t x : ℕ) :=
  if t = 0 then 1 else if t ≤ x then 2 else if t+x ≤ c then 0 else 1

def Cert (c : ℕ) (xs : List ℕ) (k : ℕ) :=
  ∃ t, (t = 0 ∨ c < t+t ∧ t ∈ xs) ∧ 2*k ≤ (xs.map (price c t)).sum + 1

theorem Packs.bound (p : Packs c xs k) (t : ℕ) (ok : t = 0 ∨ c < t+t) :
    (xs.map (price c t)).sum ≤ 2*k := by
  have one (a : ℕ) : price c t a ≤ 2 := by unfold price; split_ifs <;> omega
  have two (a b : ℕ) (h : a+b ≤ c) : price c t a + price c t b ≤ 2 := by
    unfold price
    split_ifs <;> omega
  induction p with
  | empty => simp
  | @single a _ _ h _ ih =>
    simp only [List.map_cons,List.sum_cons]
    have := one a
    omega
  | @pair a b _ _ h _ ih =>
    simp only [List.map_cons,List.sum_cons]
    have := two a b h
    omega
  | perm e _ ih => rwa [← (e.map _).sum_eq]

theorem Cert.optimal (h : Cert c xs k) {j : ℕ} (p : Packs c xs j) : k ≤ j := by
  obtain ⟨t,d,a⟩ := h
  have := p.bound t (d.imp_right And.left)
  omega

theorem Cert.pair (h : Cert c xs k) (le : ∀ v ∈ xs, v ≤ y) :
    Cert c (x::(xs++[y])) (k+1) := by
  obtain ⟨t,d,a⟩ := h
  have total : 2 ≤ price c t x + price c t y := by
    rcases d with rfl|⟨lt,m⟩
    · simp [price]
    · have := le t m
      unfold price
      split_ifs <;> omega
  refine ⟨t,d.imp_right (fun e => ⟨e.1,by simp [e.2]⟩),?_⟩
  simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append]
  omega

theorem Cert.single (h : Cert c xs k) (le : ∀ v ∈ xs, v ≤ y)
    (big : c < y+y) (heavy : ∀ v ∈ xs, c < v+y) :
    Cert c (xs++[y]) (k+1) := by
  obtain ⟨t,d,a⟩ := h
  rcases d with rfl|⟨lt,m⟩
  · have extra : (xs.map (price c 0)).sum ≤ (xs.map (price c y)).sum := by
      clear a le
      induction xs with
      | nil => simp
      | cons v vs ih =>
        have lo := heavy v (by simp)
        have rest := ih (fun w h => heavy w (by simp [h]))
        simp only [List.map_cons,List.sum_cons]
        apply Nat.add_le_add _ rest
        unfold price
        split_ifs <;> omega
    refine ⟨y,.inr ⟨big,by simp⟩,?_⟩
    have paid : price c y y = 2 := by unfold price; split_ifs <;> omega
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,paid]
    omega
  · refine ⟨t,.inr ⟨lt,by simp [m]⟩,?_⟩
    have paid : price c t y = 2 := by have := le t m; unfold price; split_ifs <;> omega
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,paid]
    omega

inductive Move | cursor

def scan (c : ℕ) : ℕ → List ℕ → List ℕ → Measured Move ℕ
  | 0,_,_ => .pure 0
  | 1,_,_ => tick Move 1
  | n+2,x::l,y::r =>
    if x+y ≤ c then
      let z := scan c n l r
      ⟨z.value+1,z.cost+2⟩
    else
      let z := scan c (n+1) (x::l) r
      ⟨z.value+1,z.cost+1⟩
  | _+2,_,_ => .pure 0

theorem scan_spec (c n : ℕ) (xs l r : List ℕ) (len : xs.length = n)
    (fits : ∀ v ∈ xs, v ≤ c) (sorted : xs.Pairwise (· ≤ ·)) :
    let z := scan c n (xs++l) (xs.reverse++r)
    Packs c xs z.value ∧ Cert c xs z.value ∧ z.cost = n := by
  match n with
  | 0 =>
    have e : xs = [] := List.length_eq_zero_iff.mp len
    subst xs
    exact ⟨.empty,⟨0,.inl rfl,by simp [scan,Measured.pure]⟩,rfl⟩
  | 1 =>
    obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (l:=xs) (by rintro rfl; simp at len)
    simp at len
    subst tail
    exact ⟨.single (fits x (by simp)) .empty,⟨0,.inl rfl,by simp [scan,tick,price]⟩,rfl⟩
  | n+2 =>
    obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (l:=xs) (by rintro rfl; simp at len)
    obtain ⟨y,rev,e⟩ := List.exists_cons_of_ne_nil (l:=tail.reverse)
      (by intro h; have := congrArg List.length h; simp at this; simp [this] at len)
    let mid := rev.reverse
    have shape : tail = mid++[y] := by simpa [mid] using congrArg List.reverse e
    rw [shape] at len fits sorted ⊢
    have sub := (List.pairwise_append (l₁:=x::mid) (l₂:=[y]) (R:=(· ≤ ·))).mp sorted
    have hi : ∀ z ∈ x::mid, z ≤ y := fun z hz => sub.2.2 z hz y (by simp)
    have ok : ∀ z ∈ x::mid, z ≤ c := fun z hz => fits z (by simp at hz ⊢; tauto)
    have sz : mid.length = n := by simp at len; omega
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,
      List.cons_append,List.append_assoc,scan]
    split
    next small =>
      obtain ⟨p,h,cost⟩ := scan_spec c n mid (y::l) (x::r) sz
        (fun v hv => ok v (by simp [hv])) (List.pairwise_cons.mp sub.1).2
      have perm : (x::y::mid).Perm (x::(mid++[y])) :=
        .cons x (by simpa using (List.perm_append_comm (l₁:=[y]) (l₂:=mid)))
      exact ⟨.perm perm (.pair small p),h.pair (fun v hv => hi v (by simp [hv])),by simp [cost]⟩
    next large =>
      obtain ⟨p,h,cost⟩ := scan_spec c (n+1) (x::mid) (y::l) r (by simp [sz]) ok sub.1
      simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append] at p h cost
      have perm : (y::x::mid).Perm ((x::mid)++[y]) :=
        by simpa using (List.perm_append_comm (l₁:=[y]) (l₂:=x::mid))
      have big := hi x (by simp)
      refine ⟨.perm perm (.single (fits y (by simp)) p),h.single hi (by omega) ?_,by simp [cost]⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · omega
      have := (List.pairwise_cons.mp sub.1).1 z hz
      omega
termination_by n

def solve (c : ℕ) (xs : List ℕ) :=
  let a := (mergeSort xs).value
  scan c a.length a a.reverse

theorem solve_spec (c : ℕ) (xs : List ℕ) (fits : ∀ v ∈ xs, v ≤ c) :
    let z := solve c xs
    Packs c xs z.value ∧ Cert c xs z.value ∧
    (∀ k, Packs c xs k → z.value ≤ k) ∧ z.cost = xs.length ∧
    (mergeSort xs).cost ≤ Frequency.sortBudget xs.length := by
  obtain ⟨perm,sorted⟩ := (mergeSort_spec xs).2
  obtain ⟨p,h,cost⟩ := scan_spec c _ _ [] [] rfl
    (fun v hv => fits v (perm.mem_iff.mp hv)) sorted
  simp only [List.append_nil] at p h cost
  have cert : Cert c xs (solve c xs).value := by
    obtain ⟨t,d,le⟩ := h
    rw [(perm.map _).sum_eq] at le
    exact ⟨t,d.imp_right (fun x => ⟨x.1,perm.mem_iff.mp x.2⟩),le⟩
  refine ⟨.perm perm p,cert,fun _ pk => cert.optimal pk,cost.trans perm.length_eq,?_⟩
  have := mergeSort_comparisons xs
  unfold Frequency.sortBudget
  omega

end AlgorithmAnalysis.Gondola
