module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Infix

/-!
# Dynamic programming over suffixes

Each interior cell reads the answers below, to the right and diagonally
below it. The measurement counts applications of the combination rule.
It excludes initialization and the cost of working with the answers.
-/

@[expose] public section
namespace AlgorithmAnalysis.Grid
variable {α β γ : Type}
inductive Cell | fill

structure Rule (α β γ : Type) where
  right : List β → γ
  bottom : List α → γ
  combine : α → β → γ → γ → γ → γ

def row (r : Rule α β γ) (a : α) (endAt : γ) :
    List β → List γ → Measured Cell (List γ)
  | b::bs, x::y::rs => (row r a endAt bs (y::rs)).bind fun zs =>
      ⟨r.combine a b x (zs.headD endAt) y :: zs,1⟩
  | _, _ => .pure [endAt]

def table (r : Rule α β γ) (ys : List β) : List α → Measured Cell (List γ)
  | [] => .pure (ys.tails.map r.right)
  | a::as => (table r ys as).bind (row r a (r.bottom (a::as)) ys)

def solve (r : Rule α β γ) (xs : List α) (ys : List β) :=
  (table r ys xs).map fun l => l.headD (r.right ys)

private theorem front {p : List β → γ → Prop} {ys : List β} {vs : List γ}
    (row : List.Forall₂ p ys.tails vs) (d : γ) : p ys (vs.headD d) := by
  cases ys with
  | nil =>
    change List.Forall₂ p [[]] vs at row
    cases row with
    | cons h _ => exact h
  | cons b bs =>
    rw [List.tails_cons] at row
    cases row with
    | cons h _ => exact h

private theorem row_spec (r : Rule α β γ) (P : List α → List β → γ → Prop)
    (a : α) (as : List α) (last : P (a::as) [] (r.bottom (a::as)))
    (cell : ∀ b bs x y z, P as (b::bs) x → P (a::as) bs y → P as bs z →
      P (a::as) (b::bs) (r.combine a b x y z))
    (ys : List β) (vs : List γ) (h : List.Forall₂ (P as) ys.tails vs) :
    let q := row r a (r.bottom (a::as)) ys vs
    q.cost = ys.length ∧ List.Forall₂ (P (a::as)) ys.tails q.value := by
  induction ys generalizing vs with
  | nil => exact ⟨rfl,.cons last .nil⟩
  | cons b bs ih =>
    rw [List.tails_cons] at h
    cases h with
    | @cons _ x _ xs below rest =>
      cases xs with
      | nil => cases bs <;> cases rest
      | cons z zs =>
        obtain ⟨cost,computed⟩ := ih _ rest
        simp only [row, Measured.bind, List.tails_cons, List.length_cons]
        refine ⟨by rw [cost], .cons ?_ computed⟩
        exact cell _ _ _ _ _ below (front computed _) (front rest z)

theorem table_spec (r : Rule α β γ) (P : List α → List β → γ → Prop)
    (empty : ∀ ys, P [] ys (r.right ys))
    (last : ∀ a as, P (a::as) [] (r.bottom (a::as)))
    (cell : ∀ a as b bs x y z, P as (b::bs) x → P (a::as) bs y → P as bs z →
      P (a::as) (b::bs) (r.combine a b x y z)) (ys : List β) :
    ∀ xs : List α, (table r ys xs).cost = xs.length * ys.length ∧
      List.Forall₂ (P xs) ys.tails (table r ys xs).value := by
  intro zs
  induction zs with
  | nil =>
    simp only [table, Measured.pure, List.length_nil, Nat.zero_mul, true_and]
    generalize ys.tails = tails
    induction tails with
    | nil => exact .nil
    | cons y _ ih => exact .cons (empty y) ih
  | cons a as ih =>
    obtain ⟨cost,cells⟩ := ih
    obtain ⟨price,post⟩ := row_spec r P a as (last a as) (cell a as) ys _ cells
    simp only [table, Measured.bind, List.length_cons]
    exact ⟨by rw [cost,price,Nat.succ_mul],post⟩

theorem solve_spec (r : Rule α β γ) (P : List α → List β → γ → Prop)
    (empty : ∀ ys, P [] ys (r.right ys))
    (last : ∀ a as, P (a::as) [] (r.bottom (a::as)))
    (cell : ∀ a as b bs x y z, P as (b::bs) x → P (a::as) bs y → P as bs z →
      P (a::as) (b::bs) (r.combine a b x y z)) (xs : List α) (ys : List β) :
    let q := solve r xs ys
    q.cost = xs.length*ys.length ∧ P xs ys q.value := by
  obtain ⟨count,cells⟩ := table_spec r P empty last cell ys xs
  exact ⟨count,front cells _⟩

def longer (x y : List α) := if x.length ≥ y.length then x else y

def lcs [DecidableEq α] (xs ys : List α) :=
  solve ⟨fun _ => [],fun _ => [],fun x y u v z =>
    if x = y then longer (x::z) (longer u v) else longer u v⟩ xs ys

private theorem longer_ok {p : List α → Prop} {u v : List α}
    (hu : p u) (hv : p v) : p (longer u v) := by
  unfold longer
  split <;> assumption

theorem length_longer (u v : List α) :
    (longer u v).length = max u.length v.length := by
  unfold longer
  split <;> omega

theorem lcs_spec [DecidableEq α] (xs ys : List α) :
    let q := lcs xs ys
    q.cost = xs.length*ys.length ∧ q.value.Sublist xs ∧ q.value.Sublist ys ∧
      ∀ zs : List α, zs.Sublist xs → zs.Sublist ys → zs.length ≤ q.value.length := by
  refine solve_spec _ (fun as bs (w : List α) => w.Sublist as ∧ w.Sublist bs ∧
    ∀ zs : List α, zs.Sublist as → zs.Sublist bs → zs.length ≤ w.length) ?_ ?_ ?_ xs ys
  · intro bs
    exact ⟨.refl _, List.nil_sublist _, fun _ h _ => h.length_le⟩
  · intro a as
    exact ⟨List.nil_sublist _, .refl _, fun _ _ h => h.length_le⟩
  · rintro a as b bs x y z ⟨xa,xb,optx⟩ ⟨ya,yb,opty⟩ ⟨za,zb,optz⟩
    dsimp
    have left : (longer x y).Sublist (a::as) :=
      longer_ok (p := fun w => w.Sublist (a::as)) (xa.cons a) ya
    have right : (longer x y).Sublist (b::bs) :=
      longer_ok (p := fun w => w.Sublist (b::bs)) xb (yb.cons b)
    refine ⟨?_,?_,?_⟩
    · split
      · exact longer_ok (p := fun w => w.Sublist (a::as)) (za.cons_cons a) left
      · exact left
    · split
      next eq =>
        subst b
        exact longer_ok (p := fun w => w.Sublist (a::bs)) (zb.cons_cons a) right
      · exact right
    · intro w wa wb
      rcases List.sublist_cons_iff.mp wa with wa | ⟨r,rfl,ra⟩
      · have bound := optx w wa wb
        split <;> simp only [length_longer] <;> omega
      rcases List.sublist_cons_iff.mp wb with wb | ⟨s,eq,sb⟩
      · have bound := opty _ wa wb
        split <;> simp only [length_longer] <;> omega
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have bound := optz _ ra sb
      simp only [ite_true, length_longer, List.length_cons]
      omega

inductive Align : List α → List α → ℕ → Prop
  | empty : Align [] [] 0
  | keep {xs ys n} (x : α) : Align xs ys n → Align (x::xs) (x::ys) n
  | replace {xs ys n} (x y : α) : Align xs ys n → Align (x::xs) (y::ys) (n+1)
  | erase {xs ys n} (x : α) : Align xs ys n → Align (x::xs) ys (n+1)
  | insert {xs ys n} (y : α) : Align xs ys n → Align xs (y::ys) (n+1)

def edit [DecidableEq α] (xs ys : List α) :=
  solve ⟨List.length,List.length,fun x y u v z =>
    min (min (u+1) (v+1)) (if x = y then z else z+1)⟩ xs ys

theorem Align.left (ys : List α) : Align [] ys ys.length := by
  induction ys with
  | nil => exact .empty
  | cons y _ ih => exact .insert y ih

theorem Align.right (xs : List α) : Align xs [] xs.length := by
  induction xs with
  | nil => exact .empty
  | cons x _ ih => exact .erase x ih

theorem Align.left_cost {ys : List α} {n : ℕ} (h : Align [] ys n) : ys.length = n := by
  induction ys generalizing n with
  | nil => cases h; rfl
  | cons y ys ih =>
    cases h with
    | insert _ e => rw [List.length_cons,ih e]

theorem Align.symm {xs ys : List α} {n : ℕ} (h : Align xs ys n) : Align ys xs n := by
  induction h with
  | empty => exact .empty
  | keep x _ ih => exact .keep x ih
  | replace x y _ ih => exact .replace y x ih
  | erase x _ ih => exact .insert x ih
  | insert y _ ih => exact .erase y ih

private theorem min_ok {p : ℕ → Prop} {u v : ℕ} (hu : p u) (hv : p v) :
    p (min u v) := by
  rcases le_total u v with le | le
  · rwa [min_eq_left le]
  · rwa [min_eq_right le]

theorem edit_spec [DecidableEq α] (xs ys : List α) :
    let q := edit xs ys
    q.cost = xs.length*ys.length ∧ Align xs ys q.value ∧
      ∀ n, Align xs ys n → q.value ≤ n := by
  refine solve_spec _ (fun as bs u => Align as bs u ∧ ∀ n, Align as bs n → u ≤ n)
    ?_ ?_ ?_ xs ys
  · exact fun bs => ⟨Align.left bs, fun _ h => h.left_cost.le⟩
  · exact fun a as => ⟨Align.right _, fun _ h => h.symm.left_cost.le⟩
  · rintro a as b bs x y z ⟨hx,optx⟩ ⟨hy,opty⟩ ⟨hz,optz⟩
    dsimp
    refine ⟨min_ok (min_ok (.erase a hx) (.insert b hy)) ?_, ?_⟩
    · split
      next eq => subst b; exact .keep a hz
      · exact .replace a b hz
    · intro n h
      cases h with
      | keep a h =>
        have := optz _ h
        rw [ite_eq_left rfl]
        omega
      | replace a b h =>
        have := optz _ h
        split <;> omega
      | erase a h => have := optx _ h; omega
      | insert b h => have := opty _ h; omega

theorem Align.refl (xs : List α) : Align xs xs 0 := by
  induction xs with
  | nil => exact .empty
  | cons x _ ih => exact .keep x ih

theorem Align.zero {xs ys : List α} (h : Align xs ys 0) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | keep _ h => rw [ih h]

/-- Composing two alignments may remove cancelling edits. -/
theorem Align.compose {xs ys zs : List α} {m n : ℕ} (h : Align xs ys m) (g : Align ys zs n) :
    ∃ k ≤ m+n, Align xs zs k := by
  cases h with
  | empty => exact ⟨n,by omega,g⟩
  | erase x h =>
    obtain ⟨k,le,e⟩ := Align.compose h g
    exact ⟨k+1,by omega,.erase x e⟩
  | keep x h =>
    cases g with
    | keep x g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k,le,.keep x e⟩
    | replace x z g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.replace x z e⟩
    | erase x g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.erase x e⟩
    | insert z g =>
      obtain ⟨k,le,e⟩ := Align.compose (.keep x h) g
      exact ⟨k+1,by omega,.insert z e⟩
  | replace x y h =>
    cases g with
    | keep y g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.replace x y e⟩
    | replace y z g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.replace x z e⟩
    | erase y g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.erase x e⟩
    | insert z g =>
      obtain ⟨k,le,e⟩ := Align.compose (.replace x y h) g
      exact ⟨k+1,by omega,.insert z e⟩
  | insert y h =>
    cases g with
    | keep y g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.insert y e⟩
    | replace y z g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k+1,by omega,.insert z e⟩
    | erase y g =>
      obtain ⟨k,le,e⟩ := Align.compose h g
      exact ⟨k,by omega,e⟩
    | insert z g =>
      obtain ⟨k,le,e⟩ := Align.compose (.insert y h) g
      exact ⟨k+1,by omega,.insert z e⟩
termination_by xs.length + ys.length + zs.length
decreasing_by all_goals subst_vars; simp only [List.length_cons]; omega

theorem edit_zero_iff [DecidableEq α] (xs ys : List α) :
    (edit xs ys).value = 0 ↔ xs = ys := by
  constructor
  · intro h
    have e := (edit_spec xs ys).2.1
    rw [h] at e
    exact e.zero
  · rintro rfl
    exact Nat.eq_zero_of_le_zero ((edit_spec xs xs).2.2 _ (Align.refl xs))

theorem edit_symm [DecidableEq α] (xs ys : List α) :
    (edit xs ys).value = (edit ys xs).value :=
  le_antisymm ((edit_spec xs ys).2.2 _ (edit_spec ys xs).2.1.symm)
    ((edit_spec ys xs).2.2 _ (edit_spec xs ys).2.1.symm)

theorem edit_triangle [DecidableEq α] (xs ys zs : List α) :
    (edit xs zs).value ≤ (edit xs ys).value + (edit ys zs).value := by
  obtain ⟨k,le,e⟩ := (edit_spec xs ys).2.1.compose (edit_spec ys zs).2.1
  exact ((edit_spec xs zs).2.2 k e).trans le

def shorter (x y : List α) := if x.length ≤ y.length then x else y

def scs [DecidableEq α] (xs ys : List α) :=
  solve ⟨id,id,fun x y u v z =>
    let t := shorter (x::u) (y::v)
    if x = y then shorter (x::z) t else t⟩ xs ys

private theorem shorter_ok {p : List α → Prop} {u v : List α}
    (hu : p u) (hv : p v) : p (shorter u v) := by
  unfold shorter
  split <;> assumption

theorem length_shorter (u v : List α) :
    (shorter u v).length = min u.length v.length := by
  unfold shorter
  split <;> omega

/-- Positions used by both embeddings form a common subsequence. -/
theorem common_of_super {xs ys w : List α} (hx : xs.Sublist w) (hy : ys.Sublist w) :
    ∃ r : List α, r.Sublist xs ∧ r.Sublist ys ∧ xs.length + ys.length ≤ r.length + w.length := by
  induction w generalizing xs ys with
  | nil =>
    obtain rfl := List.sublist_nil.mp hx
    obtain rfl := List.sublist_nil.mp hy
    exact ⟨[],.slnil,.slnil,le_rfl⟩
  | cons a w ih =>
    rcases List.sublist_cons_iff.mp hx with h | ⟨xs,rfl,h⟩ <;>
      rcases List.sublist_cons_iff.mp hy with g | ⟨ys,rfl,g⟩ <;>
      obtain ⟨r,rx,ry,bound⟩ := ih h g
    · exact ⟨r,rx,ry,by simp only [List.length_cons]; omega⟩
    · exact ⟨r,rx,ry.cons a,by simp only [List.length_cons]; omega⟩
    · exact ⟨r,rx.cons a,ry,by simp only [List.length_cons]; omega⟩
    · exact ⟨a::r,rx.cons_cons a,ry.cons_cons a,by simp only [List.length_cons]; omega⟩

private theorem scs_bound [DecidableEq α] (xs ys : List α) :
    let q := scs xs ys
    q.cost = xs.length*ys.length ∧ xs.Sublist q.value ∧ ys.Sublist q.value ∧
      ∀ r : List α, r.Sublist xs → r.Sublist ys →
        q.value.length + r.length ≤ xs.length + ys.length := by
  refine solve_spec _ (fun as bs (w : List α) => as.Sublist w ∧ bs.Sublist w ∧
    ∀ r : List α, r.Sublist as → r.Sublist bs → w.length + r.length ≤ as.length + bs.length)
    ?_ ?_ ?_ xs ys
  · intro bs
    exact ⟨List.nil_sublist _, .refl _, fun _ h _ => by simp [List.sublist_nil.mp h]⟩
  · intro a as
    exact ⟨.refl _, List.nil_sublist _, fun _ _ h => by simp [List.sublist_nil.mp h]⟩
  · rintro a as b bs x y z ⟨xa,xb,optx⟩ ⟨ya,yb,opty⟩ ⟨za,zb,optz⟩
    dsimp
    have left : (a::as).Sublist (shorter (a::x) (b::y)) :=
      shorter_ok (p := fun w => (a::as).Sublist w) (xa.cons_cons a) (ya.cons b)
    have right : (b::bs).Sublist (shorter (a::x) (b::y)) :=
      shorter_ok (p := fun w => (b::bs).Sublist w) (xb.cons a) (yb.cons_cons b)
    refine ⟨?_,?_,?_⟩
    · split
      · exact shorter_ok (p := fun w => (a::as).Sublist w) (za.cons_cons a) left
      · exact left
    · split
      next eq =>
        subst b
        exact shorter_ok (p := fun w => (a::bs).Sublist w) (zb.cons_cons a) right
      · exact right
    · intro r ra rb
      rcases List.sublist_cons_iff.mp ra with ra | ⟨s,rfl,sa⟩
      · have h := optx r ra rb
        split <;> simp only [length_shorter, List.length_cons] at h ⊢ <;> omega
      rcases List.sublist_cons_iff.mp rb with rb | ⟨t,eq,tb⟩
      · have h := opty _ ra rb
        split <;> simp only [length_shorter, List.length_cons] at h ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have h := optz _ sa tb
      simp only [ite_true, length_shorter, List.length_cons]
      omega

theorem scs_spec [DecidableEq α] (xs ys : List α) :
    let q := scs xs ys
    q.cost = xs.length*ys.length ∧ xs.Sublist q.value ∧ ys.Sublist q.value ∧
      ∀ w : List α, xs.Sublist w → ys.Sublist w → q.value.length ≤ w.length := by
  obtain ⟨cost,hx,hy,upper⟩ := scs_bound xs ys
  refine ⟨cost,hx,hy,?_⟩
  intro w wx wy
  obtain ⟨r,rx,ry,lower⟩ := common_of_super wx wy
  have := upper _ rx ry
  omega

theorem scs_lcs [DecidableEq α] (xs ys : List α) :
    (scs xs ys).value.length + (lcs xs ys).value.length = xs.length + ys.length := by
  obtain ⟨_,hx,hy,upper⟩ := scs_bound xs ys
  obtain ⟨_,lx,ly,opt⟩ := lcs_spec xs ys
  refine le_antisymm (upper _ lx ly) ?_
  obtain ⟨r,rx,ry,lower⟩ := common_of_super hx hy
  have := opt _ rx ry
  omega

/-- Retained symbols in an alignment form a common subsequence. -/
theorem Align.common {xs ys : List α} {n : ℕ} (h : Align xs ys n) :
    ∃ r : List α, r.Sublist xs ∧ r.Sublist ys ∧ max xs.length ys.length ≤ n + r.length := by
  induction h with
  | empty => exact ⟨[],.slnil,.slnil,le_rfl⟩
  | keep x _ ih =>
    obtain ⟨r,rx,ry,bound⟩ := ih
    exact ⟨x::r,rx.cons_cons x,ry.cons_cons x,by simp only [List.length_cons]; omega⟩
  | replace x y _ ih =>
    obtain ⟨r,rx,ry,bound⟩ := ih
    exact ⟨r,rx.cons x,ry.cons y,by simp only [List.length_cons]; omega⟩
  | erase x _ ih =>
    obtain ⟨r,rx,ry,bound⟩ := ih
    exact ⟨r,rx.cons x,ry,by simp only [List.length_cons]; omega⟩
  | insert y _ ih =>
    obtain ⟨r,rx,ry,bound⟩ := ih
    exact ⟨r,rx,ry.cons y,by simp only [List.length_cons]; omega⟩

theorem Align.of_sublist {xs ys : List α} (h : xs.Sublist ys) :
    ∃ k, Align xs ys k ∧ k + xs.length = ys.length := by
  induction h with
  | slnil => exact ⟨0,.empty,rfl⟩
  | cons y _ ih =>
    obtain ⟨k,e,bound⟩ := ih
    exact ⟨k+1,.insert y e,by simp only [List.length_cons]; omega⟩
  | cons_cons x _ ih =>
    obtain ⟨k,e,bound⟩ := ih
    exact ⟨k,.keep x e,by simp only [List.length_cons]; omega⟩

theorem edit_sublist_iff [DecidableEq α] (xs ys : List α) :
    (edit xs ys).value + xs.length = ys.length ↔ xs.Sublist ys := by
  obtain ⟨_,e,opt⟩ := edit_spec xs ys
  obtain ⟨r,rx,ry,bound⟩ := e.common
  have := rx.length_le
  constructor
  · intro eq
    rwa [rx.eq_of_length (by omega)] at ry
  · intro h
    obtain ⟨k,a,eq⟩ := Align.of_sublist h
    have := opt k a
    omega

/-- Keeping a longest common subsequence bounds the number of edits from above.
Any alignment supplies the lower bound through the subsequence it retains. -/
theorem edit_lcs [DecidableEq α] (xs ys : List α) :
    max xs.length ys.length ≤ (edit xs ys).value + (lcs xs ys).value.length ∧
    (edit xs ys).value + 2 * (lcs xs ys).value.length ≤ xs.length + ys.length := by
  obtain ⟨_,e,_⟩ := edit_spec xs ys
  obtain ⟨_,hx,hy,opt⟩ := lcs_spec xs ys
  constructor
  · obtain ⟨r,rx,ry,bound⟩ := e.common
    exact bound.trans (Nat.add_le_add_left (opt r rx ry) _)
  · have h₁ := (edit_sublist_iff _ _).mpr hx
    have h₂ := (edit_sublist_iff _ _).mpr hy
    have bound := edit_triangle xs (lcs xs ys).value ys
    rw [edit_symm xs (lcs xs ys).value] at bound
    omega

end AlgorithmAnalysis.Grid
