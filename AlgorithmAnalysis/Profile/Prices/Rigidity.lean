module
public import AlgorithmAnalysis.Profile.Prices.Saturation

/-!
# Rigidity at minimum span

Equality in the volume bound makes each peeled face translate by a
constant. Injectivity follows by induction. Symmetry of the resulting
interval of values then forces all admissible increments to be additive.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Saturated
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b p : I → ℕ} {f : (I → ℕ) → ℕ}

theorem monotone_on (sat : Saturated b f) (d : Diminishing f) {x y : I → ℕ}
    (xy : x ≤ y) (yb : y ≤ b) : f x ≤ f y := by
  obtain ⟨u,ub,r,e⟩ := sat _ le_rfl
  have eq := eq_of_total_eq ub r
  subst u
  let z := y - x
  have zb : z ≤ b := fun i => (Nat.sub_le _ _).trans (yb i)
  have xz : x + z = y := funext fun i => Nat.add_sub_cancel' (xy i)
  have bz : b - z + z = b := funext fun i => Nat.sub_add_cancel (zb i)
  have le : x ≤ b - z := fun i => by
    change x i ≤ b i - z i
    exact Nat.le_sub_of_add_le (show x i + z i ≤ b i from (congrFun xz i).le.trans (yb i))
  have high : f (b-z) ≤ f b := by
    have top : b-z ≤ b := fun _ => Nat.sub_le _ _
    rcases le_total (f (b-z)) (f b) with a | a
    · exact a
    · exact le_of_eq (congrArg f (le_antisymm top (e _ (mem_box.mpr top) a)))
  have h := d _ _ le z
  rw [xz,bz] at h
  omega

def Tight (b p : I → ℕ) (f : (I → ℕ) → ℕ) :=
  f p + (∏ j, (b j - p j + 1)) = f b + 1

/-- Translate the lowest slice to the next slice. Equality forces its
offset to be the number of points of this slice. -/
theorem translate (sat : Saturated b f) (d : Diminishing f) (tight : Tight b p f)
    {i : I} (tb : p + Pi.single i 1 ≤ b) (ex : Exposes (box b) f (p + Pi.single i 1)) :
    Tight b (p + Pi.single i 1) f ∧
    ∀ x, p ≤ x → x ≤ b → x i = p i →
      f (x + Pi.single i 1) = f x + (∏ j ∈ univ.erase i, (b j - p j + 1)) := by
  let t := p + Pi.single i 1
  let S := univ.erase i
  let z := corner b p S
  have pb : p ≤ b := le_trans (fun j => Nat.le_add_right (p j) _) tb
  have zb : z ≤ b := by
    intro j
    by_cases h : j = i
    · simpa [z,corner,S,h] using pb i
    simp [z,corner,S,h]
  have zi : z i = p i := by simp [z,corner,S]
  have zt : corner b t S = z + Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [z,t,corner,S,h]
  have prod : (∏ j ∈ S, (b j - t j + 1)) = ∏ j ∈ S, (b j - p j + 1) :=
    prod_congr rfl fun j hj => by simp [t,(mem_erase.mp hj).1]
  have tail := sat.face d tb ex univ
  rw [show corner b (p + Pi.single i 1) univ = b by ext; simp [corner]] at tail
  have lt : f z < f t := by
    apply lt_of_not_ge
    intro h
    have q : t i ≤ z i := ex z (mem_box.mpr zb) h i
    rw [zi] at q
    simp [t] at q
  have face := sat.face d tb ex S
  change f t + (∏ j ∈ S, (b j - t j + 1)) ≤ f (corner b t S) + 1 at face
  rw [prod,zt] at face
  unfold Tight at *
  rw [volume_step (mem_univ i) tb] at tight
  have dr := d p z (by
    intro j
    by_cases h : j = i
    · subst j; exact zi.ge
    simpa [z,corner,S,h] using pb j) (Pi.single i 1)
  change f (z + Pi.single i 1) + f p ≤ f t + f z at dr
  change f t + _ ≤ _ at tail
  change f p + (_ + (∏ j ∈ S, (b j - p j + 1))) = _ at tight
  constructor
  · change f t + _ = _
    omega
  intro x px xb xi
  have xz : x ≤ z := by
    intro j
    by_cases h : j = i
    · subst j; exact le_of_eq (xi.trans zi.symm)
    simpa [z,corner,S,h] using xb j
  have hi := d _ _ px (Pi.single i 1)
  have lo := d _ _ xz (Pi.single i 1)
  change f (x + Pi.single i 1) + f p ≤ f t + f x at hi
  change f (x + Pi.single i 1) = f x + (∏ j ∈ S, (b j - p j + 1))
  omega

private theorem separate (sat : Saturated b f) (d : Diminishing f) (pb : p ≤ b)
    (e : Exposes (box b) f p) (tight : Tight b p f) :
    ∀ x y, p ≤ x → x ≤ b → p ≤ y → y ≤ b → f x = f y → x = y := by
  suffices ∀ n, total b ≤ total p + n →
      ∀ x y, p ≤ x → x ≤ b → p ≤ y → y ≤ b → f x = f y → x = y from
    this _ (Nat.le_add_left _ _)
  intro n
  induction n generalizing p with
  | zero =>
    intro cap x y px xb py yb _
    have eq := eq_of_total_eq pb (le_antisymm (total_mono pb) (by omega))
    subst p
    exact (le_antisymm xb px).trans (le_antisymm py yb)
  | succ n ih =>
    intro cap x y px xb py yb eq
    by_cases full : total b ≤ total p
    · have z := eq_of_total_eq pb (le_antisymm (total_mono pb) full)
      subst p
      exact (le_antisymm xb px).trans (le_antisymm py yb)
    obtain ⟨i,tb,ex⟩ := sat.step pb e (by omega)
    obtain ⟨best,move⟩ := sat.translate d tight tb ex
    have next := ih tb ex best (show total b ≤ total (p + Pi.single i 1) + n by
      rw [total_single]; omega)
    let t := p + Pi.single i 1
    by_cases high : f t ≤ f x
    · exact next _ _ (ex _ (mem_box.mpr xb) high) xb
        (ex _ (mem_box.mpr yb) (high.trans eq.le)) yb eq
    have same (u) (pu : p ≤ u) (ub : u ≤ b) (fu : f u = f x) : u i = p i := by
      exact le_antisymm (le_of_not_gt fun lt =>
        high ((sat.monotone_on d (add_single_le pu lt) ub).trans fu.le)) (pu i)
    have xi := same x px xb rfl
    have yi := same y py yb eq.symm
    have pos : p i < b i := by simpa using tb i
    have lift (u) (pu : p ≤ u) (ub : u ≤ b) (ui : u i = p i) :
        t ≤ u + Pi.single i 1 ∧ u + Pi.single i 1 ≤ b :=
      ⟨fun j => Nat.add_le_add_right (pu j) _,add_single_le ub (ui.trans_lt pos)⟩
    obtain ⟨tx,ux⟩ := lift x px xb xi
    obtain ⟨ty,uy⟩ := lift y py yb yi
    have heq := next _ _ tx ux ty uy (by rw [move x px xb xi,move y py yb yi,eq])
    exact funext fun j => Nat.add_right_cancel (congrFun heq j)

/-- Every normalized value in the interval occurs exactly once. -/
theorem inj (sat : Saturated b f) (d : Diminishing f)
    (h : f 0 + (∏ i, (b i + 1)) = f b + 1) : Set.InjOn f (box b) := by
  have base : Tight b 0 f := by simpa [Tight] using h
  intro x hx y hy eq
  exact sat.separate d (fun _ => Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _) base x y
    (fun _ => Nat.zero_le _) (mem_box.mp hx) (fun _ => Nat.zero_le _) (mem_box.mp hy) eq

private theorem interval_sum {g : (I → ℕ) → ℕ} (h : Set.InjOn g (box b))
    (into : ∀ x ≤ b, g x < (box b).card) :
    (∑ x ∈ box b, g x) = ∑ i ∈ range (box b).card, i := by
  have image : (box b).image g = range (box b).card := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_range,card_image_of_injOn h])
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (into _ (mem_box.mp hx))
  rw [← image,sum_image h]

private theorem complement (sat : Saturated b f) (d : Diminishing f)
    (h : f 0 + (∏ i, (b i + 1)) = f b + 1) (x : I → ℕ) (xb : x ≤ b) :
    f x + f (b-x) = f 0 + f b := by
  have inj := sat.inj d h
  have bound (y : I → ℕ) (yb : y ≤ b) : f 0 ≤ f y ∧ f y ≤ f b :=
    ⟨sat.monotone_on d (fun _ => Nat.zero_le _) yb,sat.monotone_on d yb le_rfl⟩
  let u (y : I → ℕ) := f b - f (b-y)
  let v (y : I → ℕ) := f y - f 0
  have inside (y : I → ℕ) : b-y ≤ b := fun _ => Nat.sub_le _ _
  have iu : Set.InjOn u (box b) := by
    intro y hy z hz e
    dsimp [u] at e
    have m := bound _ (inside y)
    have n := bound _ (inside z)
    have same := inj (mem_box.mpr (inside y)) (mem_box.mpr (inside z)) (by omega)
    ext j
    have l : y j ≤ b j := mem_box.mp hy j
    have r : z j ≤ b j := mem_box.mp hz j
    have eq : b j - y j = b j - z j := congrFun same j
    omega
  have iv : Set.InjOn v (box b) := by
    intro y hy z hz e
    apply inj hy hz
    have m := bound _ (mem_box.mp hy)
    have n := bound _ (mem_box.mp hz)
    dsimp [v] at e
    omega
  have size : (box b).card = ∏ i, (b i + 1) := by simp [box,Fintype.card_piFinset]
  have sums : (∑ y ∈ box b, u y) = ∑ y ∈ box b, v y := by
    apply (interval_sum iu ?_).trans (interval_sum iv ?_).symm
    · intro y _
      have := bound _ (inside y)
      dsimp [u]
      omega
    · intro y yb
      have := bound _ yb
      dsimp [v]
      omega
  have le : ∀ y ∈ box b, u y ≤ v y := by
    intro y hy
    have full : b-y+y = b := funext fun i => Nat.sub_add_cancel (mem_box.mp hy i)
    have dr := d 0 (b-y) (fun _ => Nat.zero_le _) y
    rw [full,zero_add] at dr
    dsimp [u,v]
    omega
  have eq := (sum_eq_sum_iff_of_le le).mp sums x (mem_box.mpr xb)
  have := bound _ xb
  have := bound _ (inside x)
  dsimp [u,v] at eq
  omega

theorem add (sat : Saturated b f) (d : Diminishing f)
    (h : f 0 + (∏ i, (b i + 1)) = f b + 1) (x y : I → ℕ) (xy : x+y ≤ b) :
    f (x+y) + f 0 = f x + f y := by
  have yb : y ≤ b := fun i => (Nat.le_add_left _ _).trans (xy i)
  have le : x ≤ b-y := fun i => Nat.le_sub_of_add_le (xy i)
  have full : b-y+y = b := funext fun i => Nat.sub_add_cancel (yb i)
  have upper := d 0 x (fun _ => Nat.zero_le _) y
  rw [zero_add] at upper
  have lower := d x (b-y) le y
  rw [full] at lower
  have eq := sat.complement d h _ yb
  omega

theorem affine (sat : Saturated b f) (d : Diminishing f)
    (h : f 0 + (∏ i, (b i + 1)) = f b + 1) :
    ∃ w, ∀ x ≤ b, f x = f 0 + price w x := by
  let w (i : I) := f (Pi.single i 1) - f 0
  refine ⟨w,?_⟩
  intro x xb
  suffices ∀ n, total x ≤ n → f x = f 0 + price w x from this _ le_rfl
  intro n
  induction n generalizing x with
  | zero =>
    intro le
    have z : (0 : I → ℕ) = x := eq_of_total_eq (fun _ => Nat.zero_le _)
      (by rw [Nat.eq_zero_of_le_zero le]; simp [total])
    subst x
    simp [price]
  | succ n ih =>
    intro le
    by_cases all : x ≤ 0
    · have z := le_antisymm all (show (0 : I → ℕ) ≤ x from fun _ => Nat.zero_le _)
      subst x
      simp [price]
    obtain ⟨i,gap⟩ := not_forall.mp (Pi.le_def.not.mp all)
    have pos : 0 < x i := lt_of_not_ge gap
    let y := Function.update x i (x i - 1)
    have eq : y + Pi.single i 1 = x := by
      ext j
      by_cases ne : j = i
      · subst j; simp [y,Nat.sub_add_cancel pos]
      simp [y,ne]
    have up : y + Pi.single i 1 ≤ b := eq.le.trans xb
    have a := sat.add d h _ _ up
    have t := ih (x := y) (fun j => (Nat.le_add_right _ _).trans (up j))
      (by rw [← eq,total_single] at le; omega)
    rw [← eq,price_single]
    have base : f 0 ≤ f (Pi.single i 1) := sat.monotone_on d (fun _ => Nat.zero_le _)
      (fun j => (Nat.le_add_left _ _).trans (up j))
    have wi : w i = f (Pi.single i 1) - f 0 := rfl
    omega

end AlgorithmAnalysis.Profile.Saturated
