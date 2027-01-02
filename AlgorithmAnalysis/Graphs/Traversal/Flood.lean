module
public import AlgorithmAnalysis.Graphs.Traversal.Postorder

/-! Four-neighbor flood fill on a row-major grid, using the verified DFS
forest. Blocked cells have no neighbors and are masked out of the labels. -/
@[expose] public section
namespace AlgorithmAnalysis.Flood
open Postorder
variable {n : ℕ}

def Adj (w a b : ℕ) : Prop :=
  (0 < w ∧ (a+w=b ∨ b+w=a)) ∨ (a/w=b/w ∧ (a+1=b ∨ b+1=a))

instance (w a b : ℕ) : Decidable (Adj w a b) := by unfold Adj; infer_instance

def link (w : ℕ) (live : Fin n → Bool) (x : Fin n) (j : ℕ) : Option (Fin n) :=
  if hj : j<n then
    if live x ∧ live ⟨j,hj⟩ ∧ Adj w x j then some ⟨j,hj⟩ else none
  else none

def row (w : ℕ) (live : Fin n → Bool) (x : Fin n) :=
  [x.val-w,x.val+w,x.val-1,x.val+1].filterMap (link w live x)

theorem member (w : ℕ) (live : Fin n → Bool) (x y : Fin n) :
    y ∈ row w live x ↔ live x ∧ live y ∧ Adj w x y := by
  rw [row,List.mem_filterMap]
  constructor
  · rintro ⟨j,_,h⟩
    unfold link at h
    split at h
    · split at h
      next a =>
        obtain rfl := Option.some.inj h
        exact a
      next => contradiction
    · contradiction
  · intro h
    refine ⟨y.val,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      have a := h.2.2
      unfold Adj at a
      omega
    · simp [link,y.isLt,h.1,h.2.1,h.2.2]

theorem symm (w : ℕ) (live : Fin n → Bool) (x y : Fin n) (h : y ∈ row w live x) :
    x ∈ row w live y := by
  obtain ⟨a,b,c⟩ := (member _ _ _ _).mp h
  exact (member _ _ _ _).mpr ⟨b,a,by unfold Adj at *; omega⟩

inductive Connected (w : ℕ) (live : Fin n → Bool) (s : Fin n) : Fin n → Prop
  | start : live s → Connected w live s s
  | step {x y : Fin n} : Connected w live s x → Adj w x y → live y → Connected w live s y

theorem Connected.ends {w : ℕ} {live : Fin n → Bool} {x y : Fin n}
    (p : Connected w live x y) : live x ∧ live y ∧ Search.Path (row w live) x y := by
  induction p with
  | start h => exact ⟨h,h,.root⟩
  | step _ a b ih => exact ⟨ih.1,b,.step ih.2.2 ((member _ _ _ _).mpr ⟨ih.2.1,b,a⟩)⟩

theorem connected (w : ℕ) (live : Fin n → Bool) (x y : Fin n) (a : live x)
    (p : Search.Path (row w live) x y) : Connected w live x y := by
  induction p with
  | root => exact .start a
  | step _ m ih =>
    obtain ⟨_,b,c⟩ := (member _ _ _ _).mp m
    exact .step ih c b

def labels (w : ℕ) (live : Fin n → Bool) :=
  (forest (row w live) (List.finRange n)).map fun z =>
    Vector.ofFn fun i => if live i then z.tag i else none

theorem labels_spec (w : ℕ) (live : Fin n → Bool) (x y : Fin n) :
    (∃ c, (labels w live).value[x.val] = some c ∧ (labels w live).value[y.val] = some c) ↔
      Connected w live x y := by
  have h := components_spec (row w live) (symm w live) x y
  simp only [labels,Measured.map,Vector.getElem_ofFn,Fin.eta]
  constructor
  · rintro ⟨c,a,b⟩
    split at a <;> try contradiction
    split at b <;> try contradiction
    exact connected _ _ _ _ (by assumption) (h.mp (a.trans b.symm))
  · intro p
    obtain ⟨a,b,c⟩ := p.ends
    obtain ⟨r,e,_⟩ := (forest_spec (row w live) _ (List.Perm.refl (List.finRange n))).2.2 y
    exact ⟨r,by rw [ite_eq_left a,h.mpr c,e],by rw [ite_eq_left b,e]⟩

theorem cost (w : ℕ) (live : Fin n → Bool) :
    (labels w live).cost = work (row w live) ∧ (labels w live).cost ≤ 6*n := by
  have bound (xs : List (Fin n)) :
      (xs.map fun x => (row w live x).length).sum ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have b : (row w live x).length ≤ 4 :=
        List.length_filterMap_le (link w live x) [x.val-w,x.val+w,x.val-1,x.val+1]
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have e := (forest_spec (row w live) _ (List.Perm.refl (List.finRange n))).1
  simp only [labels,Measured.map,e,work]
  have := bound (List.finRange n)
  rw [List.length_finRange] at this
  exact ⟨trivial,by omega⟩

theorem touches {w : ℕ} {live : Fin n → Bool} {x y : Fin n} (h : live y)
    (p : Search.Path (row w live) x y) : live x := by
  induction p with
  | root => exact h
  | step _ m ih => exact ih ((member _ _ _ _).mp m).1

def representatives (w : ℕ) (live : Fin n → Bool) :=
  (labels w live).bind fun v =>
    ⟨(List.finRange n).filter (fun x => v[x.val] == some x),n⟩

theorem representative_iff (w : ℕ) (live : Fin n → Bool) (x : Fin n) :
    x ∈ (representatives w live).value ↔ (labels w live).value[x.val] = some x := by
  simp [representatives,Measured.bind]

theorem unique (w : ℕ) (live : Fin n → Bool) (x : Fin n) (hx : live x) :
    ∃! r, r ∈ (representatives w live).value ∧ Connected w live r x := by
  obtain ⟨r,e,p,_⟩ := (forest_spec (row w live) _ (List.Perm.refl (List.finRange n))).2.2 x
  have hr := touches hx p
  have a : (labels w live).value[x.val] = some r := by
    simp [labels,Measured.map,hx,e]
  have b : (labels w live).value[r.val] = some r := by
    have eq := (components_spec (row w live) (symm w live) r x).mpr p
    simp [labels,Measured.map,hr,eq,e]
  refine ⟨r,⟨(representative_iff _ _ _).mpr b,connected _ _ _ _ hr p⟩,?_⟩
  rintro u ⟨m,c⟩
  obtain ⟨k,d,f⟩ := (labels_spec _ _ _ _).mpr c
  exact Option.some.inj (((representative_iff _ _ _).mp m).symm.trans
    (d.trans (f.symm.trans a)))

theorem separate (w : ℕ) (live : Fin n → Bool) :
    let rs := (representatives w live).value
    rs.Nodup ∧ (∀ x ∈ rs, live x = true) ∧
    ∀ x ∈ rs, ∀ y ∈ rs, Connected w live x y → x=y := by
  refine ⟨List.Nodup.filter _ (List.nodup_finRange n),?_,?_⟩
  · intro x hx
    have e := (representative_iff _ _ _).mp hx
    exact ((labels_spec _ _ _ _).mp ⟨x,e,e⟩).ends.1
  · intro x hx y hy c
    obtain ⟨k,d,f⟩ := (labels_spec _ _ _ _).mpr c
    rw [(representative_iff _ _ _).mp hx] at d
    rw [(representative_iff _ _ _).mp hy] at f
    exact Option.some.inj (d.trans f.symm)

def rooms (w : ℕ) (live : Fin n → Bool) := (representatives w live).map List.length

theorem rooms_spec (w : ℕ) (live : Fin n → Bool) :
    let z := rooms w live
    z.value = (representatives w live).value.length ∧
    z.cost = 3*n + ((List.finRange n).map fun x => (row w live x).length).sum ∧
    z.cost ≤ 3*n + 4*((List.finRange n).filter live).length := by
  have b (xs : List (Fin n)) :
      (xs.map fun x => (row w live x).length).sum ≤ 4*(xs.filter live).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h : live x
      · have e : row w live x = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro y m
          have := ((member _ _ _ _).mp m).1
          exact Bool.false_ne_true (h.symm.trans this)
        simpa [h,e] using ih
      · have lim : (row w live x).length ≤ 4 :=
          List.length_filterMap_le (link w live x) [x.val-w,x.val+w,x.val-1,x.val+1]
        simp only [List.map_cons,List.sum_cons,List.filter_cons,h,↓reduceIte,List.length_cons]
        omega
  have := b (List.finRange n)
  simp only [rooms,Measured.map,representatives,Measured.bind,(cost w live).1,Postorder.work]
  exact ⟨trivial,by omega,by omega⟩

end AlgorithmAnalysis.Flood
