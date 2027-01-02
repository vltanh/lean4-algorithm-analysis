module
public import AlgorithmAnalysis.Graphs.Forests.Boruvka
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tree cuts and spanning certificates

An edge set is connected when every binary coloring constant on its
edges is constant everywhere. A connected set of size one below the
vertex count has an essential cut at every edge. This characterization
interfaces with the component labels produced by Kruskal's scan.
-/
@[expose] public section
namespace AlgorithmAnalysis.Spanning
open Finset
variable {n m : ℕ}

abbrev Edges (m : ℕ) := Finset (Fin m)
abbrev Color (n : ℕ) := Fin n → Bool

def Quiet (G : EdgeArray n m) (T : Edges m) (c : Color n) :=
  ∀ e ∈ T, c (G.x e) = c (G.y e)

def Connected (G : EdgeArray n m) (T : Edges m) :=
  ∀ c, Quiet G T c → ∀ i j, c i = c j

structure Tree (G : EdgeArray n m) (T : Edges m) : Prop where
  size : T.card + 1 = n
  connected : Connected G T

structure Cut (G : EdgeArray n m) (T : Edges m) (a : Fin m) (c : Color n) : Prop where
  quiet : Quiet G (T.erase a) c
  apart : c (G.x a) ≠ c (G.y a)

def weight (G : EdgeArray n m) (T : Edges m) := ∑ e ∈ T, G.w e

def Minimum (G : EdgeArray n m) (T : Edges m) :=
  Tree G T ∧ ∀ U, Tree G U → weight G T ≤ weight G U

variable {G : EdgeArray n m} {T U : Edges m} {a e : Fin m} {c : Color n}

theorem Connected.labels (h : Connected G T) (f : Forest.Lab n)
    (same : ∀ e ∈ T, f (G.x e) = f (G.y e)) : ∀ i j, f i = f j := by
  intro i j
  have eq := h (fun v => decide (f i = f v)) (fun e he => by simp [same e he]) i j
  simpa using eq

theorem rank_one (f : Forest.Lab n) (eq : ∀ i j, f i = f j) (pos : 0 < n) :
    Forest.rank f = 1 := by
  let i : Fin n := ⟨0,pos⟩
  apply card_eq_one.mpr
  refine ⟨f i, ?_⟩
  ext x
  simp only [mem_image,mem_univ,true_and,mem_singleton]
  exact ⟨fun ⟨j,h⟩ => h.symm.trans (eq j i),fun h => ⟨i,h.symm⟩⟩

theorem Connected.rank_list {l : List (Fin m)} (h : Connected G l.toFinset)
    (pos : 0 < n) : Forest.rank (Forest.scan G l id).1 = 1 :=
  rank_one _ (h.labels _ fun i hi => (Forest.scan_spec G l id).2.1 i
    (List.mem_toFinset.mp hi)) pos

theorem Connected.size (h : Connected G T) (pos : 0 < n) : n ≤ T.card + 1 := by
  have q : Connected G T.toList.toFinset := by simpa using h
  have spec := Forest.scan_spec G T.toList id
  have le := spec.2.2.1.length_le
  rw [length_toList] at le
  have eq := spec.2.2.2.1
  rw [q.rank_list pos,Forest.identity_rank] at eq
  omega

theorem Tree.spanning (t : Tree G T) : Forest.Spanning G T.toList := by
  have h : Connected G T.toList.toFinset := by simpa using t.connected
  have e := t.size
  refine ⟨fun i _ => h.labels _ (fun j hj =>
    (Forest.scan_spec G T.toList id).2.1 j (List.mem_toFinset.mp hj)) _ _,?_⟩
  rw [length_toList,h.rank_list (by omega)]
  exact e

theorem Tree.cut (t : Tree G T) (ha : a ∈ T) : ∃ c, Cut G T a c := by
  have h : ¬ Connected G (T.erase a) := by
    intro conn
    have := t.size
    have := card_erase_add_one ha
    have := conn.size (by omega)
    omega
  unfold Connected at h
  push Not at h
  obtain ⟨d,ok,i,j,ne⟩ := h
  refine ⟨d,ok,fun same => ne (t.connected d ?_ i j)⟩
  intro e he
  by_cases eq : e = a
  · exact eq.symm ▸ same
  · exact ok e (mem_erase.mpr ⟨eq,he⟩)

theorem kruskal_nodup (G : EdgeArray n m) : (Forest.kruskal G).Nodup := by
  have p : (Forest.ordered G).Perm (List.finRange m) := List.mergeSort_perm _ _
  exact (p.nodup_iff.mpr (List.nodup_finRange _)).sublist
    (Forest.scan_spec G (Forest.ordered G) id).2.2.1

theorem kruskal_size (t : Tree G T) : (Forest.kruskal G).length + 1 = n := by
  have eq := (Forest.minimum G).1.2
  have all := t.connected.labels _ (fun i _ => (Forest.minimum G).1.1 i (List.mem_finRange i))
  rw [rank_one _ all (by have := t.size; omega)] at eq
  exact eq

theorem kruskal_min (h : (Forest.kruskal G).length + 1 = n) :
    Minimum G (Forest.kruskal G).toFinset := by
  let l := Forest.kruskal G
  let f := (Forest.scan G l id).1
  have one : Forest.rank f = 1 := Nat.add_left_cancel ((Forest.minimum G).1.2.trans h.symm)
  have equal (i j : Fin n) : f i = f j :=
    card_le_one.mp one.le _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ j))
  refine ⟨⟨by rw [List.toFinset_card_of_nodup (kruskal_nodup _)]; exact h,?_⟩,?_⟩
  · intro d ok i j
    let k := fun v => if d v then i else j
    have hl := Forest.scan_spec G l id
    have co := hl.2.2.2.2 k (fun _ _ eq => congrArg k eq) (fun e he => by
      have both := ok e (List.mem_toFinset.mpr (hl.2.2.1.subset he))
      simp [k,both])
    by_contra ne
    have ij : i ≠ j := fun e => ne (congrArg d e)
    have inn := co i j (equal i j)
    unfold k at inn
    split_ifs at inn <;> grind
  · intro U t
    have least := Forest.optimal G t.spanning id monotone_id
    have r := List.sum_toFinset G.w U.nodup_toList
    rw [toList_toFinset] at r
    rw [weight,weight,List.sum_toFinset G.w (kruskal_nodup G),r]
    simpa [Forest.total] using least

end AlgorithmAnalysis.Spanning
