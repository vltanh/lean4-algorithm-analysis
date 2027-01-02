module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import AlgorithmAnalysis.Core.Cost

/-!
# Bron–Kerbosch branches

The candidate list contains possible additions to the current clique.
The excluded list contains vertices already considered. A completion
must be a clique among the candidates and must block every extension
from either list.
-/
@[expose] public section
namespace AlgorithmAnalysis.BronKerbosch
open Finset Measured
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Graph (n : ℕ) := V n → V n → Bool

structure Simple (g : Graph n) : Prop where
  loop : ∀ x, g x x = false
  symm : ∀ x y, g x y = g y x

def Clique (g : Graph n) (S : Finset (V n)) :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → g u v

def Extends (g : Graph n) (u : V n) (S : Finset (V n)) := ∀ v ∈ S, g u v

def Goal (g : Graph n) (P X : List (V n)) (S : Finset (V n)) :=
  (∀ u ∈ S, u ∈ P) ∧ Clique g S ∧ ∀ u ∈ P ++ X, ¬Extends g u S

def Maximal (g : Graph n) (S : Finset (V n)) :=
  Clique g S ∧ ∀ T, Clique g T → S ⊆ T → T=S

variable {g : Graph n} {P X : List (V n)} {S : Finset (V n)} {v : V n}

theorem Simple.maximal (h : Simple g) (S : Finset (V n)) :
    Goal g (List.finRange n) [] S ↔ Maximal g S := by
  simp only [Goal,List.mem_finRange,List.append_nil,forall_const,implies_true,true_and]
  constructor
  · rintro ⟨c,q⟩
    refine ⟨c,fun T t sub => Subset.antisymm (fun u m => ?_) sub⟩
    by_contra e
    exact q u (fun x l => t _ m _ (sub l) (fun eq => e (eq ▸ l)))
  · rintro ⟨c,q⟩
    refine ⟨c,fun u add => ?_⟩
    have t : Clique g (insert u S) := by
      intro x l y r ne
      rcases mem_insert.mp l with rfl|hx <;> rcases mem_insert.mp r with rfl|hy
      · exact (ne rfl).elim
      · exact add _ hy
      · rw [h.symm]; exact add _ hx
      · exact c _ hx _ hy ne
    have m : u ∈ S := (q _ t (subset_insert _ _)) ▸ mem_insert_self _ _
    have := add u m
    simp [h.loop] at this

theorem exclude (nd : P.Nodup) (mv : v ∈ P) (S : Finset (V n)) :
    Goal g (P.erase v) (v::X) S ↔ Goal g P X S ∧ v ∉ S := by
  have labels (u) : u ∈ P.erase v ++ v::X ↔ u ∈ P ++ X := by
    rw [List.mem_append,List.mem_append,nd.mem_erase_iff,List.mem_cons]
    grind
  simp only [Goal,nd.mem_erase_iff,labels]
  grind

theorem Simple.includeVertex (h : Simple g) (nd : P.Nodup) (mv : v ∈ P) (S : Finset (V n)) :
    Goal g ((P.erase v).filter (g v)) (X.filter (g v)) S ↔
      Goal g P X (insert v S) ∧ v ∉ S := by
  have labels (u) :
      u ∈ (P.erase v).filter (g v) ++ X.filter (g v) ↔ u ∈ P ++ X ∧ g u v := by
    simp only [List.mem_append,List.mem_filter,nd.mem_erase_iff,h.symm v u]
    have := h.loop v
    grind
  simp only [Goal,List.mem_filter,nd.mem_erase_iff,labels]
  constructor
  · rintro ⟨sub,c,b⟩
    refine ⟨⟨?_,?_,?_⟩,fun m => (sub _ m).1.1 rfl⟩
    · intro x m
      rcases mem_insert.mp m with rfl|u
      · exact mv
      · exact (sub _ u).1.2
    · intro x l y r ne
      rcases mem_insert.mp l with rfl|hx <;> rcases mem_insert.mp r with rfl|hy
      · exact (ne rfl).elim
      · exact (sub _ hy).2
      · rw [h.symm]; exact (sub _ hx).2
      · exact c _ hx _ hy ne
    · intro x m q
      exact b x ⟨m,q _ (mem_insert_self _ _)⟩ (fun y e => q _ (mem_insert_of_mem e))
  · rintro ⟨⟨sub,c,b⟩,ne⟩
    refine ⟨?_,?_,?_⟩
    · intro x m
      have nx : v ≠ x := fun e => ne (e ▸ m)
      exact ⟨⟨Ne.symm nx,sub _ (mem_insert_of_mem m)⟩,c _ (mem_insert_self _ _) _
        (mem_insert_of_mem m) nx⟩
    · exact fun x l y r => c x (mem_insert_of_mem l) y (mem_insert_of_mem r)
    · rintro x ⟨m,a⟩ q
      refine b _ m (fun y e => ?_)
      rcases mem_insert.mp e with rfl|l
      · exact a
      · exact q _ l

inductive Event | call | adjacency

def nonneighbor (g : Graph n) (pivot : V n) : List (V n) → Measured Event (Option (V n))
  | [] => .pure none
  | x::xs => (Measured.mk (g pivot x) 1).bind fun yes =>
    if yes then nonneighbor g pivot xs else .pure (some x)

def pick (g : Graph n) (P : List (V n)) : List (V n) → Measured Event (Option (V n))
  | [] => .pure P.head?
  | x::_ => nonneighbor g x P

theorem nonneighbor_spec (g : Graph n) (u : V n) (P : List (V n)) :
    (nonneighbor g u P).Ensures P.length fun
      | none => ∀ x ∈ P, g u x
      | some v => v ∈ P := by
  induction P with
  | nil => exact ⟨Nat.zero_le _,by simp [nonneighbor,Measured.pure]⟩
  | cons x xs ih =>
    simp only [nonneighbor,Measured.bind,Ensures,List.length_cons]
    split
    next h =>
      obtain ⟨b,e⟩ := ih
      cases r : (nonneighbor g u xs).value with
      | none => rw [r] at e; exact ⟨by omega,by simp [h]; exact e⟩
      | some y => rw [r] at e; exact ⟨by omega,List.mem_cons_of_mem _ e⟩
    next => exact ⟨by simp [Measured.pure],List.mem_cons_self⟩

def terminal (X : List (V n)) : List (Finset (V n)) := if X.isEmpty then [∅] else []

def Answers (g : Graph n) (P X : List (V n)) (out : List (Finset (V n))) :=
  out.Nodup ∧ ∀ S, S ∈ out ↔ Goal g P X S

theorem stop (g : Graph n) (X : List (V n)) : Answers g [] X (terminal X) := by
  refine ⟨by cases X <;> simp [terminal],fun S => ?_⟩
  by_cases e : S=∅
  · subst S
    cases X with
    | nil => simp [Goal,Clique,terminal]
    | cons u X =>
      exact iff_of_false (by simp [terminal]) (fun h =>
        h.2.2 u List.mem_cons_self (by simp [Extends]))
  · obtain ⟨u,m⟩ := ne_empty_iff_nonempty.mp e
    have bad : ¬ Goal g [] X S := fun h => by have := h.1 _ m; contradiction
    cases X <;> simp [terminal,e,bad]

theorem pick_spec (g : Graph n) (P X : List (V n)) :
    (pick g P X).Ensures P.length fun
      | none => Answers g P X (terminal X)
      | some v => v ∈ P := by
  cases X with
  | nil =>
    cases P with
    | nil => exact ⟨Nat.zero_le _,stop _ _⟩
    | cons => exact ⟨Nat.zero_le _,List.mem_cons_self⟩
  | cons u X =>
    obtain ⟨c,e⟩ := nonneighbor_spec g u P
    refine ⟨c,?_⟩
    rw [pick]
    cases r : (nonneighbor g u P).value with
    | some v => rw [r] at e; exact e
    | none =>
      rw [r] at e
      refine ⟨List.nodup_nil,fun S => iff_of_false (by simp [terminal]) ?_⟩
      exact fun h => h.2.2 _ (List.mem_append_right _ List.mem_cons_self)
        (fun x m => e _ (h.1 _ m))

end AlgorithmAnalysis.BronKerbosch
