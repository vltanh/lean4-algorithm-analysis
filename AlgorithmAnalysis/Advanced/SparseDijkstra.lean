module
public import AlgorithmAnalysis.Advanced.WalkBudget

/-!
# A sparse Dijkstra queue for nonnegative integer costs

With quota one, accepting a vertex finalizes its shortest distance.
Every walk of cost at most a given threshold guarantees an accepted
ticket below that threshold. This argument permits edges of cost zero.
-/
@[expose] public section
namespace AlgorithmAnalysis.WalkQueue
open Measured Finset
variable {V : Type} {g : Rows V} {s x y : V} {d : ℕ}

theorem Walk.append {y : V} {b : ℕ} (p : Walk g s x d) (q : Walk g x y b) :
    Walk g s y (d+b) := by
  induction q with
  | start => exact p
  | step _ e ih => rw [← Nat.add_assoc]; exact ih.step e

variable [LinearOrder V] {xs : List (Ticket V)}

theorem Complete.distinct (h : Complete g s 1 xs) : (xs.map dst).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro v
  have e : (fun a : Ticket V => dst a == v) = fun a => decide (dst a=v) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simp)
  simpa [List.count_eq_countP,List.countP_map,hits,Function.comp_def,e] using h.quota v

theorem Complete.unique (h : Complete g s 1 xs) (a b : Ticket V)
    (l : a ∈ xs) (r : b ∈ xs) (e : dst a = dst b) : a=b :=
  (List.nodup_map_iff_inj_on (h.distinct.of_map dst)).mp h.distinct a l b r e

theorem Complete.reaches (h : Complete g s 1 xs) (w : Walk g s x d) :
    ∃ a ∈ xs, dst a=x ∧ price a ≤ d := by
  induction w with
  | start =>
    rw [← below_pos,h.balance]
    have e : 0 < below s 0 (offer s 0 :: xs.flatMap (emit g)) :=
      (below_pos _ _ _).mpr ⟨_,List.mem_cons_self,rfl,le_rfl⟩
    omega
  | @step u v b w _ m ih =>
    obtain ⟨a,ha,rfl,le⟩ := ih
    rw [← below_pos,h.balance]
    have e : 0 < below v (b+w) (offer s 0 :: xs.flatMap (emit g)) := by
      refine (below_pos _ _ _).mpr ⟨offer v (price a+w),?_,rfl,Nat.add_le_add_right le _⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨_,m,rfl⟩⟩)
    omega

theorem Complete.minimum (h : Complete g s 1 xs) {a : Ticket V}
    (m : a ∈ xs) (w : Walk g s (dst a) d) : price a ≤ d := by
  obtain ⟨b,l,e,q⟩ := h.reaches w
  rwa [h.unique _ _ l m e] at q

def distances : List (Ticket V) → V → Option ℕ
  | [] => fun _ => none
  | a::xs => Function.update (distances xs) (dst a) (some (price a))

theorem distances_spec (xs : List (Ticket V)) (distinct : (xs.map dst).Nodup) (v : V) (d : ℕ) :
    distances xs v = some d ↔ ∃ a ∈ xs, dst a=v ∧ price a=d := by
  induction xs with
  | nil => simp [distances]
  | cons a xs ih =>
    obtain ⟨l,r⟩ := List.nodup_cons.mp distinct
    by_cases h : v=dst a
    · subst v
      have ne : ∀ t ∈ xs, dst t ≠ dst a := fun t m e => l (List.mem_map.mpr ⟨_,m,e⟩)
      simp [distances]
      grind
    · simp [distances,h,Ne.symm h,ih r]

def Best (g : Rows V) (s v : V) (d : ℕ) :=
  Walk g s v d ∧ ∀ b, Walk g s v b → d ≤ b

theorem Complete.distance (h : Complete g s 1 xs) (v : V) (d : ℕ) :
    distances xs v = some d ↔ Best g s v d := by
  rw [distances_spec xs h.distinct]
  constructor
  · rintro ⟨a,m,rfl,rfl⟩
    exact ⟨h.paths _ m,fun _ => h.minimum m⟩
  · rintro ⟨w,lo⟩
    obtain ⟨a,m,rfl,b⟩ := h.reaches w
    exact ⟨a,m,rfl,le_antisymm b (lo _ (h.paths _ m))⟩

abbrev Arc (V : Type) := V × V × ℕ

def rows : List (Arc V) → Rows V
  | [] => fun _ => []
  | (u,v,w)::es =>
    let tail := rows es
    fun x => if x = u then (v,w)::tail x else tail x

def rev (es : List (Arc V)) := es.map fun (u,v,w) => (v,u,w)

theorem rows_iff (es : List (Arc V)) (x y : V) (w : ℕ) :
    (y,w) ∈ rows es x ↔ (x,y,w) ∈ es := by
  induction es with
  | nil => simp [rows]
  | cons e es ih =>
    obtain ⟨u,v,d⟩ := e
    by_cases h : x=u <;> simp [rows,h,ih]; grind

theorem rev_iff (es : List (Arc V)) (x y : V) (w : ℕ) :
    (y,w) ∈ rows (rev es) x ↔ (x,w) ∈ rows es y := by
  simp [rows_iff,rev]

theorem reverse {es : List (Arc V)} (w : Walk (rows es) s x d) :
    Walk (rows (rev es)) x s d := by
  induction w with
  | start => exact .start
  | @step u v b c _ e ih =>
    have m := (rev_iff es v u c).mpr e
    rw [Nat.add_comm]
    simpa using (Walk.step .start m).append ih

theorem reverse_iff (es : List (Arc V)) (s x : V) (d : ℕ) :
    Walk (rows (rev es)) x s d ↔ Walk (rows es) s x d := by
  refine ⟨fun h => ?_,reverse⟩
  have e : rev (rev es) = es := by simp [rev,Function.comp_def]
  simpa only [e] using reverse h

variable [Fintype V]

theorem size_rows (es : List (Arc V)) : edges (rows es) = es.length := by
  induction es with
  | nil => simp [rows,edges]
  | cons e es ih =>
    obtain ⟨u,v,d⟩ := e
    rw [List.length_cons,← ih]
    unfold edges
    rw [← add_sum_erase _ _ (mem_univ u),← add_sum_erase _ (fun x =>
      (rows es x).length) (mem_univ u)]
    have eq (x) (m : x ∈ univ.erase u) : rows ((u,v,d)::es) x = rows es x := by
      simp [rows,(mem_erase.mp m).1]
    rw [sum_congr rfl (fun x m => congrArg List.length (eq x m))]
    simp [rows,Nat.add_assoc,Nat.add_comm]

def dijkstra (es : List (Arc V)) (s : V) := (solve (rows es) s 1).map distances

theorem dijkstra_spec (es : List (Arc V)) (s : V) :
    (dijkstra es s).Ensures (bound 1 es.length) fun f =>
      ∀ v d, f v = some d ↔ Best (rows es) s v d := by
  obtain ⟨c,h⟩ := solve_spec (rows es) s 1
  rw [size_rows] at c
  exact ⟨c,h.distance⟩

end AlgorithmAnalysis.WalkQueue
