module
public import AlgorithmAnalysis.DynamicProgramming.MachineIndex

/-!
# Reconstructing machine schedules

On the return pass, an accepted job reads the later bookings attached to
its finish key. Prepend the job to those bookings and store the resulting
list at its predecessor key. A zero predecessor completes a machine's row.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines

variable {α : Type} {n : ℕ}

structure Program (α : Type) where
  rows : Rooms.Schedule α
  tails : Array (List α)

def Program.read (u : Program α) (p : ℕ) : List α :=
  if p = 0 then [] else u.tails[p]?.getD []

def blank (n : ℕ) : Program α := ⟨[],Array.replicate (n+1) []⟩

def Program.link (u : Program α) (p e : ℕ) (x : α) : Program α :=
  let next := x::u.read e
  if p = 0 then ⟨next::u.rows,u.tails⟩
  else ⟨u.rows,u.tails.setIfInBounds p next⟩

structure Realized (start finish : α → ℕ) (v : Vector ℕ n) (a : List ℕ) (ys : List α)
    (u : Program α) : Prop where
  size : u.tails.size = n+1
  pending : ∀ j ∈ a, Ready start finish (release v j,u.read j)
  done : ∀ r ∈ u.rows, Scheduling.Feasible start finish r
  number : u.rows.length ≤ a.count 0
  content : ((a.map u.read).flatten ++ u.rows.flatten).Perm ys

variable {v : Vector ℕ n} {a a' : List ℕ} {start finish : α → ℕ}
    {u : Program α} {x : α} {ys : List α} {p e : ℕ}

theorem realized_blank (start finish : α → ℕ) (v : Vector ℕ n) (a : List ℕ) :
    Realized start finish v a [] (blank n) := by
  have empty (j : ℕ) : (blank n : Program α).read j = [] := by
    simp only [blank,Program.read,Array.getElem?_replicate]
    split <;> first | rfl | split <;> rfl
  refine ⟨Array.size_replicate,fun j _ => ?_,(fun _ m => nomatch m),Nat.zero_le _,?_⟩
  · simp [empty,Ready,Scheduling.Feasible]
  · have eq : a.map (blank n : Program α).read = List.replicate a.length [] := by
      rw [show (blank n : Program α).read = fun _ => [] from funext empty,List.map_const']
    rw [eq,List.flatten_replicate_nil]
    exact .refl _

theorem Realized.perm (h : Realized start finish v a ys u) (s : a.Perm a') :
    Realized start finish v a' ys u :=
  ⟨h.size,fun _ m => h.pending _ (s.mem_iff.mpr m),h.done,
    h.number.trans_eq (s.count_eq _),((s.symm.map u.read).flatten.append_right _).trans h.content⟩

theorem prepend (ready : Ready start finish (finish x,ys))
    (le : p ≤ start x) (pos : start x < finish x) :
    Ready start finish (p,x::ys) := by
  refine ⟨List.pairwise_cons.mpr ⟨ready.2,ready.1⟩,fun y m => ?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact le
  · exact le.trans (pos.le.trans (ready.2 _ m))

theorem Realized.link (h : Realized start finish v (e::a) ys u) (new : e ≠ 0)
    (dest : release v e = finish x) (le : release v p ≤ start x)
    (pos : start x < finish x) (bound : p ≤ n) (single : p ≠ 0 → p ∉ a) :
    Realized start finish v (p::a) (x::ys) (u.link p e x) := by
  have ready := h.pending e (.head _)
  rw [dest] at ready
  have next := prepend ready le pos
  have count := h.number
  rw [List.count_cons_of_ne new] at count
  have jobs := h.content
  rw [List.map_cons,List.flatten_cons] at jobs
  rw [Program.link]
  dsimp only
  split
  next z =>
    subst p
    refine ⟨h.size,fun j m => ?_,fun r m => ?_,?_,?_⟩
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨List.Pairwise.nil,fun _ h => nomatch h⟩
      · exact h.pending j (.tail _ m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact next.1
      · exact h.done _ m
    · simp only [List.count_cons_self,List.length_cons]; exact Nat.succ_le_succ count
    · change ([] :: a.map u.read).flatten ++ ((x::u.read e)::u.rows).flatten |>.Perm (x::ys)
      rw [List.flatten_cons,List.nil_append,List.flatten_cons,← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans (jobs.cons x)
  next nz =>
    let w : Program α := ⟨u.rows,u.tails.setIfInBounds p (x::u.read e)⟩
    have here : w.read p = x::u.read e := by
      have small : p < u.tails.size := by rw [h.size]; omega
      simp [w,Program.read,nz,small]
    have elsewhere (j : ℕ) (m : j ∈ a) : w.read j = u.read j := by
      have diff : p ≠ j := by rintro rfl; exact single nz m
      simp [w,Program.read,diff]
    change Realized _ _ _ _ _ w
    refine ⟨Array.size_setIfInBounds.trans h.size,fun j m => ?_,h.done,?_,?_⟩
    · rcases List.mem_cons.mp m with rfl|m
      · rw [here]
        exact next
      · rw [elsewhere _ m]
        exact h.pending _ (.tail _ m)
    · rw [List.count_cons_of_ne nz]
      exact count
    · rw [List.map_cons,here,List.map_congr_left elsewhere,List.flatten_cons]
      exact jobs.cons x

theorem Realized.output {k : ℕ} (h : Realized start finish v (List.replicate k 0) ys u) :
    Rooms.Valid start finish ys u.rows ∧ u.rows.length ≤ k := by
  have p := h.content
  rw [List.map_replicate,show u.read 0 = [] by rfl,List.flatten_replicate_nil,List.nil_append] at p
  exact ⟨⟨p,h.done⟩,by simpa using h.number⟩

end AlgorithmAnalysis.Machines
