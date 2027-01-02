module
public import AlgorithmAnalysis.DynamicProgramming.MachineSchedules

/-!
# Maximum throughput on identical machines

Read jobs in nondecreasing finish order and take the latest compatible
release. A competitor may skip a job or put it on any compatible machine.
The score comparison survives each choice, so the final job count dominates
every feasible assignment, including assignments with idle machines.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines
open List
variable {α : Type} (start finish : α → ℕ)

inductive Plan : List ℕ → List α → List α → Prop
  | nil {a} : Plan a [] []
  | pass {x a xs ys} (blocked : ∀ p ∈ a, start x < p)
      (tail : Plan a xs ys) : Plan a (x::xs) ys
  | use {x p a xs ys} (mem : p ∈ a) (ready : p ≤ start x)
      (best : ∀ q ∈ a, q ≤ start x → q ≤ p)
      (tail : Plan (finish x :: a.erase p) xs ys) :
      Plan a (x::xs) (x::ys)

structure Optimal (k : ℕ) (xs ys : List α) : Prop where
  sub : ys <+~ xs
  fits : Fits start finish k ys
  best : ∀ zs, zs <+~ xs → Fits start finish k zs → zs.length ≤ ys.length

variable {start finish} {a a' c : List ℕ} {xs ys zs : List α} {g b k : ℕ}

theorem Plan.perm (p : Plan start finish a xs ys) (e : a.Perm a') :
    Plan start finish a' xs ys := by
  induction p generalizing a' with
  | nil => exact .nil
  | pass blocked _ ih =>
    exact .pass (fun y h => blocked _ (e.mem_iff.mpr h)) (ih e)
  | use m ready best _ ih =>
    exact .use (e.mem_iff.mp m) ready (fun y h => best _ (e.mem_iff.mpr h))
      (ih ((e.erase _).cons _))

theorem Plan.feasible (p : Plan start finish a xs ys)
    (pos : ∀ x ∈ xs, start x < finish x) :
    ys.Sublist xs ∧ Booked start finish a ys := by
  induction p with
  | nil => exact ⟨.slnil,booked_empty _ _ _⟩
  | pass _ _ ih =>
    obtain ⟨s,b⟩ := ih (fun y m => pos y (.tail _ m))
    exact ⟨s.cons _,b⟩
  | use m ready _ _ ih =>
    obtain ⟨s,b⟩ := ih (fun y m => pos y (.tail _ m))
    exact ⟨s.cons_cons _,Booked.take m ready (pos _ (.head _)) b⟩

theorem Plan.upper (p : Plan start finish a xs ys)
    (pos : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise (fun x y => finish x ≤ finish y))
    (early : ∀ t ∈ a, ∀ x ∈ xs, t ≤ finish x)
    (h : Leads g a b c) (v : Booked start finish c zs) (sub : zs <+~ xs) :
    b + zs.length ≤ g + ys.length := by
  induction p generalizing g b c zs with
  | nil =>
    have := sub.length_le
    rw [List.length_nil] at this ⊢
    have := h.count
    omega
  | @pass x a xs ys blocked _ ih =>
    obtain ⟨positive,good⟩ := List.forall_mem_cons.mp pos
    obtain ⟨head,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨c',us,d,move,booked,s,len⟩ := v.step sub positive head
    have next := h.step (fun t mt => early t mt _ (.head _)) (.pass blocked) move
    have bound := ih good sorted (fun t mt y hy => early t mt _ (.tail _ hy)) next booked s
    omega
  | @use x r a xs ys m ready best _ ih =>
    obtain ⟨positive,good⟩ := List.forall_mem_cons.mp pos
    obtain ⟨head,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨c',us,d,move,booked,s,len⟩ := v.step sub positive head
    have chosen : Latest (start x) (finish x) a (finish x :: a.erase r) 1 :=
      .use r m ready best
    have old : ∀ t ∈ a, t ≤ finish x := fun t mt => early t mt _ (.head _)
    have next := h.step old chosen move
    have bound := ih good sorted (fun t mt y hy =>
      (chosen.move.early old t mt).trans (head y hy)) next booked s
    rw [List.length_cons]
    omega

theorem Plan.optimal (p : Plan start finish (replicate k 0) xs ys)
    (pos : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise (fun x y => finish x ≤ finish y)) :
    Optimal start finish k xs ys := by
  obtain ⟨sub,valid⟩ := p.feasible pos
  refine ⟨sub.subperm,initial_iff.mp valid,fun zs incl other => ?_⟩
  have h : Leads 0 (replicate k 0) 0 (replicate k 0) := ⟨le_rfl,rfl,fun _ => le_rfl⟩
  exact Nat.le_of_add_le_add_left (p.upper pos order (fun t mt _ _ => by
    rw [(List.mem_replicate.mp mt).2]
    exact Nat.zero_le _) h (initial_iff.mpr other) incl)

theorem Optimal.perm {ws : List α} (v : Optimal start finish k xs ys) (p : xs.Perm ws) :
    Optimal start finish k ws ys :=
  ⟨v.sub.trans p.subperm,v.fits,fun zs incl => v.best zs (incl.trans p.symm.subperm)⟩

end AlgorithmAnalysis.Machines
