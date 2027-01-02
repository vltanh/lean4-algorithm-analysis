module
public import AlgorithmAnalysis.DynamicProgramming.MaskTable
public import AlgorithmAnalysis.Sequences.Capacity
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Packing a minimum number of elevator rides

Passenger identities are distinct even when weights tie. A candidate
is an order together with the ride count and the load of the ride
still open. The least pair in lexicographic order dominates every
other way to pack the same passengers.
-/
@[expose] public section
namespace AlgorithmAnalysis.Elevator
open MaskTable Minimize Capacity
variable {n : ℕ}

structure Plan (n : ℕ) where
  order : List (Fin n)
  rides : ℕ
  load : ℕ
  deriving Repr

def score (p : Plan n) := toLex (p.rides,p.load)
def empty (n : ℕ) : Plan n := ⟨[],0,0⟩

variable (cap : ℕ) (weight : Fin n → ℕ)

def Fits (s : Mask n) (p : Plan n) :=
  p.order ∈ orders s ∧ Packs cap (p.order.map weight) p.rides p.load

def board (x : Fin n) (p : Plan n) : Plan n :=
  let z := put cap (weight x) p.rides p.load
  ⟨x::p.order,z.1,z.2⟩

def tryNext (prev : Fin n → Option (Plan n)) (x : Fin n) :=
  if weight x ≤ cap then (prev x).map (board cap weight x) else none

def row : Rule Trial n (Option (Plan n)) := fun s prev =>
  if s = ∅ then .pure (some (empty n)) else
    run score (tryNext cap weight prev) (elems s)

def solve := MaskTable.solve none (row cap weight)

theorem board_fits {s : Mask n} {x : Fin n} {p : Plan n} (mem : x ∈ s)
    (fits : Fits cap weight (s.erase x) p) (small : weight x ≤ cap) :
    Fits cap weight s (board cap weight x p) := by
  refine ⟨cons_order.mpr ⟨mem,fits.1⟩,?_⟩
  simp only [board,put,List.map_cons]
  split
  next h => exact .join fits.2 h.1 h.2
  next => exact .new fits.2 small

theorem row_spec (s : Mask n) (prev : Fin n → Option (Plan n))
    (ih : ∀ x ∈ s, Optimal score (Fits cap weight (s.erase x)) (prev x)) :
    Optimal score (Fits cap weight s) (row cap weight s prev).value ∧
    (row cap weight s prev).cost = 1*s.card := by
  by_cases noneLeft : s = ∅
  · subst s
    rw [row,ite_eq_left rfl]
    refine ⟨⟨fun p e => ?_,fun p h => ?_⟩,by simp [Measured.pure]⟩
    · cases e
      exact ⟨by simp [empty],.empty⟩
    · refine ⟨empty n,rfl,?_⟩
      rw [score,score,Prod.Lex.toLex_le_toLex]
      simp [empty]
      omega
  rw [row,ite_eq_right noneLeft]
  obtain ⟨price,opt⟩ := run_spec score (tryNext cap weight prev) (elems s)
  refine ⟨opt.transfer ?_ ?_,by simpa using price⟩
  · rintro q ⟨x,m,h⟩
    have mem := mem_elems.mp m
    rw [tryNext] at h
    split at h
    next fit =>
      obtain ⟨p,e,rfl⟩ := Option.map_eq_some_iff.mp h
      exact board_fits _ _ mem ((ih x mem).sound _ e) fit
    next => contradiction
  · rintro ⟨(_ | ⟨x,xs⟩),b,l⟩ ⟨mem,fit⟩
    · simp [mem_orders] at mem
      exact False.elim (noneLeft mem.symm)
    obtain ⟨hx,rest⟩ := cons_order.mp mem
    have avail (b l : ℕ) (fits : Packs cap (xs.map weight) b l) :
        ∃ q, prev x = some q ∧ (q.rides < b ∨ q.rides = b ∧ q.load ≤ l) := by
      obtain ⟨q,e,le⟩ := (ih x hx).least ⟨xs,b,l⟩ ⟨rest,fits⟩
      exact ⟨q,e,Prod.Lex.toLex_le_toLex.mp le⟩
    simp only [List.map_cons] at fit
    cases fit with
    | new other small =>
      obtain ⟨q,e,le⟩ := avail _ _ other
      refine ⟨board cap weight x q,⟨x,mem_elems.mpr hx,by simp [tryNext,small,e]⟩,?_⟩
      rw [score,score,Prod.Lex.toLex_le_toLex]
      simp only [board,put]
      split <;> omega
    | join other live small =>
      obtain ⟨q,e,le⟩ := avail _ _ other
      have fits : weight x ≤ cap := by omega
      refine ⟨board cap weight x q,⟨x,mem_elems.mpr hx,by simp [tryNext,fits,e]⟩,?_⟩
      rw [score,score,Prod.Lex.toLex_le_toLex]
      simp only [board,put]
      split <;> omega

theorem solve_spec :
    Optimal score (Fits cap weight Finset.univ) (solve cap weight).value ∧
      (solve cap weight).cost = n*2^(n-1) := by
  simpa only [solve,one_mul] using MaskTable.solve_spec none (row cap weight) 1
    (fun s => Optimal score (Fits cap weight s)) (row_spec cap weight)


def load (group : List (Fin n)) := (group.map weight).sum

def Packing (groups : List (List (Fin n))) :=
  groups.flatten.Perm (List.finRange n) ∧ ∀ g ∈ groups, load weight g ≤ cap

theorem pack_groups {xs : List (Fin n)} {b l : ℕ} (fit : Packs cap (xs.map weight) b l) :
    ∃ groups : List (List (Fin n)), groups.flatten = xs ∧ groups.length = b ∧
      (∀ g ∈ groups, load weight g ≤ cap) ∧ load weight (groups.head?.getD []) = l := by
  induction xs generalizing b l with
  | nil =>
    cases fit
    exact ⟨[],rfl,rfl,by simp,rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at fit
    cases fit with
    | new prev small =>
      obtain ⟨groups,rfl,rfl,ok,_⟩ := ih prev
      refine ⟨[x]::groups,rfl,rfl,?_,by simp [load]⟩
      intro g m
      rcases List.mem_cons.mp m with rfl | m
      · simpa [load] using small
      · exact ok g m
    | join prev live fits =>
      obtain ⟨(_ | ⟨g,gs⟩),rfl,rfl,ok,rfl⟩ := ih prev
      · simp at live
      refine ⟨(x::g)::gs,rfl,rfl,?_,rfl⟩
      intro u m
      rcases List.mem_cons.mp m with rfl | m
      · exact fits
      · exact ok u (List.mem_cons_of_mem _ m)

theorem pack_block {xs : List (Fin n)} {b l : ℕ} (tail : Packs cap (xs.map weight) b l)
    {g : List (Fin n)} (live : g ≠ []) (fits : load weight g ≤ cap) :
    Packs cap ((g ++ xs).map weight) (b+1) (load weight g) := by
  induction g with
  | nil => contradiction
  | cons x g ih =>
    change weight x + load weight g ≤ cap at fits
    rcases g with _ | ⟨y,ys⟩
    · simpa [load] using Packs.new tail (show weight x ≤ cap from by omega)
    · exact .join (ih (by simp) (by omega)) (by omega) fits

theorem groups_pack {groups : List (List (Fin n))}
    (ok : ∀ g ∈ groups, load weight g ≤ cap) :
    ∃ b l, Packs cap (groups.flatten.map weight) b l ∧ b ≤ groups.length := by
  induction groups with
  | nil => exact ⟨0,0,.empty,le_rfl⟩
  | cons g gs ih =>
    obtain ⟨b,l,tail,le⟩ := ih (fun u m => ok _ (List.mem_cons_of_mem g m))
    by_cases emptyGroup : g = []
    · subst g
      exact ⟨_,_,tail,Nat.le_succ_of_le le⟩
    · exact ⟨_,_,pack_block _ _ tail emptyGroup (ok _ List.mem_cons_self),Nat.succ_le_succ le⟩

theorem minimum {p : Plan n} (chosen : (solve cap weight).value = some p) :
    (∃ groups, Packing cap weight groups ∧ groups.length = p.rides ∧ groups.flatten = p.order) ∧
      ∀ groups, Packing cap weight groups → p.rides ≤ groups.length := by
  have best := (solve_spec cap weight).1
  obtain ⟨order,fit⟩ := best.sound _ chosen
  obtain ⟨groups,eq,len,valid,_⟩ := pack_groups _ _ fit
  refine ⟨⟨groups,⟨by rw [eq]; exact all_orders.mp order,valid⟩,len,eq⟩,?_⟩
  rintro gs ⟨perm,ok⟩
  obtain ⟨b,l,other,le⟩ := groups_pack _ _ ok
  have h := best.le chosen (y:=⟨gs.flatten,b,l⟩) ⟨all_orders.mpr perm,other⟩
  rw [score,score,Prod.Lex.toLex_le_toLex] at h
  simp only at h
  omega

theorem impossible :
    (solve cap weight).value = none ↔ ¬ ∃ groups, Packing cap weight groups := by
  rw [(solve_spec cap weight).1.none_iff]
  apply not_congr
  constructor
  · rintro ⟨p,order,fit⟩
    obtain ⟨groups,eq,_,valid,_⟩ := pack_groups _ _ fit
    exact ⟨groups,by rw [eq]; exact all_orders.mp order,valid⟩
  · rintro ⟨gs,order,ok⟩
    obtain ⟨b,l,other,_⟩ := groups_pack _ _ ok
    exact ⟨⟨gs.flatten,b,l⟩,all_orders.mpr order,other⟩

end AlgorithmAnalysis.Elevator
