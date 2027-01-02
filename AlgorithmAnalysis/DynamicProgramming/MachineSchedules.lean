module
public import AlgorithmAnalysis.DynamicProgramming.MachineAvailability

/-!
# Machine schedules with initial release times

A row records when a machine becomes available and its remaining bookings.
Permutations retain multiplicities when identical jobs occur. If the
earliest-finishing remaining job is scheduled, positive duration forces it
to be first on its machine.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines
open List
variable {α : Type} (start finish : α → ℕ)

abbrev Row (α : Type) := ℕ × List α

def Ready (r : Row α) :=
  Scheduling.Feasible start finish r.2 ∧ ∀ y ∈ r.2, r.1 ≤ start y

def Booked (slots : List ℕ) (jobs : List α) :=
  ∃ rows : List (Row α), (rows.map Prod.fst).Perm slots ∧
    (rows.map Prod.snd).flatten.Perm jobs ∧ ∀ r ∈ rows, Ready start finish r

def Fits (k : ℕ) (jobs : List α) :=
  ∃ rooms, Rooms.Valid start finish jobs rooms ∧ rooms.length ≤ k

variable {start finish} {a : List ℕ} {xs ys : List α} {x : α} {k : ℕ}

theorem booked_empty (start finish : α → ℕ) (a : List ℕ) : Booked start finish a [] := by
  refine ⟨a.map (fun t => (t,[])),?_,?_,?_⟩
  · simp [Function.comp_def]
  · simp
  · simp [Ready,Scheduling.Feasible]

theorem initial_iff : Booked start finish (replicate k 0) ys ↔ Fits start finish k ys := by
  constructor
  · rintro ⟨rows,size,jobs,ok⟩
    refine ⟨rows.map Prod.snd,⟨jobs,?_⟩,?_⟩
    · intro l m
      obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
      exact (ok r h).1
    · have e := size.length_eq
      simpa using e.le
  · rintro ⟨rooms,⟨jobs,ok⟩,le⟩
    let all := rooms ++ List.replicate (k-rooms.length) []
    have len : all.length = k := by simp only [all,List.length_append,List.length_replicate]; omega
    refine ⟨all.map (fun l => (0,l)),?_,?_,?_⟩
    · simpa only [List.map_map,Function.comp_def,List.map_const',len] using
        (List.Perm.refl (replicate k 0))
    · simpa [all] using jobs
    · intro r m
      obtain ⟨l,h,rfl⟩ := List.mem_map.mp m
      refine ⟨?_,fun _ _ => Nat.zero_le _⟩
      rcases List.mem_append.mp h with m|m
      · exact ok l m
      · rw [(List.mem_replicate.mp m).2]
        exact List.Pairwise.nil

private theorem extract {rows : List (Row α)} {r : Row α} (m : r ∈ rows) :
    ∃ rs, rows.Perm (r::rs) := by
  obtain ⟨l,u,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,List.perm_middle⟩

theorem Booked.take {p : ℕ} (t : p ∈ a) (ready : p ≤ start x) (proper : start x < finish x)
    (v : Booked start finish (finish x :: a.erase p) ys) :
    Booked start finish a (x::ys) := by
  obtain ⟨rows,releases,jobs,ok⟩ := v
  obtain ⟨⟨u,l⟩,m,e⟩ := List.mem_map.mp (releases.mem_iff.mpr (.head _))
  change u = finish x at e
  subst u
  obtain ⟨rs,perm⟩ := extract m
  have slots := (perm.map Prod.fst).symm.trans releases
  have tail := (perm.map Prod.snd).symm.flatten.trans jobs
  refine ⟨(p,x::l)::rs,?_,?_,?_⟩
  · exact (slots.cons_inv.cons p).trans (List.perm_cons_erase t).symm
  · exact tail.cons x
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · obtain ⟨compat,release⟩ := ok _ m
      refine ⟨List.pairwise_cons.mpr ⟨release,compat⟩,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ready
      · exact ready.trans (proper.le.trans (release _ hy))
    · exact ok _ (perm.mem_iff.mpr (.tail _ hr))

private theorem skip_job (miss : x ∉ ys) (sub : ys <+~ x::xs) : ys <+~ xs := by
  classical
  rw [List.subperm_iff_count] at sub ⊢
  intro z
  by_cases e : x = z
  · subst z
    rw [List.count_eq_zero_of_not_mem miss]
    exact Nat.zero_le _
  · simpa [List.count_cons,e] using sub z

theorem Booked.step (v : Booked start finish a ys) (sub : ys <+~ x::xs)
    (pos : start x < finish x) (first : ∀ y ∈ xs, finish x ≤ finish y) :
    ∃ a' zs d, Move (start x) (finish x) a a' d ∧
      Booked start finish a' zs ∧ zs <+~ xs ∧ ys.length = zs.length + d := by
  by_cases m : x ∈ ys
  · obtain ⟨rows,releases,jobs,ok⟩ := v
    obtain ⟨l,ml,h⟩ := List.mem_flatten.mp (jobs.mem_iff.mpr m)
    obtain ⟨⟨p,col⟩,mem,e⟩ := List.mem_map.mp ml
    change col = l at e
    subst col
    obtain ⟨rs,perm⟩ := extract mem
    have slots := (perm.map Prod.fst).symm.trans releases
    have all := (perm.map Prod.snd).symm.flatten.trans jobs
    obtain ⟨compat,ready⟩ := ok _ mem
    have head : ∃ rest, l = x::rest := by
      cases l with
      | nil => cases h
      | cons y l =>
        rcases List.mem_cons.mp h with rfl|hx
        · exact ⟨l,rfl⟩
        have before := (List.pairwise_cons.mp compat).1 x hx
        have occurs : y ∈ ys := jobs.mem_iff.mp (List.mem_flatten.mpr ⟨_,ml,.head _⟩)
        have after : finish x ≤ finish y := by
          rcases List.mem_cons.mp (sub.subset occurs) with rfl|hy
          · exact le_rfl
          · exact first _ hy
        exact (pos.not_ge (after.trans before)).elim
    obtain ⟨rest,rfl⟩ := head
    have avail : p ∈ a := slots.mem_iff.mp (.head _)
    let zs := rest ++ (rs.map Prod.snd).flatten
    have reorder : (x::zs).Perm ys := all
    refine ⟨_,zs,1,.use p avail (ready x (.head _)),?_,
      (List.subperm_cons x).mp (reorder.subperm.trans sub),reorder.length_eq.symm⟩
    refine ⟨(finish x,rest)::rs,?_,.refl _,?_⟩
    · exact ((slots.trans (List.perm_cons_erase avail)).cons_inv).cons _
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · have pair := List.pairwise_cons.mp compat
        exact ⟨pair.2,pair.1⟩
      · exact ok _ (perm.mem_iff.mpr (.tail _ hr))
  · exact ⟨a,ys,0,.pass,v,skip_job m sub,rfl⟩

end AlgorithmAnalysis.Machines
