module
public import AlgorithmAnalysis.DynamicProgramming.MachineRows
public import AlgorithmAnalysis.Core.Joint

/-!
# Selecting and linking the latest compatible machine

A binary search bounds the eligible finish keys. Fenwick descent removes
the last available key in this range. A successful booking inserts the
job's own key, which will identify its successors on the return pass.
-/

@[expose] public section
namespace AlgorithmAnalysis.Machines
open Fenwick LiveRanks
variable {α : Type} {n : ℕ} {v : Vector ℕ n}

inductive Event | compare | cell | addition | link
  deriving DecidableEq, Repr

def scan (start : α → ℕ) (v : Vector ℕ n) (i : ℕ) (tree : Tree) :
    List α → Joint Event (Program α)
  | [] => .pure (blank n)
  | x::xs =>
    (Joint.atEvent .compare (Boundary.upper v (start x))).bind fun bid =>
    (Joint.atEvent .cell (sell (n+1) tree bid)).bind fun sale =>
    match sale.1 with
    | none => scan start v (i+1) sale.2 xs
    | some p =>
      (Joint.atEvent .cell (Fenwick.add sale.2 (i+1) 1)).bind fun next =>
      (scan start v (i+1) next xs).bind fun u =>
      Joint.tick .link (u.link p (i+1) x)

theorem erase_map {a : List ℕ} {p : ℕ} (m : p ∈ a) (r : ℕ → ℕ) :
    ((a.erase p).map r).Perm ((a.map r).erase (r p)) := by
  have q := List.perm_cons_erase (List.mem_map_of_mem (f := r) m)
  exact (((List.perm_cons_erase m).map r).symm.trans q).cons_inv

theorem scan_spec (start finish : α → ℕ) (mono : Monotone v.get)
    {xs : List α} {i : ℕ} {tree : Tree} {a : List ℕ} (pos : ∀ x ∈ xs, start x < finish x)
    (align : Aligned finish v i xs) (rank : Holds tree (n+1) a) (slots : Slots i a) :
    let z := scan start v i tree xs
    (∃ ys, Plan start finish (a.map (release v)) xs ys ∧ Realized start finish v a ys z.value ∧
      z.cost .link = ys.length) ∧
    z.cost .compare ≤ xs.length * Nat.clog 2 (n+1) ∧
    z.cost .cell ≤ xs.length * (4 * bits (n+1)) ∧ z.cost .addition = 0 := by
  induction xs generalizing i tree a with
  | nil =>
    exact ⟨⟨[],.nil,realized_blank _ _ _ _,rfl⟩,Nat.zero_le _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    obtain ⟨lit,rest⟩ := List.forall_mem_cons.mp pos
    obtain ⟨lt,dest,tail⟩ := align.step
    let ask := Boundary.upper v (start x)
    let sale := sell (n+1) tree ask.value
    have compare : ask.cost ≤ Nat.clog 2 (n+1) := (Boundary.upper_spec v mono _).1
    have charge : sale.cost ≤ 3*bits (n+1) := by
      have pop := pop_le_bits (min_le_left (n+1) (ask.value+1))
      have c := (rank.sell_spec ask.value).1
      unfold sale
      omega
    have spec : Sale (n+1) a ask.value sale.value := (rank.sell_spec ask.value).2
    have allowed (p : ℕ) (m : p ∈ a) : p ≤ ask.value ↔ release v p ≤ start x :=
      cutoff mono _ (Nat.le_of_lt_succ (rank.bounded _ m))
    rw [scan]
    simp only [Joint.bind,Joint.atEvent]
    cases e : sale.value.1 with
    | none =>
      rw [Sale,e] at spec
      obtain ⟨miss,ok⟩ := spec
      have blocked : ∀ t ∈ a.map (release v), start x < t := by
        intro t mt
        obtain ⟨p,m,rfl⟩ := List.mem_map.mp mt
        exact lt_of_not_ge (fun le => (miss p m).not_ge ((allowed p m).mpr le))
      obtain ⟨⟨ys,plan,shape,link⟩,search,cells,adds⟩ := ih rest tail ok slots.pass
      unfold sale ask at *
      simp only [Pi.add_apply,Pi.single_apply,reduceCtorEq,↓reduceIte,Nat.zero_add,
        List.length_cons,Nat.succ_mul xs.length]
      exact ⟨⟨ys,.pass blocked plan,shape,link⟩,by omega,by omega,adds⟩
    | some p =>
      rw [Sale,e] at spec
      obtain ⟨m,le,top,ok⟩ := spec
      have ready := (allowed _ m).mp le
      have best : ∀ t ∈ a.map (release v), t ≤ start x → t ≤ release v p := by
        intro t mt h
        obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mt
        exact release_mono mono (top _ mq ((allowed q mq).mpr h))
          (Nat.le_of_lt_succ (rank.bounded _ m))
      obtain ⟨live,update⟩ := ok.insert (show i+1 < n+1 by omega)
      obtain ⟨⟨ys,plan,shape,link⟩,search,cells,adds⟩ := ih rest tail live (slots.advance m)
      have real := (shape.link (Nat.succ_ne_zero _) dest ready lit
        (Nat.le_of_lt_succ (rank.bounded _ m)) (slots.unique m)).perm
        (List.perm_cons_erase m).symm
      rw [List.map_cons,dest] at plan
      have chosen := Plan.use (List.mem_map_of_mem m) ready best
        (plan.perm ((erase_map m (release v)).cons _))
      unfold sale ask at *
      simp only [Joint.tick,Joint.atEvent,Measured.tick,Pi.add_apply,Pi.single_apply,
        reduceCtorEq,↓reduceIte,Nat.add_zero,Nat.zero_add,List.length_cons,Nat.succ_mul xs.length]
      exact ⟨⟨x::ys,chosen,real,by rw [link]; rfl⟩,by omega,by omega,adds⟩

end AlgorithmAnalysis.Machines
