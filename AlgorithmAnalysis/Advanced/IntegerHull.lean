module
public import AlgorithmAnalysis.Advanced.Minkowski
public import AlgorithmAnalysis.Sequences.Ordering
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Convex hulls of integer sites

Sort the sites lexicographically and scan them from right to left.
Each new site removes duplicate or clockwise turns from the front of
the stack. Its length pays for the work of these removals. The
reflected reverse order supplies the upper chain.
-/

@[expose] public section
namespace AlgorithmAnalysis.ConvexChains
open Taxicab Measured
variable {a b c d e x : Point} {xs ys zs : List Point} {α β : ℝ}

inductive HullStep | compare | inspect

def sorted (xs : List Point) :=
  ((Ordering.mergeSort (xs.map toLex)).reprice HullStep 1).map (List.map ofLex)

def Ascending (xs : List Point) := xs.Pairwise fun a b => toLex a ≤ toLex b

theorem sorted_spec (xs : List Point) :
    (sorted xs).cost ≤ xs.length * Nat.clog 2 xs.length ∧
    (sorted xs).value.Perm xs ∧ Ascending (sorted xs).value := by
  obtain ⟨cost, perm, order⟩ := Ordering.mergeSort_spec (xs.map toLex)
  refine ⟨by simpa [sorted,Measured.map,reprice] using cost, ?_, ?_⟩
  · simpa [sorted,Measured.map,reprice,Function.comp_def] using perm.map ofLex
  · simpa [Ascending,sorted,Measured.map,reprice,List.pairwise_map] using order

theorem forward_iff : Forward (b-a) ↔ toLex a < toLex b := by
  simp [Forward,Prod.Lex.toLex_lt_toLex]; omega

theorem forward_of_ne (le : toLex a ≤ toLex b) (ne : a ≠ b) : Forward (b-a) :=
  forward_iff.mpr (lt_of_le_of_ne le (fun eq => ne (toLex.injective eq)))

theorem reflex_turn (down : β ≤ 0) (hd : Forward d) (he : Forward e)
    (turn : det d e < 0) (rise : 0 < score α β d) : 0 ≤ score α β e := by
  have dx : 0 < d.1 := by
    rcases hd with hx|⟨hx,hy⟩
    · exact hx
    rw [score,hx,Int.cast_zero,mul_zero,zero_add] at rise
    exact False.elim (rise.not_ge
      (mul_nonpos_of_nonpos_of_nonneg down (Int.cast_nonneg hy.le)))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d.1 by exact_mod_cast dx)
  rw [edge_identity,mul_zero]
  exact add_nonneg (mul_nonneg (Int.cast_nonneg he.nonneg) rise.le)
    (mul_nonneg_of_nonpos_of_nonpos down (by exact_mod_cast turn.le))

theorem discard (down : β ≤ 0) (left : Forward (b-a)) (right : Forward (c-b))
    (turn : det (b-a) (c-b) < 0) (α : ℝ) :
    score α β b ≤ score α β a ∨ score α β b ≤ score α β c := by
  rcases le_or_gt (score α β b) (score α β a) with le|lt
  · exact Or.inl le
  · exact Or.inr (sub_nonneg.mp (by
      simpa only [score_sub] using reflex_turn down left right turn
        (show 0 < score α β (b-a) by rw [score_sub]; exact sub_pos.mpr lt)))

def prune (a : Point) : Point → List Point → Measured HullStep (List Point)
  | b,[] => tick HullStep (if a = b then [] else [b])
  | b,c::cs =>
    if a = b then tick HullStep (c::cs)
    else if det (b-a) (c-b) < 0 then (tick HullStep ()).bind fun _ => prune a c cs
    else tick HullStep (b::c::cs)

def stack : Point → List Point → Measured HullStep (List Point)
  | _,[] => .pure []
  | a,b::bs => (stack b bs).bind fun tail => prune a b tail

structure Lower (a : Point) (xs ys : List Point) : Prop where
  chain : Chain a ys
  subset : ys ⊆ xs
  last : ys.getLastD a = xs.getLastD a
  support : ∀ {β}, β ≤ 0 → ∀ α, ∀ x ∈ a::xs, ∃ y ∈ a::ys, score α β x ≤ score α β y

theorem Lower.keep (chain : Chain a xs) : Lower a xs xs :=
  ⟨chain, List.Subset.refl _, rfl, fun _ _ _ m => ⟨_,m,le_rfl⟩⟩

theorem Lower.duplicate (chain : Chain a xs) : Lower a (a::xs) xs := by
  refine ⟨chain, List.subset_cons_of_subset _ (List.Subset.refl _), List.getLastD_cons.symm, ?_⟩
  intro β down α x m
  exact ⟨x,by simpa using m,le_rfl⟩

theorem prune_spec (le : toLex a ≤ toLex b) (ch : Chain b xs) :
    Lower a (b::xs) (prune a b xs).value := by
  induction xs generalizing b with
  | nil =>
    rw [prune, tick_value]
    split
    · subst b; exact Lower.duplicate ch
    next ne => exact Lower.keep ⟨forward_of_ne le ne,trivial,ch⟩
  | cons c cs ih =>
    rw [prune]
    split
    · subst b; exact Lower.duplicate ch
    next ne =>
      have step := forward_of_ne le ne
      split
      next turn =>
        have tail := ih (le.trans (forward_iff.mp ch.step).le) ch.tail
        refine ⟨tail.chain,List.subset_cons_of_subset _ tail.subset,?_,?_⟩
        · rw [List.getLastD_cons (a := a) (b := b),List.getLastD_cons]
          exact tail.last.trans List.getLastD_cons
        intro β down α x m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_, List.mem_cons_self, le_rfl⟩
        rcases List.mem_cons.mp m with rfl|m
        · rcases discard down step ch.step turn α with keep|skip
          · exact ⟨_,List.mem_cons_self,keep⟩
          obtain ⟨y,my,ly⟩ := tail.support down α c (by simp)
          exact ⟨y,my,skip.trans ly⟩
        exact tail.support down α _ (List.mem_cons_of_mem _ m)
      next turn => exact Lower.keep ⟨step,le_of_not_gt turn,ch⟩

theorem stack_spec (h : Ascending (a::xs)) : Lower a xs (stack a xs).value := by
  induction xs generalizing a with
  | nil => exact Lower.keep trivial
  | cons b bs ih =>
    obtain ⟨first,asc⟩ := List.pairwise_cons.mp h
    have tail := ih asc
    have head := prune_spec (first _ List.mem_cons_self) tail.chain
    refine ⟨head.chain, head.subset.trans ?_, ?_, ?_⟩
    · intro x m
      exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (fun k => tail.subset k))
    · rw [List.getLastD_cons]
      exact head.last.trans (List.getLastD_cons.trans tail.last)
    intro β down α x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,le_rfl⟩
    obtain ⟨y,my,ly⟩ := tail.support down α x m
    obtain ⟨z,mz,lz⟩ := head.support down α y (List.mem_cons_of_mem _ my)
    exact ⟨z,mz,ly.trans lz⟩

theorem prune_cost (a b : Point) (xs : List Point) :
    (prune a b xs).cost + (prune a b xs).value.length ≤ xs.length+2 ∧
    (prune a b xs).value.length ≤ xs.length+1 := by
  induction xs generalizing b with
  | nil => rw [prune]; split <;> simp
  | cons c cs ih =>
    specialize ih c
    rw [prune]
    split
    · simp; omega
    split
    · simp only [Measured.bind,tick_cost,List.length_cons]; constructor <;> omega
    · simp; omega

theorem stack_cost (a : Point) (xs : List Point) :
    (stack a xs).cost + (stack a xs).value.length ≤ 2*xs.length ∧
    (stack a xs).value.length ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [stack,Measured.pure]
  | cons b bs ih =>
    specialize ih b
    have := prune_cost a b (stack b bs).value
    simp only [stack,Measured.bind,List.length_cons]
    constructor <;> omega

def chainPath : List Point → Measured HullStep Path
  | [] => .pure ⟨0,[]⟩
  | a::xs => (stack a xs).map fun ys => ⟨a,ys⟩

theorem chainPath_cost (xs : List Point) :
    (chainPath xs).cost + (chainPath xs).value.rest.length ≤ 2*(xs.length-1) ∧
    (chainPath xs).value.rest.length ≤ xs.length-1 := by
  cases xs with
  | nil => simp [chainPath,Measured.pure]
  | cons a xs => simpa only [List.length_cons,Nat.add_sub_cancel,chainPath,Measured.map] using stack_cost a xs

theorem chainPath_spec (h : Ascending xs) (ne : xs ≠ []) :
    let p := (chainPath xs).value
    Chain p.first p.rest ∧ p.nodes ⊆ xs ∧ p.first = xs.headD 0 ∧ p.last = xs.getLastD 0 ∧
    ∀ {β}, β ≤ 0 → ∀ α, ∀ x ∈ xs, ∃ y ∈ p.nodes, score α β x ≤ score α β y := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have ok := stack_spec h
    refine ⟨ok.chain,?_,rfl,ok.last.trans List.getLastD_cons.symm,ok.support⟩
    intro x hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right fun m => ok.subset m)

def reflected (xs : List Point) := xs.reverse.map Neg.neg

theorem reflected_spec (h : Ascending xs) : Ascending (reflected xs) := by
  rw [Ascending,reflected,List.pairwise_map,List.pairwise_reverse]
  refine List.Pairwise.imp ?_ h
  intro a b le
  simp only [Prod.Lex.toLex_le_toLex,Prod.fst_neg,Prod.snd_neg] at *
  omega

theorem reflected_ends (xs : List Point) :
    (reflected xs).headD 0 = -xs.getLastD 0 ∧ (reflected xs).getLastD 0 = -xs.headD 0 := by
  simp [reflected,List.headD_eq_head?_getD]
  constructor
  · cases xs.getLast? <;> simp
  · cases xs.head? <;> simp

def assemble (xs : List Point) :=
  (chainPath xs).bind fun lo =>
    (chainPath (reflected xs)).map fun hi => (⟨lo,hi.mirror⟩ : Hull)

structure Prepared (xs : List Point) (p : Hull) : Prop where
  valid : Valid p
  subset : p.nodes ⊆ xs
  support : ∀ α β, ∀ x ∈ xs, ∃ y ∈ p.nodes, score α β x ≤ score α β y

theorem assemble_spec (h : Ascending xs) (ne : xs ≠ []) :
    Prepared xs (assemble xs).value := by
  obtain ⟨lo,lsub,lf,ll,ls⟩ := chainPath_spec h ne
  obtain ⟨hi,hsub,hf,hl,hs⟩ := chainPath_spec (reflected_spec h) (by simpa [reflected])
  obtain ⟨rf,rl⟩ := reflected_ends xs
  let l := (chainPath xs).value
  let r := (chainPath (reflected xs)).value
  change Prepared xs ⟨l,r.mirror⟩
  constructor
  · refine ⟨lo,?_,?_,?_⟩
    · simpa only [Path.mirror_mirror] using hi
    · change l.first = r.mirror.last
      simp only [l,r,Path.mirror_last,lf,hl,rl,neg_neg]
    · change -r.first = l.last
      simp only [l,r,hf,ll,rf,neg_neg]
  · intro x m
    rcases List.mem_append.mp m with m|m
    · exact lsub m
    change x ∈ r.mirror.nodes at m
    rw [Path.mirror_nodes] at m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have hy := hsub my
    rw [reflected] at hy
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hy
    simpa only [neg_neg,List.mem_reverse] using mz
  · intro α β x m
    rcases le_total β 0 with down|up
    · obtain ⟨y,my,le⟩ := ls down α x m
      exact ⟨y,List.mem_append_left _ my,le⟩
    obtain ⟨y,my,le⟩ := hs (neg_nonpos.mpr up) (-α) (-x)
      (List.mem_map_of_mem (List.mem_reverse.mpr m))
    exact ⟨-y,List.mem_append_right _ (List.mem_map_of_mem my),by simpa using le⟩

theorem assemble_cost (xs : List Point) :
    (assemble xs).cost + (assemble xs).value.edges ≤ 4*(xs.length-1) ∧
    (assemble xs).value.edges ≤ 2*(xs.length-1) := by
  have l := chainPath_cost xs
  have r := chainPath_cost (reflected xs)
  have len : (reflected xs).length = xs.length := by simp [reflected]
  rw [len] at r
  simp only [assemble,Measured.bind,Measured.map,Hull.edges,Path.mirror,List.length_map]
  constructor <;> omega

/-- A nonempty set of sites given by one distinguished site and the remaining list. -/
def prepare (a : Point) (xs : List Point) := (sorted (a::xs)).bind assemble

theorem prepare_spec (a : Point) (xs : List Point) : Prepared (a::xs) (prepare a xs).value := by
  obtain ⟨_,perm,asc⟩ := sorted_spec (a::xs)
  have ne : (sorted (a::xs)).value ≠ [] := by
    intro eq
    have := perm.length_eq
    simp [eq] at this
  have ok := assemble_spec asc ne
  exact ⟨ok.valid,fun _ m => perm.mem_iff.mp (ok.subset m),
    fun α β x m => ok.support α β x (perm.mem_iff.mpr m)⟩

theorem prepare_cost (a : Point) (xs : List Point) :
    let n := xs.length + 1
    (prepare a xs).cost + (prepare a xs).value.edges ≤ n * Nat.clog 2 n + 4*xs.length ∧
    (prepare a xs).value.edges ≤ 2*xs.length := by
  obtain ⟨bound,perm,_⟩ := sorted_spec (a::xs)
  have scan := assemble_cost (sorted (a::xs)).value
  rw [perm.length_eq,List.length_cons,Nat.add_sub_cancel] at scan
  rw [List.length_cons] at bound
  simp only [prepare,Measured.bind]
  constructor <;> omega

theorem Prepared.body_eq {p : Hull} (h : Prepared xs p) : body p.nodes = body xs := by
  apply Set.Subset.antisymm
  · apply convexHull_mono
    rintro _ ⟨x,m,rfl⟩
    exact ⟨x,h.subset m,rfl⟩
  · refine convexHull_min ?_ (convex_convexHull _ _)
    rintro _ ⟨x,m,rfl⟩
    exact in_body (fun α β => h.support α β x m)

theorem prepare_hull (a : Point) (xs : List Point) :
    body (prepare a xs).value.nodes = body (a::xs) := (prepare_spec _ _).body_eq

open scoped Pointwise

/-- Sort two nonempty lists and return the boundary chains of their Minkowski sum. -/
def sumSites (a : Point) (xs : List Point) (b : Point) (ys : List Point) :=
  (prepare a xs).bind fun p =>
    (prepare b ys).bind fun q => (minkowski p q).reprice HullStep 1

theorem sumSites_spec (a : Point) (xs : List Point) (b : Point) (ys : List Point) :
    Valid (sumSites a xs b ys).value ∧
    body (sumSites a xs b ys).value.nodes = body (a::xs) + body (b::ys) := by
  have p := prepare_spec a xs
  have q := prepare_spec b ys
  refine ⟨minkowski_valid p.valid q.valid,?_⟩
  simpa only [sumSites,Measured.bind,reprice,p.body_eq,q.body_eq]
    using minkowski_spec p.valid q.valid

theorem sumSites_cost (a : Point) (xs : List Point) (b : Point) (ys : List Point) :
    let m := xs.length+1
    let n := ys.length+1
    (sumSites a xs b ys).cost ≤ m * Nat.clog 2 m + n * Nat.clog 2 n + 4*(m+n-2) := by
  have p := (prepare_cost a xs).1
  have q := (prepare_cost b ys).1
  simp only [sumSites,Measured.bind,reprice,one_mul,(minkowski_cost _ _).1]
  omega

end AlgorithmAnalysis.ConvexChains
