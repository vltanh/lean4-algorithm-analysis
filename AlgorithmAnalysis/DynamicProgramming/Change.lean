module
public import AlgorithmAnalysis.DynamicProgramming.Cutting
public import Mathlib.Data.Set.Card

/-!
# Counting change with and without order

A payment uses positive denominations from the supplied list, with
unbounded multiplicity. The ordered table distinguishes all lists.
The combination table represents each multiset by its sorted list.
The enumerations specify the answers independently of the numeric tables.
-/

@[expose] public section
namespace AlgorithmAnalysis.Change
open Measured Cutting

def Fits (cs : List ℕ) (n : ℕ) := Cutting.Fits id cs n

theorem zero_iff {cs xs : List ℕ} : Fits cs 0 xs ↔ xs = [] := by
  cases xs with
  | nil => simp [Fits,Cutting.Fits]
  | cons x xs =>
    constructor
    · rintro ⟨ok,eq⟩
      have pos : 0 < x := (ok x List.mem_cons_self).2
      simp at eq
      omega
    · simp

theorem cons_iff {cs xs : List ℕ} {n d : ℕ} :
    Fits cs n (d :: xs) ↔ d ∈ cs ∧ (0 < d ∧ d ≤ n) ∧ Fits cs (n-d) xs := by
  constructor
  · rintro ⟨ok,eq⟩
    obtain ⟨mem,pos⟩ := ok d List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,id_eq] at eq
    exact ⟨mem,⟨pos,by omega⟩,fun x h => ok x (List.mem_cons_of_mem _ h),by omega⟩
  · rintro ⟨mem,⟨pos,le⟩,ok,eq⟩
    refine ⟨?_,?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|hx
      · exact ⟨mem,pos⟩
      exact ok x hx
    simp only [List.map_cons, List.sum_cons, id_eq, eq]
    omega

/-- Partition by the first coin. -/
def lists (cs : List ℕ) (n : ℕ) : List (List ℕ) :=
  if n = 0 then [[]] else
    cs.flatMap fun d =>
      if _h : 0 < d ∧ d ≤ n then (lists cs (n-d)).map (d :: ·) else []
termination_by n
decreasing_by omega

theorem mem_lists (cs xs : List ℕ) (n : ℕ) :
    xs ∈ lists cs n ↔ Fits cs n xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    rw [lists]
    split
    · next e => subst n; simp [zero_iff]
    · next hn =>
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨d,hd,mem⟩
        split at mem
        · next h =>
          obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp mem
          exact cons_iff.mpr ⟨hd,h,(ih _ (by omega) _).mp hy⟩
        contradiction
      · intro fits
        cases xs with
        | nil => simp [Fits,Cutting.Fits] at fits; omega
        | cons d xs =>
          obtain ⟨mem,p,ok⟩ := cons_iff.mp fits
          refine ⟨d,mem,?_⟩
          rw [dite_eq_left p]
          exact List.mem_map.mpr ⟨xs,(ih _ (by omega) _).mpr ok,rfl⟩

theorem lists_nodup {cs : List ℕ} (unique : cs.Nodup) (n : ℕ) : (lists cs n).Nodup := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [lists]
    split
    · simp
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro d _
      split
      · exact (List.nodup_map_iff (@List.cons_injective ℕ d)).mpr (ih _ (by omega))
      exact List.nodup_nil
    apply (List.nodup_iff_pairwise_ne.mp unique).imp
    intro x y ne
    apply List.disjoint_left.mpr
    intro zs hx hy
    dsimp only at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hy
    exact ne (List.cons.inj eq).1.symm

inductive Trial where | denomination

/-- One choice of a first coin at the current amount. -/
def choose {n : ℕ} (v : Vector ℕ n) (d : ℕ) : Measured Trial ℕ :=
  tick Trial (if h : 0 < d ∧ d ≤ n then v[n-d]'(by omega) else 0)

def next (cs : List ℕ) (n : ℕ) (v : Vector ℕ n) : Measured Trial ℕ :=
  if n = 0 then Measured.pure 1 else (batch (choose v) cs).map List.sum

theorem next_spec (cs : List ℕ) (n : ℕ) (v : Vector ℕ n)
    (ok : Entries (fun k x => x = (lists cs k).length) v) :
    (next cs n v).cost = (if n = 0 then 0 else cs.length) ∧
    (next cs n v).value = (lists cs n).length := by
  unfold next
  rw [lists]
  by_cases h : n = 0
  · simp [h,Measured.pure]
  obtain ⟨e,c⟩ := batch_exact (choose v) cs
  simp only [ite_eq_right h, Measured.map, e, c, List.length_flatMap]
  constructor
  · simp [choose]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [choose,tick_value]
  split
  · rw [List.length_map]
    apply ok
  rfl

def ordered (cs : List ℕ) (n : ℕ) :=
  (fill (next cs) (n+1)).map fun v => v[n]'(by omega)

theorem ordered_exact (cs : List ℕ) (n : ℕ) :
    (ordered cs n).cost = n * cs.length ∧ (ordered cs n).value = (lists cs n).length := by
  obtain ⟨c,h⟩ := fill_exact _ _ _ (next_spec cs) (n+1)
  refine ⟨?_,h n (by omega)⟩
  simp only [ordered, Measured.map, c, Finset.sum_range_succ']
  simp

theorem ordered_zero (cs : List ℕ) (n : ℕ) :
    (ordered cs n).value = 0 ↔ (Cutting.change cs n).value = none := by
  rw [(ordered_exact cs n).2, List.length_eq_zero_iff, Cutting.change, Cutting.no_fill_iff,
    List.eq_nil_iff_forall_not_mem]
  simp only [mem_lists, Fits, not_exists]

/-- Partition a sorted payment according to whether it uses the first denomination. -/
def bags (cs : List ℕ) (n : ℕ) : List (List ℕ) :=
  match cs with
  | [] => if n = 0 then [[]] else []
  | d :: ds => bags ds n ++
      if _h : 0 < d ∧ d ≤ n then (bags (d :: ds) (n-d)).map (d :: ·) else []
termination_by n + cs.length
decreasing_by all_goals simp only [List.length_cons]; omega

def Canonical (cs : List ℕ) (n : ℕ) (xs : List ℕ) :=
  Fits cs n xs ∧ xs.Pairwise (· ≤ ·)

private theorem canonical_cons {cs xs : List ℕ} {d n : ℕ} (lo : ∀ e ∈ cs, d < e) :
    Canonical (d :: cs) n xs ↔
      Canonical cs n xs ∨
      ((0 < d ∧ d ≤ n) ∧ ∃ ys, xs = d :: ys ∧ Canonical (d :: cs) (n-d) ys) := by
  constructor
  · rintro ⟨h,s⟩
    by_cases mem : d ∈ xs
    · right
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨m,p,t⟩ := cons_iff.mp h
        obtain ⟨l,r⟩ := List.pairwise_cons.mp s
        have eq : x = d := by
          rcases List.mem_cons.mp m with eq|hx
          · exact eq
          have := lo x hx
          rcases List.mem_cons.mp mem with eq|hd
          · exact eq.symm
          exact absurd (l d hd) (not_le.mpr this)
        subst x
        exact ⟨p,xs,rfl,t,r⟩
    left
    refine ⟨⟨?_,h.2⟩,s⟩
    intro a ha
    obtain ⟨m,p⟩ := h.1 a ha
    rcases List.mem_cons.mp m with rfl|inTail
    · contradiction
    exact ⟨inTail,p⟩
  · rintro (⟨h,s⟩|⟨p,ys,rfl,h,s⟩)
    · exact ⟨⟨fun a ha => ⟨List.mem_cons_of_mem _ (h.1 a ha).1,(h.1 a ha).2⟩,h.2⟩,s⟩
    refine ⟨cons_iff.mpr ⟨List.mem_cons_self,p,h⟩,List.pairwise_cons.mpr ⟨?_,s⟩⟩
    intro a ha
    rcases List.mem_cons.mp (h.1 a ha).1 with rfl|m
    · exact le_rfl
    exact (lo a m).le

theorem bags_spec {cs : List ℕ} (inc : cs.Pairwise (· < ·)) (n : ℕ) :
    (bags cs n).Nodup ∧ ∀ xs, xs ∈ bags cs n ↔ Canonical cs n xs := by
  induction n using Nat.strong_induction_on generalizing cs with
  | ind n ih =>
    induction cs with
    | nil =>
      rw [bags]
      by_cases h : n = 0
      · subst n
        simp [Canonical, zero_iff]
      refine ⟨by simp [h],?_⟩
      intro xs
      cases xs with
      | nil => simp [h, Canonical, Fits, Cutting.Fits, Ne.symm h]
      | cons _ _ => simp [h, Canonical, cons_iff]
    | cons d ds rec =>
      obtain ⟨lo,tail⟩ := List.pairwise_cons.mp inc
      obtain ⟨nd,ok⟩ := rec tail
      rw [bags]
      split
      · next h =>
        obtain ⟨un,spec⟩ := ih (n-d) (by omega) inc
        refine ⟨List.nodup_append.mpr ⟨nd,(List.nodup_map_iff
          (@List.cons_injective ℕ d)).mpr un,?_⟩,?_⟩
        · intro a ha b hb eq
          obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hb
          subst a
          have := ((ok _).mp ha).1.1 d List.mem_cons_self
          exact (lt_irrefl d) (lo d this.1)
        · intro xs
          rw [canonical_cons lo]
          simp only [List.mem_append,ok,List.mem_map,spec,h,true_and]
          exact or_congr_right ⟨fun ⟨ys,a,b⟩ => ⟨ys,b.symm,a⟩,
            fun ⟨ys,b,a⟩ => ⟨ys,a,b.symm⟩⟩
      · next h =>
        simp only [List.append_nil]
        exact ⟨nd,fun xs => by rw [canonical_cons lo,ok]; simp [h]⟩

inductive Cell where | amount

/-- Use the previous row when skipping the coin, and this row for a further copy. -/
def extend {n : ℕ} (d : ℕ) (before : Vector ℕ (n+1)) (i : ℕ) (current : Vector ℕ i) :
    Measured Cell ℕ :=
  tick Cell (before[i]?.getD 0 + if h : 0 < d ∧ d ≤ i then current[i-d]'(by omega) else 0)

def rows (n : ℕ) : List ℕ → Measured Cell (Vector ℕ (n+1))
  | [] => Measured.pure (Vector.ofFn fun i => if i.val = 0 then 1 else 0)
  | d :: ds => (rows n ds).bind fun prev => fill (extend d prev) (n+1)

def row (cs : List ℕ) (n i count : ℕ) :=
  i ≤ n → count = (bags cs i).length

theorem extend_spec {n : ℕ} (d : ℕ) (ds : List ℕ) (prev : Vector ℕ (n+1))
    (ok : Entries (row ds n) prev) (i : ℕ) (current : Vector ℕ i)
    (ih : Entries (row (d :: ds) n) current) :
    (extend d prev i current).cost = 1 ∧
    row (d :: ds) n i (extend d prev i current).value := by
  refine ⟨rfl,?_⟩
  intro hi
  have lt := Nat.lt_succ_of_le hi
  rw [extend, tick_value, Vector.getElem?_eq_getElem lt, Option.getD_some,
    ok i lt hi,bags,List.length_append]
  split
  · rw [List.length_map]
    exact congrArg _ (ih _ _ (by omega))
  rfl

theorem rows_spec (cs : List ℕ) (n : ℕ) :
    (rows n cs).cost = (n+1) * cs.length ∧ Entries (row cs n) (rows n cs).value := by
  induction cs with
  | nil =>
    refine ⟨by simp [rows,Measured.pure],?_⟩
    intro i hi _
    rw [bags]
    by_cases h : i = 0 <;> simp [rows,Measured.pure,h]
  | cons d ds rec =>
    obtain ⟨cost,ok⟩ := fill_exact (extend d (rows n ds).value) (row (d :: ds) n)
      (fun _ => 1) (extend_spec d ds _ rec.2) (n+1)
    refine ⟨?_,ok⟩
    simp [rows,Measured.bind,cost,rec.1,Nat.mul_succ]

def unordered (cs : List ℕ) (n : ℕ) :=
  (rows n cs).map fun v => v[n]'(by omega)

theorem unordered_exact (cs : List ℕ) (n : ℕ) :
    (unordered cs n).cost = (n+1) * cs.length ∧
    (unordered cs n).value = (bags cs n).length :=
  ⟨(rows_spec cs n).1, (rows_spec cs n).2 n (by omega) le_rfl⟩

theorem unordered_le {cs : List ℕ} (inc : cs.Pairwise (· < ·)) (n : ℕ) :
    (unordered cs n).value ≤ (ordered cs n).value := by
  rw [(unordered_exact cs n).2, (ordered_exact cs n).2]
  obtain ⟨nd,ok⟩ := bags_spec inc n
  exact nd.length_le_of_subset fun {xs} h => (mem_lists cs xs n).mpr ((ok xs).mp h).1

theorem unordered_zero {cs : List ℕ} (inc : cs.Pairwise (· < ·)) (n : ℕ) :
    (unordered cs n).value = 0 ↔ (Cutting.change cs n).value = none := by
  constructor
  · intro h
    rw [(unordered_exact cs n).2, List.length_eq_zero_iff] at h
    rw [Cutting.change, Cutting.no_fill_iff]
    rintro ⟨xs,ok⟩
    have sorted := List.pairwise_mergeSort' (· ≤ ·) xs
    have p := List.mergeSort_perm xs (fun x y => decide (x ≤ y))
    have fits : Fits cs n (xs.mergeSort (fun x y => decide (x ≤ y))) :=
      ⟨fun x hx => ok.1 x (p.subset hx), (p.map id).sum_eq.trans ok.2⟩
    have impossible := ((bags_spec inc n).2 _).mpr ⟨fits,sorted⟩
    rw [h] at impossible
    contradiction
  · intro h
    exact Nat.eq_zero_of_le_zero ((unordered_le inc n).trans_eq ((ordered_zero cs n).mpr h))

private theorem cardinality {xs : List (List ℕ)} (valid : List ℕ → Prop)
    (h : xs.Nodup) (ok : ∀ ys, ys ∈ xs ↔ valid ys) :
    {ys | valid ys}.Finite ∧ xs.length = {ys | valid ys}.ncard := by
  have e : {ys | valid ys} = (xs.toFinset : Set (List ℕ)) := by
    ext ys
    simp [ok]
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]
  exact ⟨Finset.finite_toSet _, rfl⟩

/-- Count every feasible sequence once, including the empty payment at zero. -/
theorem ordered_spec {cs : List ℕ} (unique : cs.Nodup) (n : ℕ) :
    (ordered cs n).value = {xs | Fits cs n xs}.ncard := by
  rw [(ordered_exact cs n).2]
  exact (cardinality _ (lists_nodup unique n) (fun xs => mem_lists cs xs n)).2

/-- A nondecreasing payment represents a single choice of coin multiplicities. -/
theorem unordered_spec {cs : List ℕ} (inc : cs.Pairwise (· < ·)) (n : ℕ) :
    (unordered cs n).value = {xs | Fits cs n xs ∧ xs.Pairwise (· ≤ ·)}.ncard := by
  rw [(unordered_exact cs n).2]
  obtain ⟨p,h⟩ := bags_spec inc n
  exact (cardinality _ p h).2

end AlgorithmAnalysis.Change
