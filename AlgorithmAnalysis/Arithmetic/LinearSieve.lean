module
public import AlgorithmAnalysis.Arithmetic.Sieve

/-!
# Euler's linear sieve

At stage `i` visit the primes in increasing order through `minFac i`,
stopping before the first product above the limit. A composite `y` is
assigned to exactly one stage, its quotient by its least prime factor.
Each successful loop test writes one cell. Every inner loop, including
an empty one, ends with a failing test.
-/

@[expose] public section
namespace AlgorithmAnalysis.LinearSieve
open Finset Measured Sieve

inductive Event | classify | guard

def parent (y : ℕ) := y / y.minFac

theorem recover (y : ℕ) : parent y * y.minFac = y :=
  Nat.div_mul_cancel (Nat.minFac_dvd y)

theorem earlier {y : ℕ} (hy : 2 ≤ y) : parent y < y :=
  Nat.div_lt_self (by omega) (Nat.minFac_prime (show y ≠ 1 by omega)).one_lt

theorem composite {y : ℕ} (hy : 2 ≤ y) : ¬ y.Prime ↔ 2 ≤ parent y := by
  constructor
  · intro h
    have := recover y
    by_contra! bad
    rcases (by omega : parent y = 0 ∨ parent y = 1) with e | e
    · simp [e] at this
      omega
    · rw [e,one_mul] at this
      exact h (Nat.prime_def_minFac.mpr ⟨hy,this⟩)
  · intro h hp
    rw [parent,hp.minFac_eq,Nat.div_self hp.pos] at h
    omega

/-- Every admissible product has the specified least prime factor. -/
theorem product {i p : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (le : p ≤ i.minFac) :
    (i*p).minFac = p ∧ parent (i*p) = i := by
  have big := Nat.mul_le_mul hi hp.two_le
  have h := Nat.minFac_prime (show i*p ≠ 1 by omega)
  have eq : (i*p).minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_left _ _)) ?_
    rcases h.dvd_mul.mp (Nat.minFac_dvd (i*p)) with d | d
    · exact le.trans (Nat.minFac_le_of_dvd h.two_le d)
    · exact hp.minFac_eq.symm.trans_le (Nat.minFac_le_of_dvd h.two_le d)
  exact ⟨eq,by rw [parent,eq,Nat.mul_div_cancel _ hp.pos]⟩

theorem eligible {i y : ℕ} (hi : 2 ≤ i) (he : parent y = i) :
    y.minFac ≤ i.minFac := by
  have d : i.minFac ∣ y := by
    have := recover y
    rw [he] at this
    exact dvd_trans (Nat.minFac_dvd i) ⟨_,this.symm⟩
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime (show i ≠ 1 by omega)).two_le d

/-- The live part of the index uses a zero sentinel for an unmarked cell. -/
def scan (n i b : ℕ) (ps : Array ℕ) (j : ℕ) (a : Store) : Measured Event Store :=
  if h : j < ps.size then
    let p := ps[j]
    if p ≤ b ∧ i*p ≤ n then
      (tick Event (a.setIfInBounds (i*p) p)).bind (scan n i b ps (j+1))
    else tick Event a
  else tick Event a
termination_by ps.size-j

def targets (n i : ℕ) (ps : List ℕ) :=
  (Icc 2 n).filter fun y => parent y = i ∧ y.minFac ∈ ps

theorem scan_spec {n i : ℕ} (hi : 2 ≤ i) (ps : Array ℕ) (j : ℕ) (a : Store)
    (sz : a.size = n+1) (sorted : (ps.toList.drop j).Pairwise (· < ·))
    (pr : ∀ p ∈ ps.toList.drop j, p.Prime) :
    let t := targets n i (ps.toList.drop j)
    let z := scan n i i.minFac ps j a
    z.value.size = n+1 ∧ z.cost = #t + 1 ∧
      ∀ y, 2 ≤ y → y ≤ n →
        read z.value 0 y = if y ∈ t then y.minFac else read a 0 y := by
  rw [scan]
  split
  next hj =>
    let p := ps[j]
    let l := ps.toList.drop (j+1)
    have e : ps.toList.drop j = p :: l := by
      rw [List.drop_eq_getElem_cons (by simpa using hj),Array.getElem_toList]
    rw [e] at sorted pr ⊢
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    have hp := pr p List.mem_cons_self
    dsimp only
    split
    next go =>
      obtain ⟨le,bound⟩ := go
      have ⟨eq,pa⟩ := product hi hp le
      have size := Nat.mul_le_mul hi hp.two_le
      have add : targets n i (p :: l) = insert (i*p) (targets n i l) := by
        ext y
        simp only [targets,mem_filter,mem_Icc,List.mem_cons,mem_insert]
        constructor
        · rintro ⟨b,h,h'|h'⟩
          · left; have := recover y; rwa [h,h',eq_comm] at this
          · exact .inr ⟨b,h,h'⟩
        · rintro (rfl|⟨b,h,h'⟩)
          · exact ⟨⟨by omega,bound⟩,pa,.inl eq⟩
          · exact ⟨b,h,.inr h'⟩
      have fresh : i*p ∉ targets n i l := by
        intro hit
        have := (mem_filter.mp hit).2.2
        rw [eq] at this
        exact (lt p this).false
      have ⟨s,c,w⟩ := scan_spec (n := n) hi ps (j+1) (a.setIfInBounds (i*p) p)
        (by simp [sz]) ord (fun q h => pr q (List.mem_cons_of_mem _ h))
      simp only [Measured.bind,tick,add,card_insert_of_notMem fresh]
      refine ⟨s,by rw [c,Nat.add_comm],fun y hy hn => ?_⟩
      rw [w y hy hn]
      by_cases same : y = i*p
      · subst y
        have ok : i*p < a.size := by omega
        simp [Sieve.read,ok,hp.ne_zero,eq,p]
      · simp only [mem_insert,same,false_or]
        simp [Sieve.read,Ne.symm same,p,l]
    next stop =>
      have none : targets n i (p :: l) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨b,h,m⟩ := mem_filter.mp hy
        obtain ⟨ty,uy⟩ := mem_Icc.mp b
        have small : p ≤ y.minFac := by
          rcases List.mem_cons.mp m with same | tail
          · exact same.ge
          · exact (lt _ tail).le
        have q := recover y
        rw [h] at q
        exact stop ⟨small.trans (eligible hi h), (Nat.mul_le_mul_left i small).trans (q.trans_le uy)⟩
      simp [none,tick,sz]
  next hj =>
    have e : ps.toList.drop j = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)
    simp [e,targets,tick,sz]
termination_by ps.size-j

structure State where
  factors : Store
  primes : Array ℕ
  deriving Repr

def advance (n i : ℕ) (s : State) : Measured Event State :=
  (tick Event (read s.factors 0 i)).bind fun p =>
    let ps := if p = i then s.primes.push i else s.primes
    (scan n i p ps 0 s.factors).map fun a => ⟨a,ps⟩

def run (n : ℕ) : ℕ → Measured Event State
  | 0 => .pure ⟨Array.replicate (n+1) 0,#[]⟩
  | k+1 => (run n k).bind (advance n (k+2))

def visited (n i : ℕ) := (Icc 2 n).filter fun y => 2 ≤ parent y ∧ parent y < i

structure Valid (n i : ℕ) (s : State) : Prop where
  size : s.factors.size = n+1
  cells : ∀ y, 2 ≤ y → y ≤ n →
    read s.factors 0 y = if parent y < i then y.minFac else y
  sorted : s.primes.toList.Pairwise (· < ·)
  members : ∀ p, p ∈ s.primes.toList ↔ p.Prime ∧ p < i

theorem extend {n i : ℕ} {s : State} (v : Valid n i s) (hi : 2 ≤ i) :
    let ps := if i.minFac = i then s.primes.push i else s.primes
    ps.toList.Pairwise (· < ·) ∧ (∀ p, p ∈ ps.toList ↔ p.Prime ∧ p < i+1) := by
  split
  next eq =>
    have pi := Nat.prime_def_minFac.mpr ⟨hi,eq⟩
    dsimp only
    rw [Array.toList_push,List.pairwise_append]
    refine ⟨⟨v.sorted,by simp,?_⟩,?_⟩
    · intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact ((v.members a).mp ha).2
    · intro p
      rw [List.mem_append,List.mem_singleton,v.members]
      constructor
      · rintro (⟨h,le⟩|rfl)
        · exact ⟨h,by omega⟩
        · exact ⟨pi,by omega⟩
      · rintro ⟨h,le⟩
        by_cases e : p=i
        · exact .inr e
        · exact .inl ⟨h,by omega⟩
  next ne =>
    refine ⟨v.sorted,fun p => ?_⟩
    rw [v.members]
    exact and_congr_right fun h => by
      have : p ≠ i := fun e => ne (e ▸ h.minFac_eq)
      omega

theorem advance_spec {n i : ℕ} {s : State} (v : Valid n i s) (hi : 2 ≤ i) (hn : i ≤ n) :
    Valid n (i+1) (advance n i s).value ∧
    #(visited n i) + (advance n i s).cost = #(visited n (i+1)) + 2 := by
  let ps := if i.minFac = i then s.primes.push i else s.primes
  obtain ⟨ord,mem⟩ := extend v hi
  have ⟨sz,c,rows⟩ := scan_spec (n := n) hi ps 0 s.factors v.size
    (by rw [List.drop_zero]; exact ord)
    (by rw [List.drop_zero]; exact fun p h => ((mem p).mp h).1)
  rw [List.drop_zero] at c
  simp only [List.drop_zero] at rows
  have hit (y : ℕ) (hy : 2 ≤ y) (yn : y ≤ n) :
      y ∈ targets n i ps.toList ↔ parent y = i := by
    rw [targets,mem_filter]
    refine ⟨fun h => h.2.1,fun h => ⟨mem_Icc.mpr ⟨hy,yn⟩, h, (mem _).mpr ⟨?_,?_⟩⟩⟩
    · exact Nat.minFac_prime (by omega)
    · exact Nat.lt_succ_of_le ((eligible hi h).trans (Nat.minFac_le (by omega)))
  have union : visited n (i+1) = visited n i ∪ targets n i ps.toList := by
    ext y
    rw [mem_union]
    by_cases h : y ∈ Icc 2 n
    · obtain ⟨hy,yn⟩ := mem_Icc.mp h
      rw [hit y hy yn]
      simp only [visited,mem_filter,h,true_and]
      omega
    · simp [visited,targets,h]
  have sep : Disjoint (visited n i) (targets n i ps.toList) := by
    apply disjoint_left.mpr
    intro y hy hit
    have := (mem_filter.mp hy).2.2
    have := (mem_filter.mp hit).2.1
    omega
  simp only [advance,Measured.bind,tick,Measured.map,v.cells i hi hn,ite_eq_left (earlier hi)]
  refine ⟨⟨sz,?_,ord,mem⟩,?_⟩
  · intro y hy yn
    rw [rows y hy yn,v.cells y hy yn]
    simp only [hit y hy yn]
    split_ifs <;> first | rfl | omega
  · rw [union,card_union_of_disjoint sep,c]
    omega

theorem run_spec (n k : ℕ) (hk : k ≤ n-1) :
    Valid n (k+2) (run n k).value ∧ (run n k).cost = 2*k + #(visited n (k+2)) := by
  induction k with
  | zero =>
    refine ⟨⟨by simp [run,Measured.pure],?_,by simp [run,Measured.pure],?_⟩,?_⟩
    · intro y hy yn
      simp only [run,Measured.pure,Sieve.read,Nat.sub_zero,
        Array.getElem?_replicate,ite_eq_left (show y < n+1 by omega),Option.getD_some,ite_true]
      split
      next h =>
        have py := of_not_not ((mt (composite hy).mp) h.not_ge)
        exact py.minFac_eq.symm
      · rfl
    · intro p
      simp [run,Measured.pure]
      exact fun h => h.two_le
    · have e : visited n 2 = ∅ := by
        ext
        simp [visited]
        omega
      simp [run,Measured.pure,e]
  | succ k ih =>
    obtain ⟨v,c⟩ := ih (by omega)
    obtain ⟨w,d⟩ := advance_spec v (by omega) (by omega)
    rw [run]
    refine ⟨w,?_⟩
    simp only [Measured.bind,c,show k.succ+2 = k+2+1 by omega]
    omega

def build (n : ℕ) := run n (n-1)

theorem build_spec (n : ℕ) :
    let z := build n
    (∀ y, 2 ≤ y → y ≤ n → read z.value.factors 0 y = y.minFac) ∧
    z.value.primes.toList.Pairwise (· < ·) ∧
    (∀ p, p ∈ z.value.primes.toList ↔ p.Prime ∧ p ≤ n) ∧
    z.cost = 2*(n-1) + #{y ∈ Icc 2 n | ¬ y.Prime} ∧ z.cost ≤ 3*(n-1) := by
  obtain ⟨v,c⟩ := run_spec n (n-1) le_rfl
  have e : visited n (n-1+2) = (Icc 2 n).filter (fun y => ¬ y.Prime) := by
    ext y
    simp only [visited,mem_filter,mem_Icc]
    refine and_congr_right fun ⟨hy,yn⟩ => ?_
    rw [composite hy,and_iff_left ((earlier hy).trans_le (by omega))]
  have bound := card_le_card (filter_subset (fun y => ¬ y.Prime) (Icc 2 n))
  rw [Nat.card_Icc] at bound
  rw [e] at c
  refine ⟨?_,v.sorted,?_,c,by unfold build; omega⟩
  · intro y hy yn
    exact (v.cells y hy yn).trans (ite_eq_left ((earlier hy).trans_le (by omega)))
  · intro p
    refine (v.members p).trans (and_congr_right fun hp => ?_)
    have := hp.two_le
    omega

end AlgorithmAnalysis.LinearSieve
