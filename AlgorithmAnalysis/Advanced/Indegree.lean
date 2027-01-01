module
public import AlgorithmAnalysis.Graphs.Traversal.Kahn

/-! Kahn's algorithm with a FIFO ready queue and indexed indegree
counters. One visit to increment or decrement a counter, one per
queue push or pop. The pending list is used only in the proof.
Repeated edges are processed individually. -/

@[expose] public section
namespace AlgorithmAnalysis.Indegree
open Bucket
variable {n : ℕ}
abbrev Seq (n : ℕ) := List (Fin n)
abbrev Counters (n : ℕ) := Fin n → ℕ

def inc : Seq n → Counters n
  | [] => fun _ => 0
  | x::xs => let d := inc xs; Function.update d x (d x + 1)

theorem counts (s : Seq n) (i : Fin n) : inc s i = s.count i := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = i
    · subst x; simp [inc,ih]
    · simp [inc,Ne.symm eq,List.count_cons_of_ne eq,ih]

structure Ready (s q : Seq n) (a : Counters n) : Prop where
  nodup : q.Nodup
  mem : ∀ i, i ∈ q ↔ i ∈ s ∧ a i = 0

def release : Seq n → Counters n → Seq n → Counters n × Seq n × ℕ
  | [],d,q => (d,q,0)
  | x::xs,d,q =>
    let d' := Function.update d x (d x-1)
    let push := d x = 1
    let r := release xs d' (if push then q++[x] else q)
    (r.1,r.2.1,r.2.2+1+if push then 1 else 0)

theorem release_spec (xs s q : Seq n) (a d : Counters n) (sub : xs ⊆ s)
    (ready : Ready s q a) (eq : ∀ i, a i = xs.count i + d i) :
    (release xs a q).1 = d ∧ Ready s (release xs a q).2.1 d ∧
    (release xs a q).2.2 + q.length = xs.length + (release xs a q).2.1.length := by
  induction xs generalizing q a with
  | nil =>
    have e : a = d := funext fun i => by simpa using eq i
    subst a; simp [release,ready]
  | cons x xs ih =>
    let a' := Function.update a x (a x-1)
    let q' := if a x = 1 then q++[x] else q
    have hx := sub (by simp : x ∈ x::xs)
    have pos : 0 < a x := by simp [eq]
    have no : x ∉ q := fun m => (Nat.ne_of_gt pos) ((ready.mem x).mp m).2
    have dec (i) : a' i = xs.count i + d i := by
      by_cases e : x = i
      · subst i; simp [a',eq]
      · simp [a',eq,Ne.symm e,List.count_cons_of_ne e]
    have ok : Ready s q' a' := by
      constructor
      · unfold q'
        split
        · exact ready.nodup.append (by simp) (List.disjoint_singleton.mpr no)
        · exact ready.nodup
      · intro i
        by_cases e : i = x
        · subst i
          unfold q'
          split <;> simp [a',hx,no] <;> omega
        · unfold q'
          split <;> simp [e,a',ready.mem]
    obtain ⟨p,b,z⟩ := ih q' a' (fun y hy => sub (by simp [hy])) ok dec
    rw [release]
    refine ⟨p,b,?_⟩
    have len : q'.length = q.length + if a x = 1 then 1 else 0 := by
      unfold q'; split <;> simp_all only [List.length_append,List.length_singleton,
        Nat.add_zero]
    change (release xs a' q').2.2+1+(if a x = 1 then 1 else 0)+q.length =
      (x::xs).length + (release xs a' q').2.1.length
    rw [List.length_cons]; omega

def edges (g : Row n) (s : Seq n) := (s.map g).flatten

def drain (g : Row n) : ℕ → Counters n → Seq n → Seq n × ℕ
  | 0,_,_ => ([],0)
  | _+1,_,[] => ([],0)
  | k+1,d,x::q =>
    let z := release (g x) d q
    let r := drain g k z.1 z.2.1
    (x::r.1,1+z.2.2+r.2)

def degree (g : Row n) (s : Seq n) := inc (edges g s)

theorem zero (g : Row n) (s : Seq n) (v : Fin n) :
    degree g s v = 0 ↔ ∀ u ∈ s, v ∉ g u := by
  simp [degree,counts,List.count_eq_zero,edges]

/-- Each blocked vertex saves a push, a pop, and all decrements for its outgoing row. -/
theorem run_exact (g : Row n) (k : ℕ) (s q : Seq n)
    (nd : s.Nodup) (space : s.length ≤ k) (live : ∀ u ∈ s, g u ⊆ s)
    (ok : Ready s q (degree g s)) :
    ∃ rest, Search.Kahn.Spec g s (drain g k (degree g s) q).1 rest ∧
    (drain g k (degree g s) q).2 + q.length + 2*rest.length + (edges g rest).length =
      2*s.length + (edges g s).length := by
  induction k generalizing s q with
  | zero =>
    have e : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    have nil : q = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [ok.mem])
    subst q
    exact ⟨[],⟨.refl _,by simp [drain],by simp⟩,by simp [drain]⟩
  | succ k ih =>
    cases q with
    | nil =>
      refine ⟨s,⟨.refl _,by simp [drain],?_⟩,by simp [drain]⟩
      intro v hv
      have e := ok.mem v
      simp [hv,zero] at e
      exact e
    | cons x q =>
      obtain ⟨hx,z⟩ := (ok.mem x).mp (by simp)
      have src := (zero _ _ _).mp z
      let u := s.erase x
      have hp : (x::u).Perm s := (List.perm_cons_erase hx).symm
      have perm : (g x ++ edges g u).Perm (edges g s) := (hp.map g).flatten
      have tail : Ready u q (degree g s) := by
        refine ⟨(List.nodup_cons.mp ok.nodup).2,?_⟩
        intro i
        by_cases e : i = x
        · subst i; simp [u,nd.mem_erase_iff,(List.nodup_cons.mp ok.nodup).1]
        · simpa [e,u,nd.mem_erase_iff] using ok.mem i
      have sub (v) (m : v ∈ s) : g v ⊆ u := by
        intro y hy
        exact nd.mem_erase_iff.mpr ⟨fun eq => src v m (eq ▸ hy),live v m hy⟩
      obtain ⟨e,r,c⟩ := release_spec _ _ _ _ (degree g u) (sub x hx) tail
        (by intro i; simp only [degree,counts,← perm.count_eq i,List.count_append])
      have len := hp.length_eq
      rw [List.length_cons] at len
      obtain ⟨rest,⟨p,b,t⟩,cost⟩ := ih u _ (nd.erase _) (by omega)
        (fun v m => sub v (List.erase_subset m)) r
      rw [drain]
      dsimp only
      rw [e]
      refine ⟨rest,⟨(p.cons x).trans hp,?_,t⟩,?_⟩
      · intro y hy v hv edge
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (src v hv edge).elim
        have ne := (nd.mem_erase_iff.mp (p.mem_iff.mp (List.mem_append_left _ hy))).1
        rw [List.idxOf_cons_ne _ ne.symm]
        by_cases eq : v = x
        · subst v; simp
        obtain ⟨a,l⟩ := b y hy v (nd.mem_erase_iff.mpr ⟨eq,hv⟩) edge
        exact ⟨List.mem_cons_of_mem _ a,by
          rw [List.idxOf_cons_ne _ (Ne.symm eq)]; exact Nat.succ_lt_succ l⟩
      · have h := perm.length_eq
        rw [List.length_append] at h
        rw [List.length_cons]
        omega

theorem run (g : Row n) (k : ℕ) (s q : Seq n)
    (nd : s.Nodup) (space : s.length ≤ k) (live : ∀ u ∈ s, g u ⊆ s)
    (ok : Ready s q (degree g s)) :
    ∃ rest, Search.Kahn.Spec g s (drain g k (degree g s) q).1 rest ∧
    (drain g k (degree g s) q).2 + q.length ≤ 2*s.length + (edges g s).length := by
  obtain ⟨rest,spec,c⟩ := run_exact g k s q nd space live ok
  exact ⟨rest,spec,by omega⟩

def initial (g : Row n) : Seq n :=
  let d := degree g (List.finRange n)
  (List.finRange n).filter fun v => d v == 0

/-- Initialize n counters and increment one per adjacency entry.
Then test n counters, enqueue the initial sources and process the queue. -/
def solve (g : Row n) : Seq n × ℕ :=
  let s := List.finRange n
  let d := degree g s
  let q := s.filter fun v => d v == 0
  let r := drain g n d q
  (r.1,n+(edges g s).length+n+q.length+r.2)

open Search

/-- The queue emits the same jobs as repeated scans, possibly in a different order. -/
theorem account (g : Row n) :
    (solve g).1.Perm (kahn g).1 ∧
    (solve g).2 + 2*(kahn g).2.length + (edges g (kahn g).2).length =
      4*n + 2*(edges g (List.finRange n)).length ∧
    ∃ rest, Kahn.Spec g (List.finRange n) (solve g).1 rest := by
  have h : Ready (List.finRange n) (initial g) (degree g (List.finRange n)) := by
    refine ⟨(List.nodup_finRange n).filter _,fun v => ?_⟩
    simp [initial]
  obtain ⟨rest,valid,b⟩ := run_exact g n _ _ (List.nodup_finRange n)
    (by simp) (fun _ _ _ _ => List.mem_finRange _) h
  obtain ⟨p,r⟩ := valid.unique (kahn_spec g)
  refine ⟨p,?_,rest,valid⟩
  have same : (edges g rest).Perm (edges g (kahn g).2) := (r.map g).flatten
  rw [List.length_finRange, r.length_eq, same.length_eq] at b
  change n + (edges g (List.finRange n)).length + n + (initial g).length +
    (drain g n (degree g (List.finRange n)) (initial g)).2 + _ + _ = _
  omega

theorem linear (g : Row n) :
    (∃ rest, Search.Kahn.Spec g (List.finRange n) (solve g).1 rest) ∧
    (solve g).2 ≤ 4*n+2*(edges g (List.finRange n)).length := by
  obtain ⟨_,h,spec⟩ := account g
  exact ⟨spec,by omega⟩

theorem topo_iff (g : Row n) : Topo g (solve g).1 ↔ ¬ cycle g := by
  obtain ⟨_,s⟩ := (linear g).1
  exact s.topo_iff

/-- Precisely the acyclic inputs exhaust the counter and FIFO budget. -/
theorem tight_iff (g : Row n) :
    (solve g).2 = 4*n + 2*(edges g (List.finRange n)).length ↔ ¬ cycle g := by
  have c := (account g).2.1
  rw [← kahn_empty_iff g]
  constructor
  · intro h
    exact List.length_eq_zero_iff.mp (by omega)
  · intro h
    simpa [h,edges] using c

end AlgorithmAnalysis.Indegree
