module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Integer-column alias tables. An arbitrary list of masses can be
multiplied by its length to get an integral column height equal to the
sum of the original masses. The two uniform integers are external draws. -/
@[expose] public section
namespace AlgorithmAnalysis.Alias
open Finset
abbrev Item := ℕ × ℕ
abbrev Pile := List Item

def total : Pile → ℕ
  | [] => 0
  | (_,v)::xs => v + total xs

def mass (i : ℕ) : Pile → ℕ
  | [] => 0
  | (j,v)::xs => (if j=i then v else 0) + mass i xs

structure Column where
  first : ℕ
  second : ℕ
  threshold : ℕ

def pick (c : Column) (v : ℕ) := if v < c.threshold then c.first else c.second

def hits (B i : ℕ) (c : Column) :=
  ∑ v ∈ range B, if pick c v = i then 1 else 0

theorem split_hits (i x y a B : ℕ) (h : a ≤ B) :
    hits B i ⟨x,y,a⟩ = (if x=i then a else 0) + (if y=i then B-a else 0) := by
  unfold hits
  conv => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le h]
  rw [sum_range_add]
  congr 1
  · calc
      _ = ∑ _v ∈ range a, if x=i then 1 else 0 := by
        apply sum_congr rfl
        intro v hv
        simp [pick,mem_range.mp hv]
      _ = _ := by by_cases e : x=i <;> simp [e]
  · calc
      _ = ∑ _v ∈ range (B-a), if y=i then 1 else 0 := by
        apply sum_congr rfl
        intro v _
        simp [pick,show ¬ a+v<a by omega]
      _ = _ := by by_cases e : y=i <;> simp [e]

def count (B i : ℕ) : List Column → ℕ
  | [] => 0
  | c::cs => hits B i c + count B i cs

def finish (B : ℕ) (xs : Pile) := xs.map fun p => Column.mk p.1 p.1 B

theorem clean (B i : ℕ) (xs : Pile) (h : ∀ p ∈ xs, B ≤ p.2) :
    B*xs.length ≤ total xs ∧
    (total xs = B*xs.length → count B i (finish B xs) = mass i xs) := by
  induction xs with
  | nil => simp [total,finish,count,mass]
  | cons p xs ih =>
    rcases p with ⟨x,v⟩
    have P : B ≤ v := h (x,v) (by simp)
    obtain ⟨a,b⟩ := ih (fun p hp => h p (by simp [hp]))
    rw [total,List.length_cons,Nat.mul_succ]
    refine ⟨by omega, fun z => ?_⟩
    have e : v = B := by omega
    change count B i (⟨x,x,B⟩ :: finish B xs) = _
    rw [count,split_hits i _ _ _ _ le_rfl,b (by omega),mass,e]
    simp

theorem small (B : ℕ) (xs : Pile) (h : ∀ p ∈ xs, p.2 < B) :
    total xs ≤ B*xs.length ∧ (total xs = B*xs.length → xs = []) := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    rcases p with ⟨x,v⟩
    have P : v < B := h (x,v) (by simp)
    have a := (ih (fun p hp => h p (by simp [hp]))).1
    rw [total,List.length_cons,Nat.mul_succ]
    exact ⟨by omega,fun _ => by omega⟩

structure Table where
  cols : List Column
  pairs : ℕ

def fill (B : ℕ) : ℕ → Pile → Pile → Table
  | 0,_,_ => ⟨[],0⟩
  | _+1,[],hi => ⟨finish B hi,0⟩
  | _+1,_::_,[] => ⟨[],0⟩
  | t+1,(x,a)::lo,(y,b)::hi =>
    let v := b + a - B
    let r := if v < B then fill B t ((y,v)::lo) hi else fill B t lo ((y,v)::hi)
    ⟨⟨x,y,a⟩::r.cols,r.pairs+1⟩


theorem fill_spec (B i t : ℕ) (lo hi : Pile) (len : lo.length+hi.length=t)
    (low : ∀ p ∈ lo, p.2 < B) (high : ∀ p ∈ hi, B ≤ p.2)
    (sum : total lo + total hi = B*t) :
    let z := fill B t lo hi
    z.cols.length = t ∧ z.pairs ≤ t-1 ∧ count B i z.cols = mass i lo + mass i hi := by
  induction t generalizing lo hi with
  | zero =>
    have a : lo = [] := List.length_eq_zero_iff.mp (by omega)
    have b : hi = [] := List.length_eq_zero_iff.mp (by omega)
    simp [fill,a,b,mass,count]
  | succ t ih =>
    cases lo with
    | nil =>
      simp only [List.length_nil,zero_add] at len
      simp only [total,zero_add] at sum
      have z := (clean B i hi high).2 (by rw [len,sum])
      simp only [fill,mass,zero_add,z]
      simp [finish,len]
    | cons p lo =>
      rcases p with ⟨x,a⟩
      cases hi with
      | nil =>
        simp only [total,add_zero] at sum
        have e := (small B ((x,a)::lo) low).2 (by
          simp only [List.length_nil,add_zero] at len
          rw [len,total,sum])
        contradiction
      | cons q hi =>
        rcases q with ⟨y,b⟩
        have hl : a < B := low (x,a) (by simp)
        have hh : B ≤ b := high (y,b) (by simp)
        simp only [List.length_cons] at len
        simp only [List.forall_mem_cons] at low high
        rw [total,total,Nat.mul_succ] at sum
        have ht : t ≥ 1 := by omega
        dsimp only [fill]
        split
        next lt =>
          obtain ⟨s,w,e⟩ := ih ((y,b+a-B)::lo) hi (by simp; omega)
            (by simp only [List.forall_mem_cons]; exact ⟨lt,low.2⟩)
            high.2 (by rw [total]; omega)
          rw [List.length_cons,s,count,split_hits i _ _ _ _ hl.le,e]
          simp only [mass]
          refine ⟨trivial, by omega, ?_⟩
          clear * - hl hh
          split_ifs <;> omega
        next ge =>
          obtain ⟨s,w,e⟩ := ih lo ((y,b+a-B)::hi) (by simp; omega)
            low.2 (by simp only [List.forall_mem_cons]; exact ⟨le_of_not_gt ge,high.2⟩)
            (by rw [total]; omega)
          rw [List.length_cons,s,count,split_hits i _ _ _ _ hl.le,e]
          simp only [mass]
          refine ⟨trivial, by omega, ?_⟩
          clear * - hl hh
          split_ifs <;> omega

def partition (B : ℕ) : Pile → Pile × Pile
  | [] => ([],[])
  | p::ps =>
    let t := partition B ps
    if p.2 < B then (p::t.1,t.2) else (t.1,p::t.2)

theorem partition_spec (B i : ℕ) (ps : Pile) :
    let (l,h) := partition B ps
    l.length + h.length = ps.length ∧ (∀ p ∈ l, p.2 < B) ∧
      (∀ p ∈ h, B ≤ p.2) ∧ total l + total h = total ps ∧ mass i l + mass i h = mass i ps := by
  induction ps with
  | nil => simp [partition,total,mass]
  | cons p ps ih =>
    rcases p with ⟨x,a⟩
    obtain ⟨l,f,g,u,v⟩ := ih
    dsimp only [partition]
    split
    next h =>
      simp only [List.length_cons,List.forall_mem_cons,total,mass]
      exact ⟨by omega,⟨h,f⟩,g,by omega,by omega⟩
    next h =>
      simp only [List.length_cons,List.forall_mem_cons,total,mass]
      exact ⟨by omega,f,⟨le_of_not_gt h,g⟩,by omega,by omega⟩


def scale (n : ℕ) (xs : Pile) := xs.map fun p => (p.1,n*p.2)

theorem scale_spec (n i : ℕ) (ps : Pile) :
    total (scale n ps) = n*total ps ∧ mass i (scale n ps) = n*mass i ps := by
  induction ps with
  | nil => simp [scale,total,mass]
  | cons p ps ih =>
    rcases p with ⟨x,a⟩
    change total ((x,n*a)::scale n ps) = _ ∧ mass i ((x,n*a)::scale n ps) = _
    by_cases e : x=i <;> simp [total,mass,ih.1,ih.2,e,Nat.mul_add]

def build (ps : Pile) :=
  let piles := partition (total ps) (scale ps.length ps)
  fill (total ps) ps.length piles.1 piles.2

theorem exact_mass (ps : Pile) (i : ℕ) :
    let t := build ps
    t.cols.length = ps.length ∧ t.pairs ≤ ps.length-1 ∧
      count (total ps) i t.cols = ps.length*mass i ps := by
  obtain ⟨a,b,c,d,e⟩ := partition_spec (total ps) i (scale ps.length ps)
  obtain ⟨u,v⟩ := scale_spec ps.length i ps
  rw [show (scale ps.length ps).length = ps.length by simp [scale]] at a
  rw [u,mul_comm] at d
  obtain ⟨k,l,m⟩ := fill_spec _ i ps.length _ _ a b c d
  exact ⟨k,l,m.trans (e.trans v)⟩

def draw (a : Array Column) (j : Fin a.size) (v : ℕ) := pick a[j.val] v

theorem lookup (a : Array Column) (i B : ℕ) :
    (∑ j : Fin a.size, ∑ v ∈ range B, if draw a j v = i then 1 else 0) =
      count B i a.toList := by
  have q (xs : List Column) : count B i xs = (xs.map (hits B i)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [count,ih]
  rw [q, ← Fin.sum_ofFn]
  have eq : List.ofFn (fun j : Fin a.size => a[j.val]) = a.toList := by
    cases a
    exact List.ofFn_getElem
  conv => rhs; rw [← eq,List.map_ofFn]
  rfl

def prepare (ps : Pile) := (build ps).cols.toArray

/-- One uniform column index and one uniform threshold in [0,B).
The exact fiber has size n times the input mass, including repeated labels. -/
theorem distribution (ps : Pile) (i : ℕ) :
    (prepare ps).size = ps.length ∧
    (∑ j : Fin (prepare ps).size, ∑ v ∈ range (total ps),
      if draw (prepare ps) j v = i then 1 else 0) = ps.length*mass i ps := by
  rw [lookup]
  simp only [prepare,List.size_toArray]
  exact ⟨(exact_mass ps i).1,(exact_mass ps i).2.2⟩

/-- Four input/output passes (sum, scaling, partition, array conversion),
one column emission per item, and one residual insertion per paired column. -/
def work (ps : Pile) :=
  3*ps.length + 2*(build ps).cols.length + (build ps).pairs

theorem linear (ps : Pile) : work ps ≤ 6*ps.length - 1 := by
  have z := exact_mass ps 0
  dsimp only [work] at *
  omega

end AlgorithmAnalysis.Alias
