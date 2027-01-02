module
public import AlgorithmAnalysis.DataStructures.Reroot

/-!
# Tree diameter by two farthest-vertex sweeps

Each recursive call partitions the vertex set into the first child's tree
and the remaining tree, which includes the common parent. On the side
opposite the source, all distances have a common offset. The depth of
the source travels with its remaining address.
-/
@[expose] public section
namespace AlgorithmAnalysis.Reroot.Sweep
open Forest Measured

def common : Path → Path → ℤ
  | [],_ | _,[] => 0
  | a::p,b::q => if a=b then (if a then 0 else 1) + common p q else 0

theorem nonneg (p q : Path) : 0 ≤ common p q := by
  induction p generalizing q with
  | nil => simp [common]
  | cons b p ih =>
    cases q with
    | nil => simp [common]
    | cons c q =>
      have := ih q
      rw [common]; split_ifs <;> omega

theorem shared (p x y : Path) : min (common p x) (common p y) ≤ common x y := by
  induction p generalizing x y with
  | nil => simpa [common] using nonneg x y
  | cons a p ih =>
    cases x with
    | nil => simp [common]; omega
    | cons b x =>
      cases y with
      | nil => simp [common]; omega
      | cons c y =>
        have := ih x y
        have := nonneg x y
        cases a <;> cases b <;> cases c <;> simp [common] <;> omega

theorem distance (x y : Path) : dist x y = depth x + depth y - 2 * common x y := by
  induction x generalizing y with
  | nil => simp [dist,depth,common]
  | cons a x ih =>
    cases y with
    | nil => simp [dist,depth,common]
    | cons b y =>
      cases a <;> cases b <;> simp [common,dist,depth,ih]; omega

/-- Every deepest vertex is an endpoint of some diameter, including ties. -/
theorem endpoint (p x y : Path) (a : depth x ≤ depth p) (b : depth y ≤ depth p) :
    dist x y ≤ max (dist p x) (dist p y) := by
  rw [distance,distance,distance]
  have := shared p x y
  omega

def vertices (t : Forest) := [] :: paths t

def sibling : Path → Path
  | [] => []
  | b::q => true::b::q

theorem split_vertices (l r : Forest) (q : Path) :
    q ∈ vertices (cons l r) ↔
      (∃ y ∈ vertices l, false::y = q) ∨ (∃ y ∈ vertices r, sibling y = q) := by
  have ne : ∀ y ∈ paths r, y ≠ [] := by
    intro y h
    cases r <;> simp [paths] at h
    rcases h with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp
  simp only [vertices,paths,List.mem_cons,List.mem_append,List.mem_map]
  constructor
  · rintro (rfl | rfl | ⟨y,h,rfl⟩ | ⟨y,h,rfl⟩)
    · exact .inr ⟨[],.inl rfl,rfl⟩
    · exact .inl ⟨[],.inl rfl,rfl⟩
    · exact .inl ⟨y,.inr h,rfl⟩
    · exact .inr ⟨y,.inr h,by cases y; exact absurd rfl (ne [] h); rfl⟩
  · rintro (⟨y,rfl|h,rfl⟩|⟨y,rfl|h,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl ⟨y,h,rfl⟩))
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨y,h,by cases y; exact absurd rfl (ne [] h); rfl⟩))

structure Frame where
  path : Path
  d : ℤ
  offset : ℤ

def left : Path → ℤ → Frame
  | false::p,d => ⟨p,d-1,0⟩
  | _,d => ⟨[],0,d+1⟩

def right : Path → ℤ → Frame
  | true::p,d => ⟨p,d,0⟩
  | _,d => ⟨[],0,d⟩

theorem left_spec (p : Path) :
    let f := left p (depth p)
    f.d = depth f.path ∧ ∀ q, dist p (false::q) = f.offset + dist f.path q := by
  cases p with
  | nil => simp [left,dist,depth]
  | cons a p => cases a <;> simp [left,dist,depth]; intro; omega

theorem right_spec (p : Path) :
    let f := right p (depth p)
    f.d = depth f.path ∧ ∀ q, dist p (sibling q) = f.offset + dist f.path q := by
  have e (x : Path) : dist x [] = depth x := by cases x <;> simp [dist,depth]
  cases p with
  | nil =>
    refine ⟨rfl,fun q => ?_⟩
    cases q <;> simp [right,dist,sibling,depth]
  | cons a p =>
    cases a <;> refine ⟨rfl,fun q => ?_⟩ <;> cases q <;> simp [right,sibling,e,dist,depth]

abbrev Candidate := Path × ℤ

def choose (x y : Candidate) := if x.2 < y.2 then y else x

def Farthest (t : Forest) (p : Path) (z : Candidate) :=
  z.1 ∈ vertices t ∧ z.2 = dist p z.1 ∧ ∀ q ∈ vertices t, dist p q ≤ z.2

def scan : Forest → Path → ℤ → Measured Visit Candidate
  | nil,_,d => .pure ([],d)
  | cons l r,p,d =>
    let a := left p d
    let b := right p d
    (scan l a.path a.d).bind fun x => (scan r b.path b.d).bind fun y =>
      tick Visit (choose (false::x.1,a.offset+x.2) (sibling y.1,b.offset+y.2))

theorem scan_spec (t : Forest) (p : Path) :
    let z := scan t p (depth p)
    z.cost = size t ∧ Farthest t p z.value := by
  induction t generalizing p with
  | nil =>
    have e : dist p [] = depth p := by cases p <;> simp [dist,depth]
    simp [scan,Measured.pure,size,Farthest,vertices,paths,e]
  | cons l r hl hr =>
    obtain ⟨ea,la⟩ := left_spec p
    obtain ⟨eb,rb⟩ := right_spec p
    obtain ⟨cl,ml,vl,ul⟩ := hl (left p (depth p)).path
    obtain ⟨cr,mr,vr,ur⟩ := hr (right p (depth p)).path
    rw [← ea] at cl ml vl ul
    rw [← eb] at cr mr vr ur
    simp only [scan,Measured.bind,tick,size,cl,cr,Farthest,split_vertices]
    generalize scan l _ _ = x, scan r _ _ = y at *
    refine ⟨by omega,?_⟩
    rw [choose]; split
    · refine ⟨Or.inr ⟨_,mr,rfl⟩,by rw [rb,vr],?_⟩
      rintro q (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
      · rw [la]
        have := ul a ha
        omega
      · rw [rb]; exact Int.add_le_add_left (ur a ha) _
    · refine ⟨Or.inl ⟨_,ml,rfl⟩,by rw [la,vl],?_⟩
      rintro q (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
      · rw [la]; exact Int.add_le_add_left (ul a ha) _
      · rw [rb]
        have := ur a ha
        omega

def diameter (t : Forest) := (scan t [] 0).bind fun x =>
  (scan t x.1 x.2).map fun y => (x.1,y.1,y.2)

theorem diameter_spec (t : Forest) :
    let z := diameter t
    z.cost = 2*size t ∧ z.value.1 ∈ vertices t ∧ z.value.2.1 ∈ vertices t ∧
      z.value.2.2 = dist z.value.1 z.value.2.1 ∧
      ∀ a ∈ vertices t, ∀ b ∈ vertices t, dist a b ≤ z.value.2.2 := by
  obtain ⟨c,m,e,u⟩ := scan_spec t []
  simp only [dist,depth] at c m e u
  let x := (scan t [] 0).value
  obtain ⟨d,n,f,w⟩ := scan_spec t x.1
  simp only [diameter,Measured.bind,Measured.map,e,c,Nat.two_mul]
  refine ⟨by change size t + (scan t x.1 (depth x.1)).cost = _; rw [d],m,n,f,?_⟩
  intro a ha b hb
  have pa : depth a ≤ depth x.1 := Int.le_trans (u a ha) (Int.le_of_eq e)
  have pb : depth b ≤ depth x.1 := Int.le_trans (u b hb) (Int.le_of_eq e)
  have := endpoint x.1 a b pa pb
  have := w a ha
  have := w b hb
  change dist a b ≤ (scan t x.1 (depth x.1)).value.2
  omega

end AlgorithmAnalysis.Reroot.Sweep
