module
public import AlgorithmAnalysis.DataStructures.BeatsSummary

/-!
# Deferred caps in a segment tree

A node's peak doubles as a cap on its children. The representation invariant
allows each child to contain larger values, provided the child's summary can
absorb the cap without recursion.
-/

@[expose] public section
namespace AlgorithmAnalysis.Beats

inductive Tree
  | leaf (x : ℕ)
  | node (s : Stats) (l r : Tree)

def info : Tree → Stats
  | .leaf x => single x
  | .node s _ _ => s

inductive Valid : ℕ → Tree → List ℕ → Prop
  | leaf {x : ℕ} : Valid 0 (.leaf x) [x]
  | node {h : ℕ} {l r : Tree} {xs ys : List ℕ} {s : Stats}
      (left : Valid h l xs) (right : Valid h r ys)
      (cl : (info l).next ≤ s.peak) (cr : (info r).next ≤ s.peak)
      (good : Accurate s (clip s.peak xs ++ clip s.peak ys)) :
      Valid (h+1) (.node s l r) (clip s.peak xs ++ clip s.peak ys)

variable {h : ℕ} {t l r : Tree} {xs ys : List ℕ}

theorem Valid.summary (v : Valid h t xs) : Accurate (info t) xs := by
  cases v with
  | leaf => exact accurate_single _
  | node _ _ _ _ good => exact good

theorem Valid.length (v : Valid h t xs) : xs.length = 2^h := by
  induction v with
  | leaf => simp
  | node _ _ _ _ _ il ir => simp [clip, il, ir, Nat.pow_succ, Nat.mul_two]

def join (l r : Tree) := Tree.node (combine (info l) (info r)) l r

theorem Valid.join (vl : Valid h l xs) (vr : Valid h r ys) :
    Valid (h+1) (join l r) (xs ++ ys) := by
  have a := vl.summary
  have b := vr.summary
  have z := a.combine b
  let p := combine (info l) (info r)
  have cl : (info l).peak ≤ p.peak := z.bound _ (List.mem_append.mpr (.inl a.mem))
  have cr : (info r).peak ≤ p.peak := z.bound _ (List.mem_append.mpr (.inr b.mem))
  have e : clip p.peak xs ++ clip p.peak ys = xs ++ ys := by
    rw [clip_id _ (fun y m => (a.bound _ m).trans cl),
        clip_id _ (fun y m => (b.bound _ m).trans cr)]
  exact e ▸ Valid.node vl vr (a.le.trans cl) (b.le.trans cr) (s := p) (e.symm ▸ z)

def limit (c : ℕ) : Tree → Tree
  | .leaf x => .leaf (min c x)
  | .node s l r => .node (lower s c) l r

private theorem child_next {s u : Stats} (a : Accurate s xs)
    (b : Accurate u ys) (elig : u.next ≤ s.peak)
    (sub : ∀ y ∈ clip s.peak ys, y ∈ xs) : u.next ≤ s.next := by
  rcases b.witness with e | ⟨y,m,_,e⟩
  · omega
  · have m' : y ∈ clip s.peak ys :=
      List.mem_map.mpr ⟨y,m,min_eq_right (by omega)⟩
    have := a.second y (sub y m') (by omega)
    omega

theorem Valid.limit (v : Valid h t xs) {c : ℕ} (fit : (info t).next ≤ c) :
    Valid h (limit c t) (clip c xs) := by
  cases v with
  | leaf => exact .leaf
  | @node h l r xs ys s vl vr cl cr good =>
    change s.next ≤ c at fit
    rw [Beats.limit]
    by_cases small : s.peak ≤ c
    · rw [lower, ite_eq_left small, clip_id c (fun y m => (good.bound y m).trans small)]
      exact .node vl vr cl cr good
    · have le : c ≤ s.peak := by omega
      have peak : (lower s c).peak = c := by rw [lower, ite_eq_right small]
      have left : (info l).next ≤ c :=
        (child_next good vl.summary cl (fun y m => List.mem_append.mpr (.inl m))).trans fit
      have right : (info r).next ≤ c :=
        (child_next good vr.summary cr (fun y m => List.mem_append.mpr (.inr m))).trans fit
      have eq : clip c (clip s.peak xs ++ clip s.peak ys) =
          clip (lower s c).peak xs ++ clip (lower s c).peak ys := by
        rw [peak]
        change List.map (min c) (_ ++ _) = _
        rw [List.map_append]
        exact congrArg₂ List.append (clip_clip le) (clip_clip le)
      rw [eq]
      exact .node vl vr (by rwa [peak]) (by rwa [peak]) (eq ▸ good.lower fit)

def push : Tree → Tree × Tree
  | .leaf x => (.leaf x, .leaf x)
  | .node s l r => (limit s.peak l, limit s.peak r)

theorem Valid.push (v : Valid (h+1) t xs) :
    ∃ a b, Valid h (push t).1 a ∧ Valid h (push t).2 b ∧ xs = a ++ b := by
  cases v with
  | node vl vr cl cr _ => exact ⟨_,_,vl.limit cl,vr.limit cr,rfl⟩

inductive Event | combine

def build (f : ℕ → ℕ) : ℕ → ℕ → Measured Event Tree
  | 0, i => .pure (.leaf (f i))
  | h+1, i =>
    (build f h i).bind fun l =>
    (build f h (i+2^h)).bind fun r =>
    Measured.tick Event (join l r)

theorem build_spec (f : ℕ → ℕ) (h i : ℕ) :
    let z := build f h i
    Valid h z.value ((List.range' i (2^h)).map f) ∧ z.cost = 2^h - 1 := by
  induction h generalizing i with
  | zero => exact ⟨.leaf,rfl⟩
  | succ h ih =>
    obtain ⟨vl,left⟩ := ih i
    obtain ⟨vr,right⟩ := ih (i+2^h)
    simp only [build, Measured.bind, Measured.tick, left, right]
    constructor
    · have z := vl.join vr
      rw [← List.map_append, List.range'_append_1, ← Nat.mul_two, ← Nat.pow_succ] at z
      exact z
    · have := Nat.two_pow_pos h
      rw [Nat.pow_succ]
      omega

end AlgorithmAnalysis.Beats
