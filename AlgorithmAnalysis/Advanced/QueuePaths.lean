module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.Range

/-! A sparse acyclic graph where a FIFO relaxation queue inspects
quadratically many arcs. Each chain vertex lists the hub first. A hub
improvement causes every leaf to be improved again. -/

@[expose] public section
namespace AlgorithmAnalysis.QueuePaths

inductive Node
  | chain (i : ℕ)
  | hub
  | leaf (i : ℕ)
  deriving DecidableEq
open Node
abbrev Row := List (Node × ℕ)
abbrev Queue := List Node
abbrev Labels := Node → ℕ

def fan : ℕ → Row
  | 0 => []
  | d+1 => (leaf d,1)::fan d

def graph (d : ℕ) : Node → Row
  | chain 0 => [(hub,1)]
  | chain (i+1) => [(hub,2*(i+1)+1),(chain i,1)]
  | hub => fan d
  | leaf _ => []

def level : Node → ℕ
  | chain i => i+2
  | hub => 1
  | leaf _ => 0

theorem dag (d : ℕ) (x y : Node) (w : ℕ) (h : (y,w) ∈ graph d x) :
    0 < w ∧ level y < level x := by
  cases x with
  | leaf => simp [graph] at h
  | chain n => cases n <;> simp [graph] at h <;> rcases h with h|h <;>
      simp_all [level]
  | hub =>
    change (y,w) ∈ fan d at h
    induction d with
    | zero => simp [fan] at h
    | succ d ih =>
      rcases List.mem_cons.mp h with g|g
      · cases g; simp [level]
      · exact ih g

def spine : ℕ → Queue
  | 0 => [chain 0]
  | r+1 => chain (r+1)::spine r

def vertices (r d : ℕ) := spine r ++ hub :: (fan d).map Prod.fst

theorem fan_size (d : ℕ) : (fan d).length = d := by
  induction d <;> simp_all [fan]

theorem size (r d : ℕ) : (vertices r d).length = r+2+d ∧
    ((vertices r d).map fun x => (graph d x).length).sum = 2*r+1+d := by
  have h (k : ℕ) : ((fan k).map (fun e => (graph d e.1).length)).sum = 0 := by
    induction k <;> simp_all [fan,graph]
  induction r with
  | zero =>
    have z := h d
    simp [graph] at z
    simp [vertices,spine,graph,List.map_map,Function.comp_def,fan_size,z]; omega
  | succ r ih =>
    change (chain (r+1)::vertices r d).length = _ ∧
      ((chain (r+1)::vertices r d).map fun x => (graph d x).length).sum = _
    simp only [List.length_cons,List.map_cons,List.sum_cons,ih.1,ih.2]
    simp [graph]; omega

def write (l : Labels) (y : Node) (v : ℕ) : Labels := fun a => if a = y then v else l a

def relax (b : ℕ) : Row → Labels → Queue → Labels × Queue
  | [], l, q => (l,q)
  | (y,w)::es, l, q =>
    if b+w < l y then
      relax b es (write l y (b+w)) (if y ∈ q then q else q ++ [y])
    else relax b es l q

inductive Run (g : Node → Row) : Labels → Queue → ℕ → Prop
  | done {l} : Run g l [] 0
  | step {l l' x q q' n} (action : relax (l x) (g x) l q = (l',q'))
      (tail : Run g l' q' n) : Run g l (x::q) ((g x).length+n)

def leaves (q : Queue) := ∀ x ∈ q, ∃ i, x = leaf i

theorem drain {d n : ℕ} {l : Labels} {q : Queue} (a : Queue) (h : leaves a)
    (tail : Run (graph d) l q n) : Run (graph d) l (a++q) n := by
  induction a with
  | nil => exact tail
  | cons x a ih =>
    obtain ⟨i,rfl⟩ := h x (by simp)
    simpa [graph] using Run.step (g := graph d) (l := l) (q := a++q) (x := leaf i)
      (l' := l) (q' := a++q) (by rfl) (ih fun y hy => h y (by simp [hy]))

theorem spread (b d : ℕ) (l : Labels) (q : Queue)
    (fresh : ∀ i < d, b+1 < l (leaf i) ∧ leaf i ∉ q) :
    ∃ l' a, relax b (fan d) l q = (l',q++a) ∧ leaves a ∧
      (∀ i, l' (chain i) = l (chain i)) ∧ l' hub = l hub ∧
      ∀ i < d, l' (leaf i) = b+1 := by
  induction d generalizing l q with
  | zero => exact ⟨l,[],by simp [fan,relax],by simp [leaves],fun _ => rfl,rfl,by simp⟩
  | succ d ih =>
    obtain ⟨a,h⟩ := fresh d (by omega)
    obtain ⟨l',z,e,p,c,r,s⟩ := ih (write l (leaf d) (b+1)) (q++[leaf d])
      (fun i hi => by
        have ne : i ≠ d := by omega
        have o := fresh i (by omega)
        simp [write,ne,o])
    refine ⟨l',leaf d::z,?_,?_,?_,?_,?_⟩
    · simp [fan,relax,a,h,e]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact ⟨d,rfl⟩
      · exact p x m
    · simpa [write] using c
    · simpa [write] using r
    · intro i hi
      by_cases eq : i = d
      · subst i
        -- Indices beyond the smaller fan are untouched.
        have keep (k : ℕ) (u : Labels) (v : Queue) (hk : k ≤ d) :
            (relax b (fan k) u v).1 (leaf d) = u (leaf d) := by
          induction k generalizing u v with
          | zero => rfl
          | succ k recih =>
            rw [fan,relax]
            split <;> rw [recih _ _ (by omega)]; simp [write,show d ≠ k by omega]
        have g := keep d (write l (leaf d) (b+1)) (q++[leaf d]) le_rfl
        rw [e] at g
        simpa [write] using g
      · exact s i (by omega)


theorem rounds (r d b : ℕ) (l : Labels) (q : Queue) (pend : leaves q)
    (cur : l (chain r) = b) (future : ∀ i < r, b+r < l (chain i))
    (old : b+2*r+1 < l hub) (prev : ∀ i < d, b+2*r+2 < l (leaf i)) :
    Run (graph d) l (chain r::q) (2*r+1+(r+1)*d) := by
  have hn : hub ∉ q := by
    intro h
    obtain ⟨j,e⟩ := pend hub h
    contradiction
  induction r generalizing b l q with
  | zero =>
    let m := write l hub (b+1)
    obtain ⟨u,a,act,ha,_⟩ := spread (b+1) d m []
      (fun i hi => by simp [m,write]; have := prev i hi; omega)
    have endRun : Run (graph d) u ([]++a) 0 := by
      simpa using drain (d := d) (l := u) a ha (.done (l := u))
    have hubRun := Run.step (l := m) (x := hub) (q := [])
      (by simpa [m,write,graph] using act) endRun
    have start := Run.step (l := l) (x := chain 0) (q := q)
      (by simp [graph,relax,cur,m,hn,show b+1 < l hub by omega]) (drain q pend hubRun)
    simpa [graph,fan_size,add_comm] using start
  | succ r ih =>
    have cn : chain r ∉ q := by
      intro h
      obtain ⟨j,e⟩ := pend _ h
      contradiction
    let m := write (write l hub (b+ (2*(r+1)+1))) (chain r) (b+1)
    obtain ⟨u,a,act,ha,f,g,z⟩ := spread (b+(2*(r+1)+1)) d m [chain r]
      (fun i hi => by simp [m,write]; have := prev i hi; omega)
    have tail : Run (graph d) u (chain r::a) (2*r+1+(r+1)*d) := by
      apply ih (b+1) _ _ ha
      · simp [f,m,write]
      · intro i hi
        rw [f]
        have e := future i (by omega)
        simp [m,write,show i ≠ r by omega]; omega
      · simp [g,m,write]; omega
      · intro i hi
        rw [z i hi]; omega
      · intro h
        obtain ⟨j,e⟩ := ha _ h
        contradiction
    have hubRun := Run.step (l := m) (x := hub) (q := [chain r])
      (by simpa [m,write,graph] using act) tail
    have start := Run.step (l := l) (x := chain (r+1)) (q := q)
      (by
        have good := future r (by omega)
        simp [graph,relax,cur,m,hn,cn,show b+(2*(r+1)+1) < l hub by omega,
          show b+1 < l (chain r) by omega,write]) (drain q pend hubRun)
    rw [show 2*(r+1)+1+(r+1+1)*d = 2+(d+(2*r+1+(r+1)*d)) by ring]
    simpa [graph,fan_size] using start

def initial (r : ℕ) : Labels := fun x => if x = chain r then 0 else 2*r+3

theorem quadratic (r : ℕ) :
    (vertices r r).length = 2*r+2 ∧
    ((vertices r r).map fun x => (graph r x).length).sum = 3*r+1 ∧
    Run (graph r) (initial r) [chain r] (r^2+3*r+1) := by
  obtain ⟨a,b⟩ := size r r
  refine ⟨by omega,by omega,?_⟩
  rw [show r^2+3*r+1 = 2*r+1+(r+1)*r by ring]
  apply rounds r r 0 _ _ (by simp [leaves])
  · simp [initial]
  · intro i hi
    simp [initial,show i ≠ r by omega]; omega
  · simp [initial]
  · intro i hi
    simp [initial]


theorem unique {g : Node → Row} {l : Labels} {q : Queue} {a b : ℕ}
    (x : Run g l q a) (y : Run g l q b) : a = b := by
  induction x generalizing b with
  | done => cases y; rfl
  | step h _ ih =>
    cases y with
    | step z r =>
      rw [h] at z
      cases z
      rw [ih r]

theorem fan_mem (d : ℕ) (x : Node) :
    x ∈ (fan d).map Prod.fst ↔ ∃ i < d, x = leaf i := by
  induction d with
  | zero => simp [fan]
  | succ d ih =>
    simp only [fan,List.map_cons,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,hi,e⟩)
      · exact ⟨d,by omega,e⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases h : i = d
      · exact .inl (h ▸ e)
      · exact .inr ⟨i,by omega,e⟩

theorem spine_mem (r : ℕ) (x : Node) :
    x ∈ spine r ↔ ∃ i ≤ r, x = chain i := by
  induction r with
  | zero => simp [spine]
  | succ r ih =>
    simp only [spine,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,hi,e⟩)
      · exact ⟨r+1,by omega,e⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases h : i = r+1
      · exact .inl (h ▸ e)
      · exact .inr ⟨i,by omega,e⟩

theorem distinct (r d : ℕ) : (vertices r d).Nodup := by
  have f : ((fan d).map Prod.fst).Nodup := by
    induction d with
    | zero => simp [fan]
    | succ d ih => simp [fan,fan_mem,ih]
  induction r with
  | zero => simp [vertices,spine,fan_mem,f]
  | succ r ih =>
    change (chain (r+1)::vertices r d).Nodup
    rw [List.nodup_cons]
    exact ⟨by simp [vertices,spine_mem,fan_mem],ih⟩

theorem closed (r d : ℕ) (x y : Node) (w : ℕ) (hx : x ∈ vertices r d)
    (e : (y,w) ∈ graph d x) : y ∈ vertices r d := by
  simp only [vertices,List.mem_append,List.mem_cons,spine_mem,fan_mem] at hx
  rcases hx with ⟨i,le,rfl⟩|rfl|⟨i,_,rfl⟩
  · cases i with
    | zero => simp [graph] at e; simp [vertices,e.1]
    | succ i =>
      simp [graph] at e
      rcases e with e|e
      · simp [vertices,e.1]
      · apply List.mem_append_left
        exact (spine_mem _ _).mpr ⟨i,by omega,e.1⟩
  · apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(y,w),e,rfl⟩)
  · contradiction

end AlgorithmAnalysis.QueuePaths
