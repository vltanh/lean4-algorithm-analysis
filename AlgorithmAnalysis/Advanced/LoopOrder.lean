module
public import AlgorithmAnalysis.Graphs.Paths.Closure
public import Mathlib.Tactic.Ring

/-! In-place loop permutations of Floyd–Warshall.
After Hide, Kumabe and Maehara (2019), arXiv:1904.01210.
A ranked derivation makes the order of available shortcuts explicit.
False denotes IJK and true denotes IKJ. -/
@[expose] public section
namespace AlgorithmAnalysis.LoopOrder
open Closure
variable {n : ℕ} {g : Input n} {d : Matrix n} {x y p : Fin n} {z : ℤ}

def Safe (g : Input n) := ∀ i c, Walk g i i c → 0 ≤ c

theorem initial (g : Input n) : Attains g (init g) := by
  intro i j k h
  simp only [init,cache_at,better_iff] at h
  rcases h with a|a
  · split at a
    next e => subst j; exact ⟨0,a,.nil i⟩
    next => contradiction
  · cases b : g i j with
    | none => rw [b] at a; contradiction
    | some w => rw [b] at a; exact ⟨w,a,.arc b⟩

inductive Span (d : Matrix n) : ℕ → Fin n → Fin n → ℤ → Prop
  | base {r i j z} (a : le (d i j) z) : Span d r i j z
  | join {r i j k a b z} (low : k.val < r)
      (left : Span d k.val i k a) (right : Span d k.val k j b) (w : a+b ≤ z) :
      Span d r i j z

theorem span (safe : Safe g) (h : ∃ w ≤ z, Walk g x y w) :
    Span (init g) n x y z := by
  have build (l : List (Fin n)) (sorted : l.Pairwise (· < ·)) (r : ℕ)
      (cap : ∀ k ∈ l, k.val < r) (x y : Fin n) (z : ℤ)
      (h : le (l.foldl step (init g) x y) z) : Span (init g) r x y z := by
    induction l using List.reverseRecOn generalizing r x y z with
    | nil => exact .base h
    | append_singleton l k ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,splitStep] at h
      obtain ⟨q,_,m⟩ := List.pairwise_append.mp sorted
      have small (i : Fin n) (hi : i ∈ l) : i.val < k.val := m i hi k (by simp)
      rcases h with e|⟨u,v,a,b,w|bad⟩
      · exact ih q r (fun i hi => cap _ (List.mem_append_left _ hi)) _ _ _ e
      · exact .join (cap k (by simp)) (ih q _ small _ _ _ a) (ih q _ small _ _ _ b) w
      · obtain ⟨c,u,w⟩ := (fold_spec l (initial g)).1 _ _ _ bad
        have := safe _ _ w
        omega
  have a := (verified g x y z).mpr h
  rw [table_eq] at a
  exact build _ (List.pairwise_lt_finRange n) n (fun k _ => k.isLt) x y z a

def update (d : Table n) (i j k : Fin n) : Table n :=
  d.set i.val (d[i].set j.val (better d[i][j] (add d[i][k] d[k][j])))

theorem changed (d : Table n) (i j k x y : Fin n) :
    read (update d i j k) x y =
    if i=x ∧ j=y then better (read d i j) (add (read d i k) (read d k j))
    else read d x y := by
  by_cases e : i=x
  · subst i; by_cases f : j=y <;> simp [update,Closure.read,Vector.getElem_set, *]; grind
  · have z : i.val ≠ x.val := fun t => e (Fin.ext t)
    simp [update,Closure.read,z,e]

def code (i a b : Fin n) := n*(n*i.val+a.val)+b.val

variable [NeZero n]

def digit (u : ℕ) : Fin n := ⟨u%n,Nat.mod_lt _ (NeZero.pos _)⟩

def atTime (mode : Bool) (d : Table n) (u : ℕ) : Table n :=
  let i : Fin n := digit (u/n/n)
  let a : Fin n := digit (u/n)
  let b : Fin n := digit u
  if mode then update d i b a else update d i a b

def state (mode : Bool) (d : Matrix n) : ℕ → Table n
  | 0 => build d
  | t+1 => atTime mode (state mode d t) t

def pass (mode : Bool) (d : Matrix n) := read (state mode d (n^3))

theorem locate (mode : Bool) (d : Table n) (i a b : Fin n) :
    atTime mode d (code i a b) = if mode then update d i b a else update d i a b := by
  simp [atTime,code,digit,Nat.mul_add_div (NeZero.pos n),Nat.div_eq_of_lt b.isLt,
    Nat.div_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt i.isLt]


def At (mode : Bool) (d : Matrix n) (t : ℕ) (x y : Fin n) (z : ℤ) :=
  le (read (state mode d t) x y) z

def clock (x : Fin n) (a : ℕ) := n*(n*x.val+a)
variable {m : Bool} {u v : ℕ} {a b : ℤ}

omit [NeZero n] in
theorem earlier {i j : Fin n} {h k : ℕ} (lt : i.val < j.val) (e : h ≤ n) :
    clock i h ≤ clock j k := by
  have t := Nat.mul_le_mul_left n lt
  rw [Nat.mul_succ] at t
  exact Nat.mul_le_mul_left _ (by omega)

omit [NeZero n] in
theorem within {i : Fin n} {h k : ℕ} (e : h ≤ k) :
    clock i h ≤ clock i k := Nat.mul_le_mul_left _ (Nat.add_le_add_left e _)

omit [NeZero n] in
theorem last {i : Fin n} {k : ℕ} (e : k ≤ n) : clock i k ≤ n^3 := by
  have t := Nat.mul_le_mul_left n i.isLt
  rw [Nat.mul_succ] at t
  unfold clock
  rw [show n^3=n*(n*n) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem later (e : At m d u x y z) (lt : u ≤ v) : At m d v x y z := by
  induction v, lt using Nat.le_induction with
  | base => exact e
  | succ v _ ih =>
    unfold At at *
    have h (i j k : Fin n) : le (read (update (state m d v) i j k) x y) z := by
      rw [changed]
      split
      next a =>
        obtain ⟨rfl,rfl⟩ := a
        exact (better_iff _ _ _).mpr (.inl ih)
      next => exact ih
    rw [state,atTime]
    dsimp only
    split <;> exact h _ _ _

theorem load (e : le (d x y) z) : At m d v x y z := by
  apply later (u := 0) _ (Nat.zero_le _)
  simpa [At,state] using e

theorem retain (m : Bool) (e : le (d x y) z) : le (pass m d x y) z := load e

theorem combine (mode : Bool) (q : Fin n) (eq : q = if mode then p else y)
    (e : At mode d (clock x q.val) x p a) (f : At mode d (clock x q.val) p y b)
    (w : a+b ≤ z) : At mode d (clock x (q.val+1)) x y z := by
  let c := if mode then y else p
  have h : clock x q.val ≤ code x q c := Nat.le_add_right _ _
  have t : code x q c + 1 ≤ clock x (q.val+1) := by
    unfold clock code
    rw [← Nat.add_assoc, Nat.mul_succ]
    omega
  have aa := later e h
  have bb := later f h
  apply later _ t
  unfold At at *
  have go : atTime mode (state mode d (code x q c)) (code x q c) =
      update (state mode d (code x q c)) x y p := by
    rw [locate]
    subst q
    cases mode <;> rfl
  rw [state,go,changed,ite_eq_left ⟨rfl,rfl⟩,better_iff,add_iff]
  exact .inr ⟨_,_,aa,bb,w⟩

theorem sound (mode : Bool) (h : Attains g d) : Attains g (pass mode d) := by
  suffices ∀ t, Attains g (read (state mode d t)) from this _
  intro t
  induction t with
  | zero => simpa [state]
  | succ t ih =>
    have u (i j k : Fin n) : Attains g (read (update (state mode d t) i j k)) := by
      intro x y z e
      rw [changed] at e
      split at e
      · rw [better_iff,add_iff] at e
        rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        rcases e with v|⟨a,b,p,q,w⟩
        · exact ih _ _ _ v
        obtain ⟨c,v,p⟩ := ih _ _ _ p
        obtain ⟨e,f,q⟩ := ih _ _ _ q
        exact ⟨c+e,by omega,.join p q⟩
      · exact ih _ _ _ e
    rw [state,atTime]
    dsimp only
    split <;> exact u _ _ _


theorem ikj {r : ℕ} (s : Span d r x y z) :
    (r ≤ x.val → At true d (clock x r) x y z) ∧
    At true (pass true d) (clock x r) x y z := by
  induction s with
  | base a => exact ⟨fun _ => load a,load (retain _ a)⟩
  | @join r i j k a b c low _ _ w l h =>
    have u := h.1 le_rfl
    refine ⟨fun e => ?_,?_⟩
    · have lt : k.val < i.val := low.trans_le e
      exact later (combine true k rfl (l.1 lt.le) (later u (earlier lt k.isLt.le)) w)
        (within low)
    · exact later (combine true k rfl l.2 (load (later u (last k.isLt.le))) w) (within low)

theorem ijk {r : ℕ} (s : Span d r x y z) :
    (r ≤ x.val → r ≤ y.val → At false d (clock x (y.val+1)) x y z) ∧
    ((r ≤ x.val ∨ r ≤ y.val) →
      At false (pass false d) (clock x (y.val+1)) x y z) ∧
    At false (pass false (pass false d)) (clock x (y.val+1)) x y z := by
  induction s with
  | base a => exact ⟨fun _ _ => load a,fun _ => load (retain _ a),load (retain _ (retain _ a))⟩
  | @join r i j k a b c low _ _ w l h =>
    refine ⟨fun u v => ?_,?_,?_⟩
    · have ki := low.trans_le u
      have kj := low.trans_le v
      exact combine false j rfl (later (l.1 ki.le le_rfl) (within kj))
        (later (h.1 le_rfl kj.le) (earlier ki j.isLt)) w
    · rintro (u|v)
      · have ki := low.trans_le u
        exact combine false j rfl (load (later (l.1 ki.le le_rfl) (last k.isLt)))
          (later (h.2.1 (.inl le_rfl)) (earlier ki j.isLt)) w
      · have kj := low.trans_le v
        exact combine false j rfl (later (l.2.1 (.inr le_rfl)) (within kj))
          (load (later (h.1 le_rfl kj.le) (last j.isLt))) w
    · exact combine false j rfl (load (later (l.2.1 (.inr le_rfl)) (last k.isLt)))
        (load (later (h.2.1 (.inl le_rfl)) (last j.isLt))) w

def twice (g : Input n) := pass true (pass true (init g))
def thrice (g : Input n) := pass false (pass false (pass false (init g)))

theorem exact (safe : Safe g) (x y : Fin n) (z : ℤ) :
    (le (twice g x y) z ↔ ∃ w ≤ z, Walk g x y w) ∧
    (le (thrice g x y) z ↔ ∃ w ≤ z, Walk g x y w) := by
  have a := sound true (sound true (initial g))
  have b := sound false (sound false (sound false (initial g)))
  exact ⟨⟨a _ _ _,fun h => later (ikj (span safe h)).2 (last le_rfl)⟩,
    ⟨b _ _ _,fun h => later (ijk (span safe h)).2.2 (last y.isLt)⟩⟩


def unitGraph (l : List (ℕ × ℕ)) (n : ℕ) : Input n :=
  fun i j => if (i.val,j.val) ∈ l then some 1 else none

omit [NeZero n] in
theorem unit_safe (l : List (ℕ × ℕ)) : Safe (unitGraph l n) := by
  suffices ∀ i j z, Walk (unitGraph l n) i j z → 0 ≤ z from fun i c => this i i c
  intro i j z w
  induction w with
  | nil => exact le_rfl
  | arc h => unfold unitGraph at h; split at h <;> simp_all; omega
  | join _ _ u v => exact add_nonneg u v

def small := unitGraph [(0,2),(2,1),(1,3)] 4
def large := unitGraph [(0,1),(1,3),(3,2),(2,5),(5,6),(6,4)] 7


/-- Earliest possible arrival times form a small certificate of failure.
Checking each of the scheduled triples is independent. -/
abbrev Release (n : ℕ) := Fin n → Fin n → ℕ
def released (r : Release n) (t : ℕ) (d : Matrix n) :=
  ∀ i j z, le (d i j) z → r i j ≤ t

def permit (r : Release n) (t : ℕ) (i j k : Fin n) :=
  decide (r i k ≤ t ∧ r k j ≤ t → r i j ≤ t+1)

def check (m : Bool) (r : Release n) (u : ℕ) (v : Fin (n^3)) :=
  let i := digit (n := n) (v.val/n/n)
  let a := digit (n := n) (v.val/n)
  let b := digit (n := n) v.val
  if m then permit r (u+v.val) i b a else permit r (u+v.val) i a b

omit [NeZero n] in
theorem certify {l : List (ℕ × ℕ)} (r : Release n)
    (h : ∀ i j, (i=j ∨ (i.val,j.val) ∈ l) → r i j = 0) :
    released r 0 (init (unitGraph l n)) := by
  intro i j z e
  by_cases t : i=j ∨ (i.val,j.val) ∈ l
  · exact (h i j t).le
  simp only [not_or] at t
  simp [init,unitGraph,t.1,t.2,better,le] at e

theorem release_pass (mode : Bool) (r : Release n) (u : ℕ) (h : released r u d)
    (ok : ∀ v, check mode r u v = true) : released r (u+n^3) (pass mode d) := by
  suffices ∀ t ≤ n^3, released r (u+t) (read (state mode d t)) from this _ le_rfl
  intro t
  induction t with
  | zero => simpa [state] using h
  | succ t ih =>
    intro lt
    have p := ih (by omega)
    have g (i j k : Fin n) (go : permit r (u+t) i j k = true) :
        released r (u+(t+1)) (read (update (state mode d t) i j k)) := by
      intro x y w e
      have step := of_decide_eq_true (show decide
        (r i k ≤ u+t ∧ r k j ≤ u+t → r i j ≤ u+t+1) = true from go)
      rw [changed] at e
      split at e
      next eq =>
        obtain ⟨rfl,rfl⟩ := eq
        rw [better_iff,add_iff] at e
        rcases e with b|⟨a,b,l,h,_⟩
        · exact Nat.le_succ_of_le (p _ _ _ b)
        · exact step ⟨p _ _ _ l,p _ _ _ h⟩
      next => exact Nat.le_succ_of_le (p _ _ _ e)
    rw [state,atTime]
    have z := ok ⟨t,lt⟩
    cases mode <;> exact g _ _ _ z

def cert4 (x y : Fin 4) :=
  ([[0,10,0,65],[65,0,65,0],[65,0,0,40],[65,65,65,0]][x.val]?.getD [])[y.val]?.getD 65

def cert7 (x y : Fin 7) :=
  ([[0,0,359,23,687,380,387],[687,0,67,0,426,87,97],
    [687,687,0,687,475,0,146],[687,687,0,0,521,185,192],
    [687,687,687,687,0,687,687],[687,687,687,687,280,0,0],
    [687,687,687,687,0,687,0]][x.val]?.getD [])[y.val]?.getD 687

set_option maxRecDepth 5000 in
set_option maxHeartbeats 300000 in
theorem two_needed : Safe small ∧ (∀ w, ¬ le (pass true (init small) 0 3) w) ∧
    le (twice small 0 3) 3 := by
  have h : released cert4 0 (init small) := certify cert4 (by decide +kernel)
  have p := release_pass true cert4 0 h (by decide +kernel)
  refine ⟨unit_safe _,fun w t => ?_,(exact (g := small) (unit_safe _) 0 3 3).1.mpr ⟨3,le_rfl,?_⟩⟩
  · exact (by decide : ¬ (65:ℕ) ≤ 64) (p 0 3 w t)
  exact Walk.join (a := 1) (b := 2) (p := 2) (.arc rfl)
    (.join (a := 1) (b := 1) (p := 1) (.arc rfl) (.arc rfl))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 300000 in
theorem three_needed : Safe large ∧ (∀ w, ¬ le (pass false (pass false (init large)) 0 4) w) ∧
    le (thrice large 0 4) 6 := by
  have h : released cert7 0 (init large) := certify cert7 (by decide +kernel)
  have p := release_pass false cert7 0 h (by decide +kernel)
  have q := release_pass false cert7 (0+7^3) p (by decide +kernel)
  refine ⟨unit_safe _,fun w t => ?_,(exact (g := large) (unit_safe _) 0 4 6).2.mpr ⟨6,le_rfl,?_⟩⟩
  · exact (by decide : ¬ (687:ℕ) ≤ 686) (q 0 4 w t)
  exact Walk.join (a := 1) (b := 5) (p := 1) (.arc rfl)
    (.join (a := 1) (b := 4) (p := 3) (.arc rfl)
    (.join (a := 1) (b := 3) (p := 2) (.arc rfl)
    (.join (a := 1) (b := 2) (p := 5) (.arc rfl)
    (.join (a := 1) (b := 1) (p := 6) (.arc rfl) (.arc rfl)))))

end AlgorithmAnalysis.LoopOrder
