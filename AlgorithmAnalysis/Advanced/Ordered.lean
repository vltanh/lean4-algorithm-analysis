module
public import AlgorithmAnalysis.Graphs.Paths.AllPairs
public import AlgorithmAnalysis.DataStructures.SegmentTree
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-! Johnson's algorithm with a tournament on vertex slots.
An absent slot differs from an active vertex with infinite label.
Each arc recomputes one root path, even on a failed relaxation. -/
@[expose] public section
namespace AlgorithmAnalysis.Ordered
open SegmentTree Setting Closure
variable {n : ℕ}

abbrev Label := WithTop ℤ
abbrev Item (n : ℕ) := Label × Fin n
structure Key (n : ℕ) where
  val : Option (Item n)

def better (x y : Key n) : Key n :=
  match x.val,y.val with
  | none,_ => y
  | _,none => x
  | some a,some b => if a.1 ≤ b.1 then x else y

instance : Monoid (Key n) where
  mul := better
  one := ⟨none⟩
  mul_one x := by rcases x with ⟨_|a⟩ <;> rfl
  one_mul x := by rfl
  mul_assoc x y z := by
    change better (better x y) z = better x (better y z)
    rcases x with ⟨_|a⟩ <;> rcases y with ⟨_|b⟩ <;> rcases z with ⟨_|c⟩ <;>
      simp [better] <;> grind [better]

def Best (r : Key n) (xs : List (Key n)) :=
  (r.val = none ∨ r ∈ xs) ∧
  ∀ a : Item n, (⟨some a⟩ : Key n) ∈ xs → ∃ b, r.val = some b ∧ b.1 ≤ a.1

theorem winner (xs : List (Key n)) : Best xs.prod xs := by
  induction xs with
  | nil => exact ⟨.inl rfl,by simp⟩
  | cons x xs ih =>
    rw [List.prod_cons]
    change Best (better x xs.prod) _
    obtain ⟨m,h⟩ := ih
    generalize xs.prod = w at *
    rcases x with ⟨_|a⟩ <;> rcases w with ⟨_|b⟩ <;>
      simp only [Best,better,List.mem_cons,Key.mk.injEq] at * <;> grind

structure Store (n : ℕ) where
  d : Fin n → Label
  active : Fin n → Bool
  t : Tree (Key n)

def cell (d : Fin n → Label) (live : Fin n → Bool) (i : ℕ) : Key n :=
  if h : i < n then
    if live ⟨i,h⟩ then ⟨some (d ⟨i,h⟩,⟨i,h⟩)⟩ else 1
  else 1

structure Sound (h : ℕ) (s : Store n) (q : List (Fin n)) : Prop where
  room : n ≤ 2^h
  valid : Valid h s.t
  live : ∀ y, s.active y = true ↔ y ∈ q
  entry : ∀ i (l : i < (values s.t).length),
    (values s.t)[i] = cell s.d s.active i

def start (h : ℕ) (G : System n ℤ) :=
  (build (cell G.seed (fun _ => true)) h 0).map fun t =>
    Store.mk G.seed (fun _ => true) t

theorem initial (h : ℕ) (G : System n ℤ) (ok : n ≤ 2^h) :
    Sound h (start h G).value (List.finRange n) ∧ (start h G).cost = 2^h-1 := by
  obtain ⟨v,l,c⟩ := build_spec (cell G.seed (fun _ => true)) h 0
  refine ⟨⟨ok,v,by simp [start,Measured.map],?_⟩,c⟩
  simp [start,Measured.map,l,List.getElem_range']

variable {h : ℕ} {s : Store n} {q : List (Fin n)}

theorem smallest (H : Sound h s q) (pos : q ≠ []) :
    ∃ b x, (read s.t).val = some (b,x) ∧ x ∈ q ∧ ∀ y ∈ q, s.d x ≤ s.d y := by
  obtain ⟨sz,w⟩ := valid_spec h s.t H.valid
  obtain ⟨m,p⟩ := winner (values s.t)
  rw [←w] at m p
  have a (y : Fin n) (l : y ∈ q) :
      (⟨some (s.d y,y)⟩ : Key n) ∈ values s.t := by
    have r : y.val < (values s.t).length := sz.symm ▸ y.isLt.trans_le H.room
    exact List.mem_iff_getElem.mpr ⟨y.val,r,by rw [H.entry]; simp [cell,(H.live y).mpr l]⟩
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ pos
  obtain ⟨⟨b,x⟩,e,_⟩ := p _ (a u hu)
  obtain ⟨i,l,g⟩ := List.mem_iff_getElem.mp (m.resolve_left (by simp [e]))
  have k := congrArg Key.val ((H.entry i l).symm.trans g)
  rw [e] at k
  unfold cell at k
  split at k
  · split at k
    · next r z =>
      simp only [Option.some.injEq,Prod.mk.injEq] at k
      obtain ⟨rfl,rfl⟩ := k
      refine ⟨_,_,e,(H.live _).mp z,fun y hy => ?_⟩
      obtain ⟨v,t,d⟩ := p _ (a y hy)
      cases e.symm.trans t
      exact d
    · contradiction
  · contradiction

def write (h : ℕ) (s : Store n) (i : Fin n) (d : Fin n → Label)
    (live : Fin n → Bool) :=
  (SegmentTree.set (cell d live i) h s.t i).map fun t => Store.mk d live t

theorem replacement (H : Sound h s q) (i : Fin n) (d : Fin n → Label)
    (live : Fin n → Bool) (p : List (Fin n)) (m : ∀ y, live y = true ↔ y ∈ p)
    (eq : ∀ y, y ≠ i → d y = s.d y ∧ live y = s.active y) :
    Sound h (write h s i d live).value p ∧ (write h s i d live).cost = h := by
  obtain ⟨v,l,c⟩ := set_spec h s.t H.valid (cell d live i) i
  rw [ite_eq_left (i.isLt.trans_le H.room)] at c
  refine ⟨⟨H.room,v,m,?_⟩,c⟩
  simp only [write,Measured.map,l,List.length_set,List.getElem_set]
  intro j a
  split
  · next e => rw [e]
  next e =>
    rw [H.entry]
    unfold cell
    split
    · next r =>
      obtain ⟨x,y⟩ := eq ⟨j,r⟩ (fun z => e (by simpa [eq_comm] using congrArg Fin.val z))
      rw [x,y]
    · rfl

def pop (h : ℕ) (s : Store n) (x : Fin n) :=
  write h s x s.d (Function.update s.active x false)

theorem removed (H : Sound h s q) (x : Fin n) (u : q.Nodup) :
    Sound h (pop h s x).value (q.erase x) ∧ (pop h s x).cost = h := by
  apply replacement H
  · intro y
    by_cases e : y=x
    · subst y; simp [u.not_mem_erase]
    · simp [e,List.mem_erase_of_ne e,H.live]
  · intro y e; simp [e]

def send (G : System n ℤ) (h : ℕ) (x : Fin n) :
    Store n → List (Fin n) → Measured SegmentTree.Event (Store n)
  | s, [] => .pure s
  | s, y::ys =>
    (write h s y (relax G x s.d y) s.active).bind fun u => send G h x u ys

theorem sent (G : System n ℤ) (x : Fin n) (l : List (Fin n)) (H : Sound h s q) :
    let z := send G h x s l
    Sound h z.value q ∧ z.value.d = l.foldl (relax G x) s.d ∧ z.cost = l.length*h := by
  induction l generalizing s with
  | nil => exact ⟨H,rfl,by simp [send,Measured.pure]⟩
  | cons y l ih =>
    obtain ⟨a,b⟩ := replacement H y (relax G x s.d y) s.active q H.live
      (fun t e => by simp [Setting.relax,e])
    obtain ⟨v,r,c⟩ := ih a
    refine ⟨v,r,?_⟩
    simp only [send,Measured.bind,b,c,List.length_cons,Nat.succ_mul,Nat.add_comm]

def drain (G : System n ℤ) (h : ℕ) : ℕ → Store n → Measured SegmentTree.Event (Fin n → Label)
  | 0,s => .pure s.d
  | k+1,s =>
    match (read s.t).val with
    | none => .pure s.d
    | some (_,x) =>
      (pop h s x).bind fun u =>
      (send G h x u (G.row x)).bind fun v => drain G h k v

def arcsLeft (G : System n ℤ) (p : List (Fin n)) := (p.map fun y => (G.row y).length).sum

theorem settled (G : System n ℤ) (safe : Safe G) (k : ℕ) (H : Sound h s q)
    (I : Invariant G q s.d) (u : q.Nodup) (sz : q.length=k) :
    let z := drain G h k s
    (∀ t, ExactAt G z.value t) ∧ z.cost = (k+arcsLeft G q)*h := by
  induction k generalizing s q with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp sz
    exact ⟨fun t => ⟨I.attained t,I.final t (by simp)⟩,by simp [drain,arcsLeft,Measured.pure]⟩
  | succ k ih =>
    obtain ⟨b,x,e,m,l⟩ := smallest H (by intro a; simp [a] at sz)
    obtain ⟨a,c⟩ := removed H x u
    obtain ⟨v,r,d⟩ := sent G x (G.row x) a
    have J : Invariant G (q.erase x) (send G h x (pop h s x).value (G.row x)).value.d := by
      rw [r]; exact I.advance safe l
    obtain ⟨f,t⟩ := ih v J (u.erase x) (by simp [List.length_erase_of_mem m,sz])
    have len : arcsLeft G q = (G.row x).length + arcsLeft G (q.erase x) :=
      ((List.perm_cons_erase m).map (fun y => (G.row y).length)).sum_eq
    simp only [drain,e,Measured.bind]
    exact ⟨f,by rw [c,d,t,len]; ring⟩

open Bounds AllPairs

def solve (G : System n ℤ) :=
  (start (Nat.clog 2 n) G).bind (drain G (Nat.clog 2 n) n)

def fee (n m : ℕ) :=
  let h := Nat.clog 2 n
  2^h-1 + (n+m)*h

theorem padded (n : ℕ) : 2^Nat.clog 2 n - 1 ≤ 2*n := by
  by_cases u : 1 < n
  · have a := Nat.pow_pred_clog_lt_self 2 u
    cases e : Nat.clog 2 n with
    | zero => simp
    | succ k =>
      rw [e,Nat.pred_succ] at a
      rw [pow_succ]
      omega
  · rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> decide

theorem single (G : System n ℤ) (safe : Safe G) :
    solve G = ⟨(Setting.search G (fun _ => false)).value,
      fee n (arcsLeft G (List.finRange n))⟩ := by
  obtain ⟨v,c⟩ := initial _ G (Nat.le_pow_clog (by decide : 1 < 2) n)
  obtain ⟨a,b⟩ := settled G safe n v (Invariant.start G) (List.nodup_finRange n)
    (List.length_finRange)
  rw [solve,Measured.bind,Measured.mk.injEq]
  exact ⟨funext fun t => (a t).unique ((all_spec G safe).2 t),by rw [c,b]; rfl⟩

def oneRow (g : Input n) (p : Fin n → ℤ) (s : Fin n) :=
  (solve (heuristic g s (fun x => -p x))).map fun d =>
    cache fun t => tagged ((d t).map (· - (-p t)))

theorem reduced (g : Input n) (p : Fin n → ℤ) (ok : feasible g p) (s : Fin n) :
    oneRow g p s = ⟨floyd g s,fee n (arcCount g)⟩ := by
  rw [oneRow,single _ (heuristic_safe s ((consistent_iff_feasible g p).mpr ok))]
  rw [Measured.map,Measured.mk.injEq]
  exact ⟨congrArg Measured.value (source_exact g p ok s),rfl⟩

def allRows (g : Input n) (p : Fin n → ℤ) := Measured.tabulate (oneRow g p)

theorem matrix (g : Input n) (p : Fin n → ℤ) (ok : feasible g p) :
    allRows g p = ⟨floyd g,n * fee n (arcCount g)⟩ := by
  change Measured.mk (allRows g p).value (allRows g p).cost = _
  simp [allRows,reduced g p ok]

def ordered (g : Input n) : Joint Phase (Option (Matrix n)) :=
  (Joint.atEvent Phase.scan (prepare g)).bind fun p =>
    (Joint.atEvent Phase.check (AllPairs.check g p)).bind fun ok =>
      if ok then (Joint.atEvent Phase.search (allRows g p)).map some
      else Joint.pure none

theorem exact (g : Input n) :
    (ordered g).value = (AllPairs.johnson g).value ∧
    (ordered g).cost .scan = (n-1)*arcCount g ∧
    (ordered g).cost .check = arcCount g ∧
    (ordered g).cost .search =
      if feasible g (potential g) then n*fee n (arcCount g) else 0 := by
  simp only [ordered,prepare_exact,Joint.atEvent,Joint.bind,check_exact,johnson_exact]
  by_cases ok : feasible g (potential g)
  · simp [ok,matrix g _ ok,Joint.map]
  · simp [ok,Joint.pure]

theorem success (g : Input n) (r : Matrix n) :
    (ordered g).value = some r ↔ (∀ x c, Walk g x x c → 0 ≤ c) ∧ r = floyd g := by
  rw [(exact g).1,johnson_some_iff]

theorem negative (g : Input n) :
    (ordered g).value = none ↔ ∃ x c, Walk g x x c ∧ c < 0 := by
  rw [(exact g).1,(johnson_spec g).2.2.1]

end AlgorithmAnalysis.Ordered
