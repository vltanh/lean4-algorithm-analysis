module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Retrograde analysis with draws

A play that never reaches a terminal vertex is drawn. A resolved vertex
notifies each predecessor once per incoming arc. A losing successor
immediately gives a winning move. If every successor has reported a
win, the predecessor loses. Parallel arcs retain their multiplicity.
-/

@[expose] public section
namespace AlgorithmAnalysis.Retrograde

abbrev V (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := V n × V n
abbrev Edges (n : ℕ) := List (Edge n)
variable {n : ℕ} {x y u v : V n} {es todo : Edges n} {k r : ℕ}

inductive Outcome where | win | loss | draw
  deriving DecidableEq, Repr

/-- A higher stamp means the decision was made earlier. -/
inductive Mark (n : ℕ) where
  | win (move : V n) (stamp : ℕ)
  | loss (stamp : ℕ)
  | wait (count : ℕ)
  deriving DecidableEq, Repr

def Mark.outcome : Mark n → Outcome
  | .win .. => .win
  | .loss .. => .loss
  | .wait .. => .draw

def Mark.time : Mark n → ℕ
  | .win _ i | .loss i => i
  | .wait _ => 0

abbrev Labels (n : ℕ) := Vector (Mark n) n
abbrev Incoming (n : ℕ) := Vector (Edges n) n

def degree (xs : Edges n) (u : V n) := xs.countP (fun e => e.1 == u)
def incoming (xs : Edges n) (v : V n) := xs.filter (fun e => e.2 == v)

structure Index (n : ℕ) where
  count : Vector ℕ n
  pred : Incoming n

inductive Work where | step

def index : Edges n → Measured Work (Index n)
  | [] => .pure ⟨Vector.replicate n 0,Vector.replicate n []⟩
  | (x,y)::xs => (index xs).bind fun g =>
    .tick _ ⟨g.count.set x (g.count[x]+1),g.pred.set y ((x,y)::g.pred[y])⟩

theorem index_spec (es : Edges n) :
    let z := index es
    z.cost = es.length ∧ (∀ x : V n, z.value.count[x] = degree es x) ∧
      ∀ x : V n, z.value.pred[x] = incoming es x := by
  induction es with
  | nil => simp [index,Measured.pure,degree,incoming]
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨cost,c,p⟩ := ih
    simp only [index,Measured.bind,Measured.tick,cost,List.length_cons,true_and]
    constructor
    · intro u
      by_cases eq : x = u
      · subst u; simp [degree,c]
      · simpa [degree,eq,Fin.ext_iff.symm,beq_eq_false_iff_ne.mpr eq] using c u
    · intro v
      by_cases eq : y = v
      · subst v; simp [incoming,p]
      · simpa [incoming,eq,Fin.ext_iff.symm,beq_eq_false_iff_ne.mpr eq] using p v

def initial (m : ℕ) (d : Vector ℕ n) : Labels n :=
  Vector.ofFn fun x => if d[x] = 0 then .loss (m+1) else .wait d[x]

def reserve (es : Edges n) (t : Labels n) :=
  es.filter (fun e => t[e.2].outcome == .draw)

def pending (es : Edges n) (t : Labels n) :=
  es.filter (fun e => !(t[e.2].outcome == .draw))

/-- A notification from y arrives at an unresolved predecessor with r moves pending. -/
def react (t : Labels n) (y : V n) (r k : ℕ) : Mark n :=
  if t[y].outcome = .loss then .win y (k+1)
  else if r = 1 then .loss (k+1)
  else .wait (r-1)

def learn (g : Incoming n) (t : Labels n) (x : V n) (z : Mark n) (todo : Edges n) :=
  (t.set x z, if z.outcome = .draw then todo else g[x]++todo)

def step (g : Incoming n) (t : Labels n) (x y : V n) (k : ℕ) (todo : Edges n) :=
  match t[x] with
  | .wait r => learn g t x (react t y r k) todo
  | _ => (t,todo)

def run (g : Incoming n) : ℕ → Labels n → Edges n → Measured Work (Labels n)
  | 0,t,_ | _+1,t,[] => .pure t
  | k+1,t,(x,y)::todo =>
    let s := step g t x y k todo
    let z := run g k s.1 s.2
    ⟨z.value,z.cost+1⟩

variable {t t' : Labels n} {g : Incoming n} {z : Mark n}

def Extends (t t' : Labels n) := ∀ x : V n, t[x].outcome ≠ .draw → t'[x] = t[x]

theorem set_label (x u : V n) (t : Labels n) (z : Mark n) :
    (t.set x z)[u] = if x = u then z else t[u] := by
  simp [Vector.getElem_set,Fin.ext_iff]

theorem extend (e : t[x] = .wait r) (z : Mark n) : Extends t (t.set x z) := by
  intro u d
  have ne : x ≠ u := by rintro rfl; exact d (by rw [e]; rfl)
  rw [set_label,ite_eq_right ne]

theorem unlock (e : t[x] = .wait r) (closed : z.outcome ≠ .draw) (es : Edges n) :
    (incoming es x ++ reserve es (t.set x z)).Perm (reserve es t) := by
  have parts := List.filter_append_perm (fun a : Edge n => a.2 == x) (reserve es t)
  have head : (reserve es t).filter (fun a => a.2 == x) = incoming es x := by
    rw [reserve,List.filter_filter,incoming]
    apply List.filter_congr
    intro a _
    by_cases eq : a.2 = x
    · simp [eq,e,Mark.outcome]
    · simp [beq_eq_false_iff_ne.mpr eq]
  have tail : (reserve es t).filter (fun a => !(a.2 == x)) = reserve es (t.set x z) := by
    rw [reserve,List.filter_filter,reserve]
    apply List.filter_congr
    intro a _
    rw [set_label]
    by_cases eq : a.2 = x
    · simp [eq,closed]
    · simp [Ne.symm eq,beq_eq_false_iff_ne.mpr eq]
  rwa [head,tail] at parts

theorem unlock_wait (e : t[x] = .wait r) (open' : z.outcome = .draw) (es : Edges n) :
    reserve es (t.set x z) = reserve es t := by
  apply List.filter_congr
  intro a _
  rw [set_label]
  split
  next same => subst x; rw [e,open']; rfl
  · rfl

theorem transfer (rows : ∀ x : V n, g[x] = incoming es x)
    (h : t[x] = .wait r) (z : Mark n) (todo : Edges n) :
    let s := learn g t x z todo
    (s.2 ++ reserve es s.1).Perm (todo ++ reserve es t) := by
  dsimp only [learn]
  split
  next draw => rw [unlock_wait h draw]
  next closed =>
    rw [rows,List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).trans ((unlock h closed es).append_left todo)

/-- The remaining edges are the pending notifications and those from
vertices whose outcomes have yet to be decided. -/
def Good (es : Edges n) (t : Labels n) (rest : Edges n) (k : ℕ) (x : V n) : Mark n → Prop
  | .win y j =>
    k < j ∧ j ≤ es.length+1 ∧ (x,y) ∈ es ∧ t[y].outcome = .loss ∧ j < t[y].time
  | .loss j =>
    k < j ∧ j ≤ es.length+1 ∧
      ∀ y, (x,y) ∈ es → t[y].outcome = .win ∧ j < t[y].time
  | .wait r =>
    0 < r ∧ degree rest x = r ∧
      ∀ y, (x,y) ∈ es → (x,y) ∈ rest ∨ t[y].outcome = .win

structure Valid (es : Edges n) (t : Labels n) (todo : Edges n) (k : ℕ) : Prop where
  good : ∀ x : V n, Good es t (todo ++ reserve es t) k x t[x]
  sent : ∀ e ∈ todo, e ∈ es ∧ t[e.2].outcome ≠ .draw
  budget : (todo ++ reserve es t).length = k

theorem Valid.earlier (h : Valid es t todo k) (v : V n) (known : t[v].outcome ≠ .draw) :
    k < t[v].time := by
  have a := h.good v
  cases e : t[v] <;> rw [e] at a known
  · exact a.1
  · exact a.1
  · exact False.elim (known rfl)

variable {rest next : Edges n}

theorem Good.transport (h : Good es t rest k x z) (ext : Extends t t')
    (perm : next.Perm rest) : Good es t' next k x z := by
  cases z with
  | win y j =>
    obtain ⟨a,b,edge,loss,lt⟩ := h
    rw [Good,ext y (by rw [loss]; decide)]
    exact ⟨a,b,edge,loss,lt⟩
  | loss j =>
    obtain ⟨a,b,all⟩ := h
    refine ⟨a,b,?_⟩
    intro y e
    have u := all y e
    rw [ext y (by rw [u.1]; decide)]
    exact u
  | wait d =>
    obtain ⟨p,c,all⟩ := h
    refine ⟨p,(perm.countP_eq _).trans c,?_⟩
    intro y e
    rcases all y e with m|win
    · exact .inl (perm.mem_iff.mpr m)
    · exact .inr (by rw [ext y (by rw [win]; decide),win])

theorem Good.skip (h : Good es t ((x,y)::rest) (k+1) u t[u])
    (other : x ≠ u ∨ t[u].outcome ≠ .draw) : Good es t rest k u t[u] := by
  cases e : t[u] <;> rw [e] at h other
  · exact ⟨Nat.lt_of_succ_lt h.1,h.2⟩
  · exact ⟨Nat.lt_of_succ_lt h.1,h.2⟩
  · have ne : x ≠ u := other.resolve_right (not_not.mpr rfl)
    obtain ⟨p,c,all⟩ := h
    refine ⟨p,?_,?_⟩
    · simpa [degree,beq_eq_false_iff_ne.mpr ne] using c
    · intro q edge
      simpa [Ne.symm ne] using all q edge

theorem degree_positive {u : V n} (h : (u,v) ∈ rest) : 0 < degree rest u :=
  List.countP_pos_iff.mpr ⟨_,h,by simp⟩

theorem Valid.process (h : Valid es t ((x,y)::todo) (k+1)) (wait : t[x] = .wait r)
    (le : k+1 ≤ es.length) :
    Good es t (todo ++ reserve es t) k x (react t y r k) := by
  have good := h.good x
  rw [wait,Good] at good
  obtain ⟨pos,count,all⟩ := good
  obtain ⟨edge,decided⟩ := h.sent _ (.head _)
  change t[y].outcome ≠ .draw at decided
  have earlier := h.earlier y decided
  have deg : degree (todo ++ reserve es t) x + 1 = r := by
    simpa [degree] using count
  rw [react]
  split
  next lost => exact ⟨by omega,by omega,edge,lost,earlier⟩
  next safe =>
    have win : t[y].outcome = .win := by
      cases eq : t[y].outcome <;> simp_all only [ne_eq,not_true_eq_false]
    have remains : ∀ v, (x,v) ∈ es → (x,v) ∈ todo ++ reserve es t ∨ t[v].outcome = .win := by
      intro v e
      rcases all v e with m|m
      · rcases List.mem_cons.mp m with eq|eq
        · cases eq; exact .inr win
        exact .inl eq
      · exact .inr m
    split
    next last =>
      refine ⟨by omega,by omega,?_⟩
      intro v e
      rcases remains v e with m|m
      · have := degree_positive m
        omega
      exact ⟨m,h.earlier v (by rw [m]; decide)⟩
    next more => exact ⟨by omega,by omega,remains⟩

def Rows (es : Edges n) (g : Incoming n) := ∀ x : V n, g[x] = incoming es x

theorem learn_sent (rows : Rows es g) (e : t[x] = .wait r) (z : Mark n)
    (sent : ∀ a ∈ todo, a ∈ es ∧ t[a.2].outcome ≠ .draw) :
    let s := learn g t x z todo
    ∀ a ∈ s.2, a ∈ es ∧ s.1[a.2].outcome ≠ .draw := by
  have old (a : Edge n) (h : a ∈ todo) : a ∈ es ∧ (t.set x z)[a.2].outcome ≠ .draw := by
    obtain ⟨m,d⟩ := sent a h
    exact ⟨m,by rw [extend e z _ d]; exact d⟩
  dsimp only [learn]
  split
  · exact old
  next closed =>
    intro a m
    rcases List.mem_append.mp m with h|h
    · rw [rows x,incoming,List.mem_filter] at h
      obtain ⟨mem,eq⟩ := h
      obtain rfl : a.2 = x := beq_iff_eq.mp eq
      exact ⟨mem,by rw [set_label,ite_eq_left rfl]; exact closed⟩
    · exact old _ h

theorem Valid.learned (h : Valid es t ((x,y)::todo) (k+1)) (rows : Rows es g)
    (wait : t[x] = .wait r) (le : k+1 ≤ es.length) :
    let s := learn g t x (react t y r k) todo
    Valid es s.1 s.2 k := by
  let z := react t y r k
  have perm := transfer rows wait z todo
  refine ⟨?_,learn_sent rows wait z (fun a m => h.sent a (.tail _ m)),?_⟩
  · intro v
    have local' : Good es t (todo ++ reserve es t) k v (t.set x z)[v] := by
      rw [set_label]
      split
      next same => subst v; exact h.process wait le
      next diff => exact (h.good v).skip (.inl diff)
    exact local'.transport (extend wait z) perm
  · have b := h.budget
    rw [List.cons_append,List.length_cons,Nat.succ.injEq] at b
    exact perm.length_eq.trans b

theorem Valid.ignore (h : Valid es t ((x,y)::todo) (k+1))
    (known : t[x].outcome ≠ .draw) : Valid es t todo k := by
  refine ⟨?_,fun a m => h.sent a (.tail _ m),?_⟩
  · intro u
    apply (h.good u).skip
    by_cases e : x = u
    · subst x; exact .inr known
    · exact .inl e
  · have b := h.budget
    rwa [List.cons_append,List.length_cons,Nat.succ.injEq] at b

theorem Valid.advance (h : Valid es t ((x,y)::todo) (k+1)) (rows : Rows es g)
    (le : k+1 ≤ es.length) :
    let s := step g t x y k todo
    Valid es s.1 s.2 k := by
  rw [step]
  cases e : t[x] with
  | wait r => exact h.learned rows e le
  | _ => exact h.ignore (by rw [e]; simp [Mark.outcome])

theorem seed (es : Edges n) :
    let t := initial es.length (index es).value.count
    Valid es t (pending es t) es.length := by
  let t := initial es.length (index es).value.count
  have perm : (pending es t ++ reserve es t).Perm es :=
    List.perm_append_comm.trans (List.filter_append_perm _ _)
  refine ⟨?_,?_,perm.length_eq⟩
  · intro u
    have tag : t[u] = if degree es u = 0 then .loss (es.length+1) else .wait (degree es u) := by
      unfold t initial
      have b : (index es).value.count[u.val] = degree es u := (index_spec es).2.1 u
      simp [b]
    change Good es t _ _ u t[u]
    rw [tag]
    split
    next sink =>
      exact ⟨by omega,Nat.le_refl _,fun y e => False.elim ((Nat.ne_of_gt (degree_positive e)) sink)⟩
    next live =>
      exact ⟨Nat.pos_of_ne_zero live,perm.countP_eq _,fun _ m => .inl (perm.mem_iff.mpr m)⟩
  · intro a m
    have p := List.mem_filter.mp m
    exact ⟨p.1,by simpa only [Bool.not_eq_true',beq_eq_false_iff_ne] using p.2⟩

def Complete (es : Edges n) (t : Labels n) :=
  ∃ k, Valid es t [] k

theorem run_spec (rows : Rows es g) (h : Valid es t todo k) (small : k ≤ es.length) :
    let z := run g k t todo
    Complete es z.value ∧ z.cost + (reserve es z.value).length = k := by
  induction k generalizing t todo with
  | zero =>
    have b := h.budget
    rw [List.length_append] at b
    have nil : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    exact ⟨⟨0,h⟩,by simp [run,Measured.pure]; simpa using b⟩
  | succ k ih =>
    cases todo with
    | nil => exact ⟨⟨_,h⟩,by simpa [run,Measured.pure] using h.budget⟩
    | cons e todo =>
      obtain ⟨x,y⟩ := e
      obtain ⟨done,left⟩ := ih (h.advance rows small) (by omega)
      simp only [run]
      exact ⟨done,by omega⟩

def solve (es : Edges n) : Measured Work (Labels n) :=
  (index es).bind fun g =>
    let t := initial es.length g.count
    let z := run g.pred es.length t (pending es t)
    ⟨z.value,n+es.length+z.cost⟩

theorem solve_spec (es : Edges n) :
    let z := solve es
    Complete es z.value ∧ z.cost + (reserve es z.value).length = n+3*es.length := by
  obtain ⟨c,_,p⟩ := index_spec es
  obtain ⟨complete,count⟩ := run_spec p (seed es) (Nat.le_refl _)
  simp only [solve,Measured.bind,c]
  exact ⟨complete,by omega⟩

theorem solved (es : Edges n) : Complete es (solve es).value := (solve_spec es).1

theorem bound (es : Edges n) : (solve es).cost ≤ n+3*es.length := by
  have := (solve_spec es).2
  omega

theorem Complete.local (h : Complete es t) (x : V n) :
    ∃ k, Good es t (reserve es t) k x t[x] := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.good x⟩

theorem Complete.limit (h : Complete es t) (x : V n) : t[x].time ≤ es.length+1 := by
  obtain ⟨_,g⟩ := h.local x
  cases e : t[x] <;> rw [e] at g
  · exact g.2.1
  · exact g.2.1
  · exact Nat.zero_le _

theorem Complete.win (h : Complete es t) (w : t[x].outcome = .win) :
    ∃ y, t[x] = .win y t[x].time ∧ (x,y) ∈ es ∧
      t[y].outcome = .loss ∧ t[x].time < t[y].time := by
  obtain ⟨_,g⟩ := h.local x
  cases e : t[x] <;> rw [e] at g w
  · exact ⟨_,rfl,g.2.2⟩
  · contradiction
  · contradiction

theorem Complete.loss (h : Complete es t) (l : t[x].outcome = .loss) (m : (x,y) ∈ es) :
    t[y].outcome = .win ∧ t[x].time < t[y].time := by
  obtain ⟨_,g⟩ := h.local x
  cases e : t[x] <;> rw [e] at g l
  · contradiction
  · exact g.2.2 y m
  · contradiction

theorem Complete.draw (h : Complete es t) (d : t[x].outcome = .draw) :
    (∃ y, (x,y) ∈ es ∧ t[y].outcome = .draw) ∧
    ∀ y, (x,y) ∈ es → t[y].outcome ≠ .loss := by
  obtain ⟨_,g⟩ := h.local x
  cases e : t[x] <;> rw [e] at g d
  · contradiction
  · contradiction
  · obtain ⟨p,count,all⟩ := g
    rw [← count] at p
    obtain ⟨⟨u,v⟩,m,b⟩ := List.countP_pos_iff.mp p
    obtain rfl : u = x := beq_iff_eq.mp b
    have mem := List.mem_filter.mp m
    refine ⟨⟨v,mem.1,beq_iff_eq.mp mem.2⟩,?_⟩
    intro y edge
    rcases all y edge with q|win
    · have dr : t[y].outcome = .draw := beq_iff_eq.mp (List.mem_filter.mp q).2
      rw [dr]; decide
    · rw [win]; decide

/-- Finite derivations of decisive outcomes. The loss rule includes a
vertex with no legal move. -/
inductive Forced (es : Edges n) : V n → Outcome → Prop
  | win {x y : V n} : (x,y) ∈ es → Forced es y .loss → Forced es x .win
  | loss {x : V n} : (∀ y, (x,y) ∈ es → Forced es y .win) → Forced es x .loss

theorem Forced.classify {o : Outcome} (a : Forced es x o) (h : Complete es t) :
    t[x].outcome = o := by
  induction a with
  | @win u v edge _ ih =>
    cases e : t[u].outcome with
    | win => rfl
    | loss => exact False.elim (by have := (h.loss e edge).1; rw [ih] at this; contradiction)
    | draw => exact False.elim ((h.draw e).2 v edge ih)
  | @loss u _ ih =>
    cases e : t[u].outcome with
    | win =>
      obtain ⟨v,_,m,l,_⟩ := h.win e
      rw [ih v m] at l
      contradiction
    | loss => rfl
    | draw =>
      obtain ⟨v,m,dr⟩ := (h.draw e).1
      rw [ih v m] at dr
      contradiction

theorem Complete.forced (h : Complete es t) (x : V n) (known : t[x].outcome ≠ .draw) :
    Forced es x t[x].outcome := by
  cases e : t[x].outcome with
  | win =>
    obtain ⟨y,_,edge,loss,lt⟩ := h.win e
    have ih := h.forced y (by rw [loss]; decide)
    rw [loss] at ih
    exact .win edge ih
  | loss =>
    refine .loss ?_
    intro y edge
    obtain ⟨win,lt⟩ := h.loss e edge
    have ih := h.forced y (by rw [win]; decide)
    rwa [win] at ih
  | draw => contradiction
termination_by es.length+1-t[x].time
decreasing_by all_goals have := h.limit y; omega

theorem win_iff (h : Complete es t) (x : V n) :
    t[x].outcome = .win ↔ Forced es x .win := by
  refine ⟨fun win => ?_,fun a => a.classify h⟩
  have a := h.forced x (by rw [win]; decide)
  rwa [win] at a

theorem loss_iff (h : Complete es t) (x : V n) :
    t[x].outcome = .loss ↔ Forced es x .loss := by
  refine ⟨fun loss => ?_,fun a => a.classify h⟩
  have a := h.forced x (by rw [loss]; decide)
  rwa [loss] at a

theorem draw_iff (h : Complete es t) (x : V n) :
    t[x].outcome = .draw ↔ ¬Forced es x .win ∧ ¬Forced es x .loss := by
  rw [← win_iff h,← loss_iff h]
  cases t[x].outcome <;> simp

abbrev Moves (n : ℕ) := Vector (Option (V n)) n

/-- Look up a successor that can keep the game drawn. -/
def escapes (t : Labels n) : Edges n → Measured Work (Moves n)
  | [] => .pure (Vector.replicate n none)
  | (x,y)::rest =>
    let v := escapes t rest
    ⟨if t[y].outcome = .draw then v.value.set x (some y) else v.value,v.cost+1⟩

def Escape (es : Edges n) (t : Labels n) (x : V n) : Option (V n) → Prop
  | some y => (x,y) ∈ es ∧ t[y].outcome = .draw
  | none => ∀ y, (x,y) ∈ es → t[y].outcome ≠ .draw

theorem escapes_spec (t : Labels n) (es : Edges n) :
    (escapes t es).cost = es.length ∧ ∀ x : V n, Escape es t x (escapes t es).value[x] := by
  induction es with
  | nil => simp [escapes,Measured.pure,Escape]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨cost,prior⟩ := ih
    simp only [escapes,cost,List.length_cons,true_and]
    intro x
    have keep (safe : x = u → t[v].outcome ≠ .draw) :
        Escape ((u,v)::es) t x (escapes t es).value[x] := by
      have h := prior x
      cases e : (escapes t es).value[x] <;> rw [e,Escape] at h
      · intro y m
        rcases List.mem_cons.mp m with same|m
        · cases same; exact safe rfl
        exact h _ m
      · exact ⟨.tail _ h.1,h.2⟩
    split
    next dr =>
      rw [show (Vector.set (escapes t es).value u (some v))[x] =
        if u = x then some v else (escapes t es).value[x] by simp [Vector.getElem_set,Fin.ext_iff]]
      split
      next same => subst x; exact ⟨.head _,dr⟩
      next diff => exact keep (fun eq => False.elim (diff eq.symm))
    next no => exact keep (fun _ => no)

abbrev Policy (n : ℕ) := V n → Option (V n)

def choose (t : Labels n) (moves : Moves n) (x : V n) : Option (V n) :=
  match t[x] with
  | .win y _ => some y
  | .loss _ => none
  | .wait _ => moves[x]

def strategy (es : Edges n) :=
  (solve es).bind fun t => (escapes t es).map fun m => (t,choose t m)

structure Correct (es : Edges n) (t : Labels n) (p : Policy n) : Prop where
  complete : Complete es t
  win : ∀ x : V n, t[x].outcome = .win →
    ∃ y, p x = some y ∧ (x,y) ∈ es ∧ t[y].outcome = .loss ∧ t[x].time < t[y].time
  loss : ∀ x : V n, t[x].outcome = .loss → p x = none
  draw : ∀ x : V n, t[x].outcome = .draw →
    ∃ y, p x = some y ∧ (x,y) ∈ es ∧ t[y].outcome = .draw

theorem strategy_cost (es : Edges n) :
    let z := strategy es
    z.cost + (reserve es z.value.1).length = n+4*es.length := by
  have e := (escapes_spec (solve es).value es).1
  have c := (solve_spec es).2
  dsimp only [strategy,Measured.bind,Measured.map]
  omega

theorem strategy_spec (es : Edges n) :
    let z := strategy es
    Correct es z.value.1 z.value.2 ∧ z.cost ≤ n+4*es.length := by
  have h := solved es
  obtain ⟨cost,policy⟩ := escapes_spec (solve es).value es
  have b := bound es
  dsimp only [strategy,Measured.bind,Measured.map]
  refine ⟨⟨h,?_,?_,?_⟩,by omega⟩
  · intro x win
    obtain ⟨y,tag,e⟩ := h.win win
    exact ⟨y,by rw [choose,tag],e⟩
  · intro x loss
    rw [choose]
    cases eq : (solve es).value[x] <;> rw [eq] at loss <;> contradiction
  · intro x dr
    obtain ⟨y,edge,next⟩ := (h.draw dr).1
    rw [choose]
    cases eq : (solve es).value[x] <;> rw [eq] at dr <;> try contradiction
    have ok := policy x
    cases ex : (escapes (solve es).value es).value[x] <;> rw [ex] at ok
    · exact False.elim (ok y edge next)
    · exact ⟨_,rfl,ok⟩

variable {p : Policy n}

theorem Correct.progress (h : Correct es t p) (m : (x,y) ∈ es)
    (decided : t[x].outcome ≠ .draw) (advised : t[x].outcome = .win → p x = some y) :
    t[y].outcome ≠ .draw ∧ t[x].time < t[y].time := by
  cases e : t[x].outcome with
  | draw => contradiction
  | win =>
    obtain ⟨v,a,_,b,c⟩ := h.win x e
    obtain rfl := Option.some.inj (a.symm.trans (advised e))
    exact ⟨by rw [b]; decide,c⟩
  | loss =>
    obtain ⟨a,b⟩ := h.complete.loss e m
    exact ⟨by rw [a]; decide,b⟩

/-- Follow the recommendation on winning turns. At losing turns
the other player may use any outgoing arc. -/
theorem Correct.duration (h : Correct es t p) (play : ℕ → V n) (m : ℕ)
    (start : t[play 0].outcome ≠ .draw)
    (legal : ∀ i < m, (play i,play (i+1)) ∈ es)
    (advised : ∀ i < m, t[play i].outcome = .win → p (play i) = some (play (i+1))) :
    m+t[play 0].time ≤ es.length+1 := by
  have rises (i : ℕ) (le : i ≤ m) :
      t[play i].outcome ≠ .draw ∧ i+t[play 0].time ≤ t[play i].time := by
    induction i with
    | zero => exact ⟨start,by simp⟩
    | succ i ih =>
      obtain ⟨known,earlier⟩ := ih (by omega)
      obtain ⟨a,b⟩ := h.progress (legal i le) known (advised i le)
      exact ⟨a,by omega⟩
  exact Nat.le_trans (rises m (Nat.le_refl _)).2 (h.complete.limit _)

def play (p : Policy n) (x : V n) : ℕ → V n
  | 0 => x
  | i+1 => let y := play p x i; (p y).getD y

theorem Correct.forever (h : Correct es t p) (d : t[x].outcome = .draw) (i : ℕ) :
    t[play p x i].outcome = .draw ∧ (play p x i,play p x (i+1)) ∈ es ∧
      p (play p x i) = some (play p x (i+1)) := by
  have ok (j : ℕ) : t[play p x j].outcome = .draw := by
    induction j with
    | zero => exact d
    | succ j ih =>
      obtain ⟨y,m,_,r⟩ := h.draw _ ih
      have eq : play p x (j+1) = y := by simp [play,m]
      simpa only [eq] using r
  obtain ⟨y,m,e,_⟩ := h.draw _ (ok i)
  have eq : play p x (i+1) = y := by simp [play,m]
  rw [eq]
  exact ⟨ok i,e,m⟩

end AlgorithmAnalysis.Retrograde
