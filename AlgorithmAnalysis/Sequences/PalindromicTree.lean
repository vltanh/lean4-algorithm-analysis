module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Infix

/-!
# Online palindromic trees

A node is named by its nonempty palindrome. Its link leads to the
longest proper palindromic suffix, with the empty word as root. The
extension by a letter c wraps the name in c on both sides. A one-letter
node serves as the fallback when no wrap succeeds.

The history is in reverse order, so a suffix test becomes a prefix
test. Charges count probes of the letter just beyond a candidate,
including a probe at the boundary. Looking up names in the association
list and copying names are outside this measure.
-/
@[expose] public section
namespace AlgorithmAnalysis.PalindromicTree
variable {α : Type} {p q x v : List α} {k : ℕ} {c : α}

structure Best (x : List α) (k : ℕ) (p : List α) : Prop where
  pal : p.reverse = p
  head : p <+: x
  short : p.length < k
  longest : ∀ v : List α, v.reverse = v → v <+: x → v.length < k → v.length ≤ p.length

theorem Best.unique (a : Best x k p) (b : Best x k q) : p = q := by
  have le := b.longest p a.pal a.head a.short
  exact (List.prefix_of_prefix_length_le a.head b.head le).eq_of_length_le
    (a.longest q b.pal b.head b.short)

theorem Best.restrict (h : Best x k p) (sub : q <+: x) (eq : q.length = k) :
    Best q k p := by
  have s := h.short
  exact ⟨h.pal,List.prefix_of_prefix_length_le h.head sub (by omega),s,
    fun v a b => h.longest v a (b.trans sub)⟩

theorem Best.lift (h : Best q q.length p) (sub : q <+: x) : Best x q.length p :=
  ⟨h.pal,h.head.trans sub,h.short,fun v a b lt =>
    h.longest v a (List.prefix_of_prefix_length_le b sub lt.le) lt⟩

def wrap (c : α) (p : List α) := c :: (p ++ [c])

@[simp] theorem length_wrap (p : List α) (c : α) : (wrap c p).length = p.length + 2 := by
  simp [wrap]

theorem outer (h : p <+: x) : wrap c p <+: c::x ↔ x[p.length]? = some c := by
  obtain ⟨v,rfl⟩ := h
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  cases v <;> simp [wrap,List.IsPrefix,List.append_assoc,eq_comm]

theorem peel (pal : v.reverse = v) (sub : v <+: c::x) (long : 2 ≤ v.length) :
    ∃ p, v = wrap c p ∧ p.reverse = p ∧ p <+: x ∧ x[p.length]? = some c := by
  rcases List.prefix_cons_iff.mp sub with rfl | ⟨t,rfl,ht⟩
  · simp at long
  rcases List.eq_nil_or_concat t with rfl | ⟨p,d,rfl⟩
  · simp at long
  rw [List.concat_eq_append] at *
  simp at pal
  obtain ⟨rfl,h⟩ := pal
  have hp := (List.prefix_append p [d]).trans ht
  exact ⟨p,rfl,h.1,hp,(outer hp).mp sub⟩

structure Entry (α : Type) where
  link : List α
  firstEnd : ℕ
  deriving Repr

abbrev Dict (α : Type) := List (List α × Entry α)

def names (d : Dict α) := d.map Prod.fst

variable [DecidableEq α] {d : Dict α}
def link (d : Dict α) (p : List α) := ((d.lookup p).map Entry.link).getD []

def Links (x : List α) (d : Dict α) :=
  ∀ p : List α, p.reverse = p → p <:+: x → p ≠ [] → Best p p.length (link d p)

inductive Probe | letter

def climb (d : Dict α) (x : List α) (c : α) : ℕ → List α → Measured Probe (List α)
  | 0,_ => .pure [c]
  | fuel+1,p =>
    (Measured.tick Probe x[p.length]?).bind fun a =>
      if a = some c then .pure (wrap c p)
      else if p = [] then .pure [c]
      else climb d x c fuel (link d p)

theorem climb_spec (links : Links x d) (c : α) (fuel : ℕ) (h : Best x k p)
    (room : p.length < fuel) :
    let z := climb d x c fuel p
    Best (c::x) (k+2) z.value ∧ z.cost + z.value.length ≤ p.length + 3 := by
  induction fuel generalizing k p with
  | zero => omega
  | succ fuel ih =>
    have short := h.short
    have bound (v : List α) (pal : v.reverse = v) (sub : v <+: c::x) (lt : v.length < k+2)
        (long : 2 ≤ v.length) : v.length ≤ p.length+2 := by
      obtain ⟨s,rfl,a,b,_⟩ := peel pal sub long
      rw [length_wrap] at lt ⊢
      have := h.longest s a b (by omega)
      omega
    rw [climb]
    simp only [Measured.bind,Measured.tick_value,Measured.tick_cost]
    by_cases hit : x[p.length]? = some c
    · simp only [hit,ite_true]
      change Best _ _ (wrap c p) ∧ 1 + 0 + (wrap c p).length ≤ _
      refine ⟨⟨by simp [wrap,h.pal],(outer h.head).mpr hit,by simp [short],?_⟩,
        by rw [length_wrap]; omega⟩
      intro v a b lt
      rw [length_wrap]
      exact if long : 2 ≤ v.length then bound v a b lt long else by omega
    simp only [hit,ite_false]
    have smaller (v : List α) (a : v.reverse = v) (b : v <+: c::x) (lt : v.length < k+2) :
        v.length < p.length + 2 := by
      by_cases long : 2 ≤ v.length
      · obtain ⟨s,rfl,ps,hs,test⟩ := peel a b long
        have le := bound _ a b lt long
        rw [length_wrap] at le ⊢
        have ne : s.length ≠ p.length := fun eq => hit (eq ▸ test)
        omega
      · omega
    by_cases root : p = []
    · rw [ite_eq_left root]
      subst p
      refine ⟨⟨by simp [Measured.pure],by simp [Measured.pure],by simp [Measured.pure],?_⟩,
        by simp [Measured.pure]⟩
      intro v a b lt
      simpa [Measured.pure] using Nat.le_of_lt_succ (smaller v a b lt)
    rw [ite_eq_right root]
    have next := (links p h.pal h.head.isInfix root).lift h.head
    have lt := next.short
    obtain ⟨best,cost⟩ := ih next (by omega)
    have le := best.short
    exact ⟨⟨best.pal,best.head,by omega,fun v a b ht =>
      best.longest _ a b (smaller v a b ht)⟩,by omega⟩


def Longest (x p : List α) := Best x (x.length+1) p

omit [DecidableEq α] in
theorem present (h : Longest (c::x) p) : 1 ≤ p.length :=
  h.longest [c] (by simp) (by simp) (by simp)

omit [DecidableEq α] in
theorem occurs (h : Longest (c::x) p) (pal : v.reverse = v) :
    v <:+: c::x ↔ v = p ∨ v <:+: x := by
  rw [List.infix_cons_iff]
  refine ⟨?_,Or.imp_left (fun eq => eq.symm ▸ h.head)⟩
  rintro (sub | m)
  · have le := h.longest v pal sub (Nat.lt_succ_of_le sub.length_le)
    have inside := List.prefix_of_prefix_length_le sub h.head le
    rcases le.eq_or_lt with eq | lt
    · exact .inl (inside.eq_of_length eq)
    have tail : v <:+ p := List.reverse_prefix.mp (by rwa [pal,h.pal])
    obtain ⟨u,hu⟩ := h.head
    obtain ⟨a,rfl⟩ := tail
    cases a with
    | nil => simp at lt
    | cons d a =>
      right
      refine ⟨a,u,?_⟩
      exact (List.cons.inj hu).2
  · exact .inr m

def failure (d : Dict α) (x : List α) (c : α) (p : List α) : Measured Probe (List α) :=
  if p.length ≤ 2 then .pure p.tail else
  let a := link d p.tail.dropLast
  climb d x c (a.length+1) a

theorem failure_spec (links : Links x d) (old : Longest x q) (h : Longest (c::x) p) :
    let z := failure d x c p
    Best p p.length z.value ∧ z.cost + z.value.length ≤ (link d q).length + 3 := by
  have pos := present h
  rw [failure]
  split
  next small =>
    cases p with
    | nil => simp at pos
    | cons a t =>
      cases t with
      | nil =>
        exact ⟨⟨rfl,List.nil_prefix,Nat.zero_lt_succ _,fun v _ _ ht => Nat.le_of_lt_succ ht⟩,
          Nat.zero_le _⟩
      | cons y t =>
        have eq : t = [] := by simpa using small
        subst t
        have sym := h.pal
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
          List.cons.injEq] at sym
        obtain ⟨rfl,_⟩ := sym
        exact ⟨⟨rfl,by simp [Measured.pure],by simp [Measured.pure],fun _ _ _ ht => Nat.le_of_lt_succ ht⟩,
          by simp [Measured.pure]⟩
  next long =>
    obtain ⟨s,rfl,pal,sub,_⟩ := peel h.pal h.head (by omega)
    rw [length_wrap] at long
    have non : s ≠ [] := by intro e; simp [e] at long
    have a := (links s pal sub.isInfix non).lift sub
    obtain ⟨b,cost⟩ := climb_spec links c ((link d s).length+1) a (by omega)
    have le := old.longest s pal sub (Nat.lt_succ_of_le sub.length_le)
    have nz : q ≠ [] := by
      intro e
      simp [e] at le
      exact non le
    have top := (links q old.pal old.head.isInfix nz).lift old.head
    have smaller := top.longest _ a.pal a.head (lt_of_lt_of_le a.short le)
    simp only [wrap,List.tail_cons,List.dropLast_concat]
    refine ⟨?_,by omega⟩
    have eq := length_wrap s c
    exact eq.symm ▸ b.restrict h.head eq

structure Tree (α : Type) where
  history : List α
  longest : List α
  nodes : Dict α
  deriving Repr

def first (w p : List α) (k : ℕ) :=
  k ≤ w.length ∧ p <:+ w.take k ∧ ¬ p <:+: w.take (k-1)

omit [DecidableEq α] in
theorem first.append (pos : first x p k) (c : α) : first (x++[c]) p k := by
  obtain ⟨le,h,n⟩ := pos
  rw [first,List.take_append_of_le_length le,List.take_append_of_le_length (by omega)]
  exact ⟨by simp; omega,h,n⟩

structure Valid (x : List α) (t : Tree α) : Prop where
  past : t.history = x
  longest : Longest x t.longest
  links : Links x t.nodes
  unique : (names t.nodes).Nodup
  all : ∀ p, p ∈ names t.nodes ↔ p ≠ [] ∧ p.reverse = p ∧ p <:+: x
  location : ∀ r ∈ t.nodes, first x.reverse r.1 r.2.firstEnd

def push (t : Tree α) (c : α) : Measured Probe (Tree α) :=
  let x := t.history
  let d := t.nodes
  (climb d x c (t.longest.length+1) t.longest).bind fun p =>
    if p ∈ names d then .pure ⟨c::x,p,d⟩ else
    (failure d x c p).map fun a => ⟨c::x,p,(p,⟨a,x.length+1⟩)::d⟩

def potential (t : Tree α) := t.longest.length + (link t.nodes t.longest).length


variable {t : Tree α}

theorem push_spec (ok : Valid x t) (c : α) :
    let z := push t c
    Valid (c::x) z.value ∧ z.value.nodes.length ≤ t.nodes.length+1 ∧
    z.cost + potential z.value ≤ potential t + 6 := by
  let m := climb t.nodes x c (t.longest.length+1) t.longest
  obtain ⟨a,cost⟩ := climb_spec ok.links c (t.longest.length+1) ok.longest (by omega)
  have best : Longest (c::x) m.value :=
    ⟨a.pal,a.head,Nat.lt_succ_of_le a.head.length_le,
     fun v pal sub _ => a.longest v pal sub (by have := sub.length_le; simp at this; omega)⟩
  have ne : m.value ≠ [] := by
    have := present best
    intro e; simp [e] at this
  let z := failure t.nodes x c m.value
  obtain ⟨b,paid⟩ := failure_spec ok.links ok.longest best
  have low : z.cost + z.value.length ≤ (link t.nodes t.longest).length + 3 := paid
  have high : m.cost + m.value.length ≤ t.longest.length + 3 := cost
  have all (v : List α) :
      (v ≠ [] ∧ v.reverse = v ∧ v <:+: c::x) ↔ v = m.value ∨ v ∈ names t.nodes := by
    rw [ok.all]
    constructor
    · rintro ⟨nz,pal,inside⟩
      exact ((occurs best pal).mp inside).imp_right fun h => ⟨nz,pal,h⟩
    · rintro (rfl | ⟨nz,pal,inside⟩)
      · exact ⟨ne,best.pal,best.head.isInfix⟩
      · exact ⟨nz,pal,List.infix_cons_iff.mpr (.inr inside)⟩
  simp only [push,ok.past,Measured.bind]
  by_cases seen : m.value ∈ names t.nodes
  · simp only [show (climb t.nodes x c (t.longest.length+1) t.longest).value ∈
        names t.nodes from seen,ite_true,Measured.pure,Nat.add_zero]
    have l := ok.links m.value best.pal ((ok.all _).mp seen).2.2 ne
    have eq : link t.nodes m.value = z.value := l.unique b
    refine ⟨⟨rfl,best,?_,ok.unique,?_,?_⟩,Nat.le_succ _,?_⟩
    · intro v hv inside nv
      have mem := (all v).mp ⟨nv,hv,inside⟩
      exact ok.links _ hv ((ok.all _).mp (mem.elim (fun eq => eq.symm ▸ seen) id)).2.2 nv
    · intro v
      rw [all]
      exact ⟨.inr,fun h => h.elim (fun eq => eq.symm ▸ seen) id⟩
    · intro r mem
      rw [List.reverse_cons]
      exact (ok.location r mem).append c
    · change m.cost + (m.value.length + (link t.nodes m.value).length) ≤ potential t + 6
      rw [eq,potential]
      omega
  · simp only [show (climb t.nodes x c (t.longest.length+1) t.longest).value ∉
        names t.nodes from seen,ite_false,Measured.map]
    let e : Entry α := ⟨z.value,x.length+1⟩
    let d := (m.value,e)::t.nodes
    have eq : link d m.value = z.value := by simp [link,d,e]
    refine ⟨⟨rfl,best,?_,List.nodup_cons.mpr ⟨seen,ok.unique⟩,?_,?_⟩,le_rfl,?_⟩
    · intro v hv inside nv
      change Best _ _ (link d v)
      rcases (all v).mp ⟨nv,hv,inside⟩ with same | old
      · subst v; rw [eq]; exact b
      have diff : v ≠ m.value := by rintro rfl; exact seen old
      have keep : link d v = link t.nodes v := by simp [link,d,List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
      rw [keep]
      exact ok.links _ hv ((ok.all _).mp old).2.2 nv
    · exact fun v => List.mem_cons.trans (all v).symm
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | old
      · have early : ¬m.value <:+: x :=
          fun h => seen ((ok.all _).mpr ⟨ne,best.pal,h⟩)
        have sub := best.head.reverse
        rw [best.pal] at sub
        change first (c::x).reverse m.value (x.length+1)
        refine ⟨by simp,?_,?_⟩
        · rw [List.take_of_length_le (by simp)]
          exact sub
        · rw [List.reverse_cons,Nat.add_sub_cancel,← List.length_reverse (as:=x),
            List.take_left]
          intro h
          apply early
          exact List.reverse_infix.mp (by rwa [best.pal])
      · rw [List.reverse_cons]
        exact (ok.location r old).append c
    · change m.cost + z.cost + (m.value.length + (link d m.value).length) ≤ potential t + 6
      rw [eq,potential]
      omega


def scan : List α → Tree α → Measured Probe (Tree α)
  | [],t => .pure t
  | c::w,t => (push t c).bind (scan w)

def build (w : List α) := scan w ⟨[],[],[]⟩

theorem scan_spec (ok : Valid x t) (w : List α) :
    let z := scan w t
    Valid (w.reverse ++ x) z.value ∧ z.value.nodes.length ≤ t.nodes.length + w.length ∧
      z.cost + potential z.value ≤ potential t + 6*w.length := by
  induction w generalizing x t with
  | nil => simpa [scan,Measured.pure] using ok
  | cons c w ih =>
    obtain ⟨a,b,e⟩ := push_spec ok c
    obtain ⟨good,n,cost⟩ := ih a
    simp only [scan,Measured.bind,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    exact ⟨good,by omega,by omega⟩

theorem build_spec (w : List α) :
    let z := build w
    Valid w.reverse z.value ∧ z.value.nodes.length ≤ w.length ∧
      z.cost + potential z.value ≤ 6*w.length := by
  have init : Valid [] (⟨[],[],[]⟩ : Tree α) := by
    refine ⟨rfl,⟨rfl,List.nil_prefix,by simp,fun _ _ _ l => Nat.le_of_lt_succ l⟩,?_,
      by simp [names],?_,by simp⟩
    · intro p _ sub nz
      simp [nz] at sub
    · simp [names]; exact fun _ h _ => h
  have zero : potential (⟨[],[],[]⟩ : Tree α) = 0 := rfl
  simpa only [build,List.append_nil,zero,List.length_nil,Nat.zero_add] using scan_spec init w

theorem nodes_spec (w : List α) :
    let z := build w
    (names z.value.nodes).Nodup ∧
    (∀ p, p ∈ names z.value.nodes ↔ p ≠ [] ∧ p.reverse = p ∧ p <:+: w) ∧
    (∀ r ∈ z.value.nodes, first w r.1 r.2.firstEnd) ∧
    z.value.nodes.length ≤ w.length ∧ z.cost ≤ 6*w.length := by
  obtain ⟨valid,n,cost⟩ := build_spec w
  refine ⟨valid.unique,?_,by simpa using valid.location,n,by omega⟩
  intro p
  rw [valid.all]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro pal
  exact (by simpa only [pal] using (List.reverse_infix (l₁:=p) (l₂:=w)))

theorem suffix_spec (w : List α) :
    let t := (build w).value
    t.longest.reverse = t.longest ∧ t.longest <:+ w ∧
    (∀ v : List α, v.reverse = v → v <:+ w → v.length ≤ t.longest.length) ∧
    ∀ p ∈ names t.nodes, Best p p.length (link t.nodes p) := by
  have ok := (build_spec w).1
  have h := ok.longest
  refine ⟨h.pal,List.reverse_prefix.mp (by rw [h.pal]; exact h.head),?_,?_⟩
  · intro v pal sub
    exact h.longest _ pal (by simpa [pal] using sub.reverse)
      (by rw [List.length_reverse]; exact Nat.lt_succ_of_le sub.length_le)
  · intro p mem
    obtain ⟨nz,pal,sub⟩ := (ok.all p).mp mem
    exact ok.links p pal sub nz

/-- Report the longest palindromic suffix at each nonempty prefix. -/
def emit : List α → Tree α → Measured Probe (List ℕ)
  | [],_ => .pure []
  | c::w,t => (push t c).bind fun u => (emit w u).map (u.longest.length::·)

def lengths (w : List α) := emit w ⟨[],[],[]⟩

def MaxLength (w : List α) (n : ℕ) :=
  (∃ p : List α, p.reverse = p ∧ p <:+ w ∧ p.length = n) ∧
  ∀ p : List α, p.reverse = p → p <:+ w → p.length ≤ n

theorem emit_spec (ok : Valid x t) (w : List α) :
    let z := emit w t
    z.cost = (scan w t).cost ∧ z.value.length = w.length ∧
    ∀ i (hi : i < z.value.length), MaxLength (x.reverse ++ w.take (i+1)) z.value[i] := by
  induction w generalizing t x with
  | nil => simp [emit,scan,Measured.pure]
  | cons c w ih =>
    have a := (push_spec ok c).1
    obtain ⟨cost,len,rest⟩ := ih a
    simp only [emit,scan,Measured.bind,Measured.map,cost,List.length_cons,len,true_and]
    rintro (_ | i) hi
    · have h := a.longest
      rw [List.take_succ_cons,List.take_zero,← List.reverse_cons,List.getElem_cons_zero]
      refine ⟨⟨_,h.pal,by simpa [h.pal] using h.head.reverse,rfl⟩,?_⟩
      intro p pal sub
      exact h.longest p pal (by simpa [pal] using sub.reverse)
        (Nat.lt_succ_of_le (by simpa using sub.length_le))
    · simpa only [List.getElem_cons_succ,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.take_succ_cons] using rest i (by omega)

theorem lengths_spec (w : List α) :
    let z := lengths w
    z.cost ≤ 6*w.length ∧ z.value.length = w.length ∧
    ∀ i (hi : i < z.value.length), MaxLength (w.take (i+1)) z.value[i] := by
  have init : Valid [] (⟨[],[],[]⟩ : Tree α) := (build_spec ([] : List α)).1
  obtain ⟨cost,len,vals⟩ := emit_spec init w
  exact ⟨cost.le.trans (nodes_spec w).2.2.2.2,len,vals⟩

end AlgorithmAnalysis.PalindromicTree
