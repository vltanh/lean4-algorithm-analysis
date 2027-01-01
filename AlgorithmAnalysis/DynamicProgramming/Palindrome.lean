module
public import AlgorithmAnalysis.DynamicProgramming.Intervals
public import Mathlib.Data.List.Palindrome

/-!
# Palindromic subsequences and supersequences

Each interval records a deletion witness, an insertion witness and a shared
edit count. Matching endpoints extend both witnesses. Discarding an endpoint
for the subsequence corresponds to inserting its twin for the supersequence.
A witness stores the nested pairs and materializes its list on demand.
-/

@[expose] public section
namespace AlgorithmAnalysis.Palindrome
variable {α : Type}

inductive Mirror (α : Type) where
  | nil
  | center (x : α)
  | pair (x : α) (inner : Mirror α)
  deriving Repr

def emit : Mirror α → List α → List α
  | .nil, rest => rest
  | .center x, rest => x :: rest
  | .pair x m, rest => x :: emit m (x :: rest)

def text (m : Mirror α) := emit m []

theorem emit_eq (m : Mirror α) (rest : List α) : emit m rest = text m ++ rest := by
  unfold text
  induction m generalizing rest with
  | nil | center => rfl
  | pair x m ih =>
    rw [emit, emit, ih (x :: rest), ih [x]]
    simp

@[simp] theorem text_pair (x : α) (m : Mirror α) :
    text (.pair x m) = x :: (text m ++ [x]) := by
  change x :: emit m [x] = _
  rw [emit_eq]

theorem palindrome (m : Mirror α) : List.Palindrome (text m) := by
  induction m with
  | nil => exact .nil
  | center x => exact .singleton _
  | pair x m ih => rw [text_pair]; exact .cons_concat _ ih

structure Answer (α : Type) where
  short : Mirror α
  long : Mirror α
  edits : ℕ
  deriving Repr

structure Fits (xs : List α) (p : Answer α) : Prop where
  sub : (text p.short).Sublist xs
  sup : xs.Sublist (text p.long)
  deleted : (text p.short).length + p.edits = xs.length
  inserted : (text p.long).length = xs.length + p.edits

structure Optimal (xs : List α) (p : Answer α) : Prop extends Fits xs p where
  longest : ∀ q, List.Palindrome q → q.Sublist xs → q.length ≤ (text p.short).length
  shortest : ∀ q, List.Palindrome q → xs.Sublist q → (text p.long).length ≤ q.length

def skip (x : α) (p : Answer α) : Answer α :=
  ⟨p.short, .pair x p.long, p.edits + 1⟩
def matchEnds (x : α) (p : Answer α) : Answer α :=
  ⟨.pair x p.short, .pair x p.long, p.edits⟩
def choose (p q : Answer α) := if p.edits ≤ q.edits then p else q

def combine [DecidableEq α] (a b : α) (l r mid : Answer α) :=
  let ends := choose (skip b l) (skip a r)
  if a = b then choose (matchEnds a mid) ends else ends

def rule [DecidableEq α] : Intervals.Rule α (Answer α) where
  empty := ⟨.nil,.nil,0⟩
  single x := ⟨.center x,.center x,0⟩
  combine := combine

variable {xs : List α} {p q : Answer α}

theorem Fits.choose (hp : Fits xs p) (hq : Fits xs q) :
    Fits xs (Palindrome.choose p q) := by unfold Palindrome.choose; split <;> assumption

theorem Fits.prepend (h : Fits xs p) (a : α) : Fits (a :: xs) (skip a p) := by
  refine ⟨h.sub.cons _, ?_, ?_, ?_⟩
  · simp only [skip, text_pair, List.cons_sublist_cons]
    exact h.sup.trans (List.sublist_append_left _ _)
  · simp [skip, ← Nat.add_assoc, h.deleted]
  · simp [skip, h.inserted]; omega

theorem Fits.append (h : Fits xs p) (a : α) : Fits (xs ++ [a]) (skip a p) := by
  refine ⟨h.sub.trans (List.sublist_append_left _ _), ?_, ?_, ?_⟩
  · simp only [skip, text_pair]
    exact (h.sup.append_right _).cons _
  · simp [skip, ← Nat.add_assoc, h.deleted]
  · simp [skip, h.inserted]; omega

theorem Fits.both (h : Fits xs p) (a : α) : Fits (a :: (xs ++ [a])) (matchEnds a p) := by
  simp only [matchEnds]
  constructor
  · rw [text_pair]
    exact (h.sub.append_right _).cons_cons _
  · rw [text_pair]
    exact (h.sup.append_right _).cons_cons _
  · have := h.deleted
    simp; omega
  · simp [h.inserted]; omega

theorem chosen_cost (p q : Answer α) :
    (choose p q).edits ≤ p.edits ∧ (choose p q).edits ≤ q.edits := by
  unfold choose
  split <;> omega

private theorem dropLast {u v : List α} {a b : α}
    (h : (u ++ [a]).Sublist (v ++ [b])) : u.Sublist v := by
  have e := h.reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at e
  exact List.reverse_sublist.mp e.tail

private theorem endpoints {q : List α} {a b : α} (h : q.Sublist (a :: (xs ++ [b]))) :
    q.Sublist (xs ++ [b]) ∨ q.Sublist (a :: xs) ∨
      ∃ mid, q = a :: (mid ++ [b]) ∧ mid.Sublist xs := by
  rcases List.sublist_cons_iff.mp h with right | ⟨r,rfl,t⟩
  · exact .inl right
  have rev := t.reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
  rcases List.sublist_cons_iff.mp rev with small | ⟨l,eq,sub⟩
  · exact .inr (.inl ((List.reverse_sublist.mp small).cons_cons _))
  · exact .inr (.inr ⟨l.reverse, by simpa using congrArg (fun ys => a :: ys.reverse) eq,
      by simpa using sub.reverse⟩)

private theorem sub_cases {q : List α} {a b : α} (pal : List.Palindrome q)
    (h : q.Sublist (a :: (xs ++ [b]))) :
    q.Sublist (xs ++ [b]) ∨ q.Sublist (a :: xs) ∨
      (a = b ∧ ∃ mid, List.Palindrome mid ∧ mid.Sublist xs ∧ q.length = mid.length + 2) := by
  rcases endpoints h with right | left | ⟨mid,rfl,sub⟩
  · exact .inl right
  · exact .inr (.inl left)
  · have eq := pal.reverse_eq
    simp only [List.reverse_cons, List.reverse_append] at eq
    obtain ⟨rfl,same⟩ := List.cons.inj eq
    exact .inr (.inr ⟨rfl, mid,.of_reverse_eq (List.append_cancel_right same), sub, by simp⟩)

private theorem sup_cases {q : List α} {a b : α} (pal : List.Palindrome q)
    (h : (a :: (xs ++ [b])).Sublist q) :
    ∃ mid, List.Palindrome mid ∧ q.length = mid.length + 2 ∧
      ((xs ++ [b]).Sublist mid ∨ (a :: xs).Sublist mid ∨ (a = b ∧ xs.Sublist mid)) := by
  have len := h.length_le
  cases pal with
  | nil => simp at len
  | singleton => simp at len
  | @cons_concat c mid inside =>
    refine ⟨mid, inside, by simp, ?_⟩
    rcases endpoints h with right | left | ⟨t,e,sub⟩
    · exact .inr (.inl (dropLast (u := a :: xs) (a := b) right))
    · exact .inl left.tail
    · obtain ⟨rfl,e⟩ := List.cons.inj e
      have rev := congrArg List.reverse e
      simp at rev
      obtain ⟨rfl,rfl⟩ := rev
      exact .inr (.inr ⟨rfl,sub⟩)

private theorem optimal_from_cost {a b : α} {l r m z : Answer α}
    (left : Optimal (a :: xs) l) (right : Optimal (xs ++ [b]) r)
    (inner : Optimal xs m) (fits : Fits (a :: (xs ++ [b])) z)
    (cl : z.edits ≤ l.edits + 1) (cr : z.edits ≤ r.edits + 1)
    (cm : a = b → z.edits ≤ m.edits) :
    Optimal (a :: (xs ++ [b])) z := by
  refine ⟨fits, ?_, ?_⟩
  · intro w pw hw
    have zl := fits.deleted
    have ll := left.deleted
    have rl := right.deleted
    have ml := inner.deleted
    simp at zl ll rl
    rcases sub_cases pw hw with h | h | ⟨eq,t,pt,ht,len⟩
    · have := right.longest _ pw h
      omega
    · have := left.longest _ pw h
      omega
    · have := inner.longest t pt ht
      specialize cm eq
      omega
  · intro w pw hw
    have zl := fits.inserted
    have ll := left.inserted
    have rl := right.inserted
    have ml := inner.inserted
    simp at zl ll rl
    obtain ⟨t,pt,len,h⟩ := sup_cases pw hw
    rcases h with h | h | ⟨eq,h⟩
    · have := right.shortest t pt h
      omega
    · have := left.shortest t pt h
      omega
    · have := inner.shortest t pt h
      specialize cm eq
      omega

variable [DecidableEq α]

theorem rule_spec : Intervals.Local (rule (α := α)) Optimal := by
  constructor
  · exact ⟨⟨.refl _, .refl _, rfl,rfl⟩, fun _ _ h => h.length_le, fun _ _ h => h.length_le⟩
  · intro x
    exact ⟨⟨.refl _, .refl _, rfl,rfl⟩, fun _ _ h => h.length_le, fun _ _ h => h.length_le⟩
  intro a b mid l r m hl hr hm
  let ends := choose (skip b l) (skip a r)
  have valid : Fits (a :: (mid ++ [b])) ends :=
    (hl.toFits.append b).choose (hr.toFits.prepend a)
  have le : ends.edits ≤ l.edits + 1 ∧ ends.edits ≤ r.edits + 1 := chosen_cost _ _
  change Optimal _ (combine a b l r m)
  by_cases eq : a = b
  · subst b
    have w := chosen_cost (matchEnds a m) ends
    rw [combine, ite_eq_left rfl]
    exact optimal_from_cost hl hr hm ((hm.toFits.both a).choose valid)
      (w.2.trans le.1) (w.2.trans le.2) (fun _ => w.1)
  · rw [combine, ite_eq_right eq]
    exact optimal_from_cost hl hr hm valid le.1 le.2 (fun h => (eq h).elim)

def solve (xs : List α) := Intervals.solve rule xs

def longestSubsequence (xs : List α) := (solve xs).map (fun z => text z.short)
def shortestSupersequence (xs : List α) := (solve xs).map (fun z => text z.long)

theorem solve_spec (xs : List α) :
    (solve xs).cost = xs.length.choose 2 ∧ Optimal xs (solve xs).value :=
  rule_spec.solve_spec _

theorem longest_spec (xs : List α) :
    let z := longestSubsequence xs
    z.cost = xs.length.choose 2 ∧ List.Palindrome z.value ∧ z.value.Sublist xs ∧
    ∀ q, List.Palindrome q → q.Sublist xs → q.length ≤ z.value.length := by
  obtain ⟨c,ok⟩ := solve_spec xs
  exact ⟨c,palindrome _,ok.sub,ok.longest⟩

theorem shortest_spec (xs : List α) :
    let z := shortestSupersequence xs
    z.cost = xs.length.choose 2 ∧ List.Palindrome z.value ∧ xs.Sublist z.value ∧
    ∀ q, List.Palindrome q → xs.Sublist q → z.value.length ≤ q.length := by
  obtain ⟨c,ok⟩ := solve_spec xs
  exact ⟨c,palindrome _,ok.sup,ok.shortest⟩

theorem edit_counts (xs : List α) :
    xs.length - (longestSubsequence xs).value.length = (solve xs).value.edits ∧
    (shortestSupersequence xs).value.length - xs.length = (solve xs).value.edits := by
  have ok := (solve_spec xs).2
  have a := ok.deleted
  have b := ok.inserted
  simp only [longestSubsequence, shortestSupersequence, Measured.map]
  omega

end AlgorithmAnalysis.Palindrome
