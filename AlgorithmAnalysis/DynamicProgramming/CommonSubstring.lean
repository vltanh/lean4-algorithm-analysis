module
public import AlgorithmAnalysis.DynamicProgramming.Grid

/-!
# Longest common substring

Each suffix pair keeps its longest common prefix and a longest common
contiguous block anywhere in the pair. The records cache lengths so a
cell can select a witness without walking down its list.
-/

@[expose] public section
namespace AlgorithmAnalysis.CommonSubstring
variable {α : Type}

structure Block (α : Type) where
  text : List α
  length : ℕ
  exactLength : text.length = length
  deriving Repr

def empty : Block α := ⟨[],0,rfl⟩
def cons (x : α) (b : Block α) : Block α :=
  ⟨x :: b.text, b.length + 1, by simp [b.exactLength]⟩

def longer (u v : Block α) := if v.length ≤ u.length then u else v

def Best (P : List α → Prop) (b : Block α) :=
  P b.text ∧ ∀ a, P a → a.length ≤ b.length

variable {P Q : List α → Prop} {u v : Block α}

theorem Best.merge (left : Best P u) (right : Best Q v) :
    Best (fun s => P s ∨ Q s) (longer u v) := by
  unfold longer
  split
  · refine ⟨.inl left.1, ?_⟩
    rintro a (h | h)
    · exact left.2 _ h
    · have := right.2 _ h
      omega
  · refine ⟨.inr right.1, ?_⟩
    rintro a (h | h)
    · have := left.2 _ h
      omega
    · exact right.2 _ h

theorem Best.congr (b : Best P u) (eq : ∀ s, Q s ↔ P s) : Best Q u :=
  ⟨(eq _).mpr b.1, fun a h => b.2 a ((eq a).mp h)⟩

def Prefixes (xs ys : List α) (s : List α) := s <+: xs ∧ s <+: ys
def Common (xs ys : List α) (s : List α) := s <:+: xs ∧ s <:+: ys

theorem prefix_step [DecidableEq α] {xs ys : List α} (x y : α)
    (ok : Best (Prefixes xs ys) u) :
    Best (Prefixes (x::xs) (y::ys)) (if x = y then cons x u else empty) := by
  split
  next e =>
    subst y
    refine ⟨⟨(List.prefix_cons_inj _).mpr ok.1.1, (List.prefix_cons_inj _).mpr ok.1.2⟩,?_⟩
    rintro (_ | ⟨a,s⟩) ⟨l,r⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ok.2 _ ⟨(List.cons_prefix_cons.mp l).2,
        (List.cons_prefix_cons.mp r).2⟩)
  next ne =>
    refine ⟨⟨List.nil_prefix,List.nil_prefix⟩,?_⟩
    rintro (_ | ⟨a,s⟩) ⟨l,r⟩
    · exact Nat.zero_le _
    · exact (ne ((List.cons_prefix_cons.mp l).1.symm.trans
        (List.cons_prefix_cons.mp r).1)).elim

theorem common_cases (x y : α) (xs ys s : List α) :
    Common (x::xs) (y::ys) s ↔ Prefixes (x::xs) (y::ys) s ∨
      Common xs (y::ys) s ∨ Common (x::xs) ys s := by
  constructor
  · rintro ⟨l,r⟩
    rcases List.infix_cons_iff.mp l with p | u
    · rcases List.infix_cons_iff.mp r with q | v
      · exact .inl ⟨p,q⟩
      · exact .inr (.inr ⟨l,v⟩)
    · exact .inr (.inl ⟨u,r⟩)
  · rintro (⟨p,q⟩ | ⟨l,r⟩ | ⟨l,r⟩)
    · exact ⟨p.isInfix,q.isInfix⟩
    · exact ⟨List.infix_cons l,r⟩
    · exact ⟨l,List.infix_cons r⟩

def rule [DecidableEq α] : Grid.Rule α α (Block α × Block α) where
  right _ := (empty,empty)
  bottom _ := (empty,empty)
  combine x y below right diag :=
    let here := if x = y then cons x diag.1 else empty
    (here, longer here (longer below.2 right.2))

def solve [DecidableEq α] (xs ys : List α) :=
  (Grid.solve rule xs ys).map (fun z => z.2.text)

theorem solve_spec [DecidableEq α] (xs ys : List α) :
    let z := solve xs ys
    z.cost = xs.length * ys.length ∧ z.value <:+: xs ∧ z.value <:+: ys ∧
    ∀ s, s <:+: xs → s <:+: ys → s.length ≤ z.value.length := by
  let valid := fun as bs (pair : Block α × Block α) =>
    Best (Prefixes as bs) pair.1 ∧ Best (Common as bs) pair.2
  have grid := Grid.solve_spec rule valid
    (by intro bs; simp [valid, Best, rule, Prefixes, Common, empty])
    (by intro a as; simp [valid, Best, rule, Prefixes, Common, empty])
    (by
      intro a as b bs l r d hl hr hd
      have p := prefix_step a b hd.1
      exact ⟨p,(p.merge (hl.2.merge hr.2)).congr (common_cases a b as bs)⟩)
    xs ys
  obtain ⟨c,_,best⟩ := grid
  exact ⟨c,best.1.1,best.1.2,fun s l r =>
    (best.2 s ⟨l,r⟩).trans (Block.exactLength _).ge⟩

end AlgorithmAnalysis.CommonSubstring
