module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Linarith

/-! Ordered 2-3 trees with stable leaves. The derivations specify
the exact sequence at each node. A carry holds one or two trees
of equal height. Costs count levels visited in a join. -/
@[expose] public section
namespace AlgorithmAnalysis.Sequence23
variable {α : Type} {x y z u v l r : List α} {i j k h a b : ℕ}

inductive Tree : ℕ → List α → Prop
  | leaf (x : α) : Tree 0 [x]
  | two {h : ℕ} {x y : List α} : Tree h x → Tree h y → Tree (h+1) (x++y)
  | three {h : ℕ} {x y z : List α} : Tree h x → Tree h y → Tree h z → Tree (h+1) (x++y++z)

inductive Carry (h : ℕ) : List α → Prop
  | one {x : List α} : Tree h x → Carry h x
  | pair {x y : List α} : Tree h x → Tree h y → Carry h (x++y)

def cat (d : Bool) (x y : List α) := if d then x++y else y++x

theorem height (t : Tree h x) : 2^h ≤ x.length ∧ h ≤ Nat.log 2 x.length := by
  suffices e : 2^h ≤ x.length from ⟨e,Nat.le_log_of_pow_le (by decide) e⟩
  induction t with
  | leaf => simp
  | two | three => simp only [List.length_append,pow_succ]; omega

theorem peel (d : Bool) (t : Tree (h+1) x) :
    ∃ a b, x=cat d a b ∧ Tree h a ∧ Carry h b := by
  cases t with
  | two l r =>
    cases d
    · exact ⟨_,_,rfl,r,.one l⟩
    exact ⟨_,_,rfl,l,.one r⟩
  | three l m r =>
    cases d
    · exact ⟨_,_,rfl,r,.pair l m⟩
    exact ⟨_,_,List.append_assoc ..,l,.pair m r⟩

theorem carry (l : Carry h x) (r : Carry h y) : Carry (h+1) (x++y) := by
  cases l with
  | one a =>
    cases r with
    | one b => exact .one (.two a b)
    | pair b c => rw [← List.append_assoc]; exact .one (.three a b c)
  | pair a b =>
    cases r with
    | one c => exact .one (.three a b c)
    | pair c d => exact .pair (.two a b) (.two c d)

theorem joinSide (d : Bool) (p : Tree i x) (q : Tree j y) (l : i≤j) :
    Carry j (cat d x y) := by
  induction j, l using Nat.le_induction generalizing y with
  | base =>
    cases d
    · exact .pair q p
    exact .pair p q
  | succ j l ih =>
    obtain ⟨a,b,rfl,w,z⟩ := peel d q
    have t := ih w
    cases d
    · exact (by simpa [cat,List.append_assoc] using carry z t)
    exact (by simpa [cat,List.append_assoc] using carry t z)

def Seq (h : ℕ) (x : List α) := x=[] ∧ h=0 ∨ Tree h x
def levels (i j : ℕ) := (i-j)+(j-i)+1

theorem join (p : Seq i x) (q : Seq j y) :
    ∃ k, Seq k (x++y) ∧ max i j≤k ∧ k≤max i j+1 ∧ levels i j≤max i j+1 := by
  rcases p with ⟨rfl,rfl⟩|p
  · exact ⟨j,by simpa using q,by omega,by omega,by unfold levels; omega⟩
  rcases q with ⟨rfl,rfl⟩|q
  · exact ⟨i,by simpa using (show Seq i _ from .inr p),by omega,by omega,by unfold levels; omega⟩
  have t : Carry (max i j) (x++y) := by
    rcases le_total i j with l|l
    · rw [max_eq_right l]; exact joinSide true p q l
    rw [max_eq_left l]; exact joinSide false q p l
  generalize x++y=w at t ⊢
  cases t with
  | one r => exact ⟨_,.inr r,le_rfl,by omega,by unfold levels; omega⟩
  | pair r s => exact ⟨_,.inr (.two r s),by omega,le_rfl,by unfold levels; omega⟩

/-- A finger splits at its leaf. At each ancestor at most two
siblings lie on either side. -/
inductive Side (h : ℕ) : List α → Prop
  | empty : Side h []
  | nonempty {s} : Carry h s → Side h s

inductive Finger (v : α) : ℕ → List α → List α → Prop
  | tip : Finger v 0 [] []
  | up {h : ℕ} {a b l r : List α} : Finger v h l r → Side h a → Side h b →
      Finger v (h+1) (a++l) (r++b)

theorem locate {e : α} (t : Tree h x) (p : e∈x) :
    ∃ l r, x=l++e::r ∧ Finger e h l r := by
  induction t with
  | leaf => simp at p; subst e; exact ⟨[],[],rfl,.tip⟩
  | two a b ia ib =>
    rcases List.mem_append.mp p with p|p
    · obtain ⟨l,r,rfl,f⟩ := ia p
      exact ⟨_,_,by simp,.up f .empty (.nonempty (.one b))⟩
    obtain ⟨l,r,rfl,f⟩ := ib p
    exact ⟨_,_,by simp,.up f (.nonempty (.one a)) .empty⟩
  | three a b c ia ib ic =>
    simp only [List.mem_append] at p
    rcases p with (p|p)|p
    · obtain ⟨l,r,rfl,f⟩ := ia p
      exact ⟨_,_,by simp,.up f .empty (.nonempty (.pair b c))⟩
    · obtain ⟨l,r,rfl,f⟩ := ib p
      exact ⟨_,_,by simp,.up f (.nonempty (.one a)) (.nonempty (.one c))⟩
    obtain ⟨l,r,rfl,f⟩ := ic p
    exact ⟨_,_,by simp,.up f (.nonempty (.pair a b)) .empty⟩


def extra (h i : ℕ) (s : List α) := if s.isEmpty then 0 else h-i+1

theorem more (d : Bool) (g : Carry h x) (u : Tree h y) : Tree (h+1) (cat d x y) := by
  cases d <;> cases g with
  | one a => first | exact .two u a | exact .two a u
  | pair a b =>
    first | exact .three a b u | simpa [cat] using Tree.three u a b

theorem attach (d : Bool) (p : Seq i x) (q : Side h y) (l : i≤h) :
    ∃ j, Seq j (cat d x y) ∧ j≤h+1 ∧ extra h i y + i ≤ j+1 := by
  cases q with
  | empty => exact ⟨i,by cases d <;> simpa [cat] using p,by omega,by simp [extra]⟩
  | nonempty q =>
    suffices z : ∃ j, Seq j (cat d x y) ∧ h≤j ∧ j≤h+1 by
      obtain ⟨j,r,f,m⟩ := z
      exact ⟨j,r,m,by unfold extra; split <;> omega⟩
    rcases p with ⟨rfl,rfl⟩|p
    · suffices z : ∃ j, Seq j y ∧ h≤j ∧ j≤h+1 by cases d <;> simpa [cat] using z
      cases q with
      | one t => exact ⟨_,.inr t,le_rfl,by omega⟩
      | pair t s => exact ⟨_,.inr (.two t s),by omega,le_rfl⟩
    cases q with
    | one t =>
      have c := joinSide d p t l
      generalize cat d x _ = w at c ⊢
      cases c with
      | one t => exact ⟨_,.inr t,le_rfl,by omega⟩
      | pair t s => exact ⟨_,.inr (.two t s),by omega,le_rfl⟩
    | pair t s =>
      refine ⟨h+1,.inr ?_,by omega,le_rfl⟩
      cases d
      · simpa [cat] using more false (joinSide false p s l) t
      simpa [cat] using more true (joinSide true p t l) s

inductive Work : List α → List α → ℕ → ℕ → ℕ → ℕ → Prop
  | tip : Work [] [] 0 0 0 0
  | up {h i j a b k : ℕ} {x y l r : List α} :
      Work l r h i j k → Side h x → Side h y → Seq a (x++l) → Seq b (r++y) →
      Work (x++l) (r++y) (h+1) a b (k+extra h i x+extra h j y+1)

theorem split {e : α} (p : Finger e h x y) :
    ∃ a b k, Work x y h a b k ∧ Seq a x ∧ Seq b y ∧ a≤h ∧ b≤h ∧ k≤3*h+a+b := by
  induction p with
  | tip =>
    exact ⟨_,_,_,.tip,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,le_rfl,le_rfl,le_rfl⟩
  | up _ l r ih =>
    obtain ⟨a,b,k,g,t,u,h,e,f⟩ := ih
    obtain ⟨i,y,z,v⟩ := attach false t l h
    obtain ⟨j,q,s,w⟩ := attach true u r e
    exact ⟨_,_,_,.up g l r y q,y,q,z,s,by omega⟩

theorem handle {e : α} (t : Tree h x) (p : e∈x) :
    ∃ l r i j k, x=l++e::r ∧ Work l r h i j k ∧ Seq i l ∧ Seq j r ∧
      k≤5*Nat.log 2 x.length := by
  obtain ⟨l,r,q,u⟩ := locate t p
  obtain ⟨i,j,k,w,a,b,g,h',z⟩ := split u
  have := (height t).2
  exact ⟨l,r,i,j,k,q,w,a,b,by omega⟩

end AlgorithmAnalysis.Sequence23
