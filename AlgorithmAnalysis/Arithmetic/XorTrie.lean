module
public import AlgorithmAnalysis.Arithmetic.XorWords
import Mathlib.Tactic.Tauto

/-!
# Binary tries for maximum XOR

A trie contains at least one word. Each internal node either forces the
next bit or offers both choices. At a fork, prefer the bit opposite the
query. All lower bits together cannot overturn this comparison.
-/

@[expose] public section
namespace AlgorithmAnalysis.XorTrie
open XorWords Measured
variable {w x y z : ℕ} {b : Bool} {xs : List ℕ}

inductive Trie : ℕ → Type
  | leaf : Trie 0
  | one {w : ℕ} (bit : Bool) (child : Trie w) : Trie (w+1)
  | both {w : ℕ} (left right : Trie w) : Trie (w+1)

def Side (w : ℕ) (b : Bool) (P : ℕ → Prop) (z : ℕ) : Prop :=
  ∃ y, P y ∧ z = XorWords.join w b y

def Member : {w : ℕ} → Trie w → ℕ → Prop
  | 0, .leaf, z => z = 0
  | w+1, .one b t, z => Side w b (Member t) z
  | w+1, .both l r, z => Side w false (Member l) z ∨ Side w true (Member r) z

theorem small (t : Trie w) (h : Member t z) : z < 2^w := by
  induction t generalizing z with
  | leaf => simp [Member] at h; simp [h]
  | one b t ih =>
    obtain ⟨y,h,rfl⟩ := h
    exact join_bound _ (ih h)
  | both l r il ir =>
    rcases h with ⟨y,h,rfl⟩ | ⟨y,h,rfl⟩
    · exact join_bound _ (il h)
    · exact join_bound _ (ir h)

inductive Branch | level

def singleton : (w : ℕ) → ℕ → Measured Branch (Trie w)
  | 0, _ => .pure .leaf
  | w+1, x =>
    (tick Branch (x.testBit w)).bind fun b =>
      (singleton w (XorWords.join w b x)).map (Trie.one b)

theorem singleton_cost (w x : ℕ) : (singleton w x).cost = w := by
  induction w generalizing x <;>
    simp_all [singleton, Measured.pure, Measured.bind, Measured.map, Nat.add_comm]

theorem singleton_spec (hx : x < 2^w) (z : ℕ) : Member (singleton w x).value z ↔ z = x := by
  induction w generalizing x z with
  | zero => have : x = 0 := by simpa using hx
            simp [singleton, Measured.pure, Member, this]
  | succ w ih =>
    simp only [singleton, Measured.bind, tick_value, Measured.map, Member, Side, ih (peel hx)]
    simp

def insert : {w : ℕ} → Trie w → ℕ → Measured Branch (Trie w)
  | 0, .leaf, _ => .pure .leaf
  | w+1, .one bit child, x =>
    (tick Branch (x.testBit w)).bind fun b =>
      let y := XorWords.join w b x
      if b = bit then (insert child y).map (Trie.one b)
      else (singleton w y).map fun t => if b then .both child t else .both t child
  | w+1, .both l r, x =>
    (tick Branch (x.testBit w)).bind fun b =>
      let y := XorWords.join w b x
      if b then (insert r y).map (Trie.both l)
      else (insert l y).map (fun t => .both t r)

theorem insert_cost (t : Trie w) (x : ℕ) : (insert t x).cost = w := by
  induction t generalizing x with
  | leaf => rfl
  | @one w bit t ih =>
    by_cases h : x.testBit w = bit <;>
      simp [insert, Measured.bind, Measured.map, h, ih, singleton_cost, Nat.add_comm]
  | @both w l r il ir =>
    cases h : x.testBit w <;>
      simp [insert, Measured.bind, Measured.map, h, il, ir, Nat.add_comm]

theorem side_insert (t : Trie w) (u : Trie w)
    (h : ∀ y, Member u y ↔ y = XorWords.join w b x ∨ Member t y) :
    Side w b (Member u) z ↔ z = x ∨ Side w b (Member t) z := by
  simp only [Side, h, or_and_right, exists_or]
  simp

theorem insert_spec (t : Trie w) (hx : x < 2^w) (z : ℕ) :
    Member (insert t x).value z ↔ z = x ∨ Member t z := by
  induction t generalizing x z with
  | leaf =>
    have : x = 0 := by simpa using hx
    simp [insert, Measured.pure, Member, this]
  | @one w bit t ih =>
    simp only [insert, Measured.bind, tick_value, Member]
    have low := peel hx
    by_cases e : x.testBit w = bit
    · simp only [← e, ite_true]
      exact side_insert t _ (ih low)
    · cases eq : x.testBit w <;> rw [eq] at e low <;> cases bit <;>
        first | contradiction | simp [Measured.map, Member, Side, singleton_spec low, or_comm]
  | @both w l r il ir =>
    have low := peel hx
    simp only [insert, Measured.bind, tick_value, Member]
    cases e : x.testBit w <;> rw [e] at low
    · simp only [Bool.false_eq_true, ite_false, Measured.map, Member]
      rw [side_insert l _ (il low)]
      tauto
    · simp only [ite_true, Measured.map, Member]
      rw [side_insert r _ (ir low)]
      tauto

def build (w x : ℕ) : List ℕ → Measured Branch (Trie w)
  | [] => singleton w x
  | y::ys => (build w x ys).bind fun t => insert t y

theorem build_cost (w x : ℕ) (xs : List ℕ) : (build w x xs).cost = (xs.length+1)*w := by
  induction xs with
  | nil => simp [build, singleton_cost]
  | cons y ys ih => simp only [build, Measured.bind, ih, insert_cost, List.length_cons,
      Nat.succ_mul]

theorem build_spec (bound : ∀ y ∈ x::xs, y < 2^w) (z : ℕ) :
    Member (build w x xs).value z ↔ z ∈ x::xs := by
  induction xs with
  | nil => simpa [build] using singleton_spec (bound x List.mem_cons_self) z
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at bound
    simp only [build, Measured.bind, insert_spec _ bound.2.1, List.mem_cons,
      ih (by simp only [List.forall_mem_cons]; exact ⟨bound.1,bound.2.2⟩)]
    tauto

def query : {w : ℕ} → Trie w → ℕ → Measured Branch ℕ
  | 0, .leaf, x => .pure x
  | w+1, .one b t, x => (tick Branch ()).bind fun _ => query t (x ^^^ mask w b)
  | w+1, .both l r, x =>
    (tick Branch ()).bind fun _ =>
      if x.testBit w then query l (x ^^^ mask w false) else query r (x ^^^ mask w true)

theorem query_cost (t : Trie w) (x : ℕ) : (query t x).cost = w := by
  induction t generalizing x with
  | leaf => rfl
  | one _ _ ih => simp [query, Measured.bind, ih, Nat.add_comm]
  | both _ _ il ir =>
    simp only [query, Measured.bind, tick_cost]
    split <;> simp [il, ir, Nat.add_comm]

structure Best (P : ℕ → Prop) (x result : ℕ) : Prop where
  witness : ∃ y, P y ∧ result = x ^^^ y
  bound : ∀ y, P y → x ^^^ y ≤ result

theorem lift {P : ℕ → Prop} (h : Best P (x ^^^ mask w b) z) :
    Best (Side w b P) x z := by
  obtain ⟨y,hy,eq⟩ := h.witness
  refine ⟨⟨_,⟨y,hy,rfl⟩,eq.trans (Nat.xor_assoc _ _ _)⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  simpa only [Nat.xor_assoc, XorWords.join] using h.bound _ hu

theorem prefer {t u : Trie w} {b c : Bool} (hi : (x.testBit w ^^ b) = true)
    (lo : (x.testBit w ^^ c) = false) (h : Best (Side w b (Member t)) x z) :
    Best (fun y => Side w b (Member t) y ∨ Side w c (Member u) y) x z := by
  obtain ⟨y,hy,eq⟩ := h.witness
  refine ⟨⟨_,.inl hy,eq⟩,fun v hv => ?_⟩
  rcases hv with hv | hv
  · exact h.bound v hv
  obtain ⟨i,ih,rfl⟩ := hy
  obtain ⟨j,jh,rfl⟩ := hv
  rw [eq]
  apply Nat.le_of_lt
  apply dominates (join_bound b (small _ ih)) (join_bound c (small _ jh))
  · rw [Nat.testBit_xor, join_bit _ (small _ ih), hi]
  · rw [Nat.testBit_xor, join_bit _ (small _ jh), lo]

theorem query_spec (t : Trie w) (x : ℕ) : Best (Member t) x (query t x).value := by
  induction t generalizing x with
  | leaf => constructor <;> simp [query, Measured.pure, Member]
  | one _ _ ih => exact lift (ih _)
  | @both w l r il ir =>
    simp only [query, Measured.bind]
    split
    next bit =>
      exact prefer (t := l) (u := r) (b := false) (c := true)
        (by simp [bit]) (by simp [bit]) (lift (il _))
    next bit =>
      have best := prefer (t := r) (u := l) (b := true) (c := false) (x := x)
        (by simp [bit]) (by simp [bit]) (lift (ir _))
      have eq : Member (.both l r) = fun y => Side w true (Member r) y ∨ Side w false (Member l) y :=
        funext fun _ => propext or_comm
      rw [eq]
      exact best

theorem answers (bound : ∀ y ∈ x::xs, y < 2^w) (key : ℕ) :
    Best (fun y => y ∈ x::xs) key (query (build w x xs).value key).value := by
  have eq : Member (build w x xs).value = fun y => y ∈ x::xs :=
    funext fun y => propext (build_spec bound y)
  rw [← eq]
  exact query_spec _ _

def queryMany (w x : ℕ) (xs keys : List ℕ) :=
  (build w x xs).bind fun t => batch (query t) keys

theorem queryMany_spec (bound : ∀ y ∈ x::xs, y < 2^w) (keys : List ℕ) :
    let z := queryMany w x xs keys
    List.Forall₂ (Best (fun y => y ∈ x::xs)) keys z.value ∧
    z.cost = (xs.length+1)*w + keys.length*w := by
  have h := batch_spec (query (build w x xs).value) keys (fun _ => w)
    (Best (fun y => y ∈ x::xs)) (fun key _ => ⟨Nat.le_of_eq (query_cost _ _), answers bound key⟩)
  refine ⟨h.2, ?_⟩
  simp [queryMany, Measured.bind, build_cost, (batch_exact _ _).2, query_cost]
  clear h
  induction keys with
  | nil => simp
  | cons k ks ih => simp [ih, Nat.succ_mul, Nat.add_comm]

end AlgorithmAnalysis.XorTrie
