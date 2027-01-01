module
public import AlgorithmAnalysis.Advanced.DynamicPath
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

/-! Standard two-pass pairing heaps with leftmost child insertion.
The measure counts links (one comparison each). Handles supply the
sibling splice. Binary subtree masses are for the proof only. -/
@[expose] public section
namespace AlgorithmAnalysis.Pairing

inductive Forest
  | nil
  | node (key : ℕ) (children siblings : Forest)
open Forest

def mass : Forest → ℕ
  | nil => 0
  | node _ a r => mass a + 1 + mass r

def roots : Forest → ℕ
  | nil => 0
  | node _ _ r => 1 + roots r

def bag : Forest → Multiset ℕ
  | nil => 0
  | node x a r => {x} + bag a + bag r

def pot : Forest → ℕ
  | nil => 0
  | node x a r => pot a + pot r + Nat.log 2 (mass (node x a r))

inductive Ordered : ℕ → Forest → Prop
  | nil {l} : Ordered l .nil
  | cons {x l a r} : l ≤ x → Ordered x a → Ordered l r → Ordered l (.node x a r)

theorem weaken {x y f} (h : Ordered x f) (le : y ≤ x) : Ordered y f := by
  induction h with
  | nil => exact .nil
  | cons d a _ _ i => exact .cons (le.trans d) a (i le)

theorem least {x f} (h : Ordered x f) (z : ℕ) (m : z ∈ bag f) : x ≤ z := by
  induction h with
  | nil => simp [bag] at m
  | cons le _ _ i j =>
    simp only [bag,Multiset.mem_add,Multiset.mem_singleton] at m
    rcases m with (rfl|t)|t
    · exact le
    · exact le.trans (i t)
    · exact j t

/-- Link two trees and put the resulting tree in front of r. -/
def attach (x : ℕ) (a : Forest) (y : ℕ) (b r : Forest) : Forest :=
  if x ≤ y then node x (node y b a) r else node y (node x a b) r

theorem link (x y : ℕ) (a b r : Forest) :
    let f := attach x a y b r
    let t := mass a + 1 + mass b
    roots f = 1 + roots r ∧ mass f = t + 1 + mass r ∧
    bag f = {x} + bag a + ({y} + bag b) + bag r ∧
    pot f = pot a + pot b + pot r + Nat.log 2 t + Nat.log 2 (t+1+mass r) := by
  simp only [attach]
  split <;> simp only [roots,mass,bag,pot] <;> refine ⟨trivial,?_,?_,?_⟩
  all_goals first | trivial | omega | ac_rfl

theorem link_order {x y l : ℕ} {a b r : Forest} (hx : l ≤ x) (hy : l ≤ y)
    (ha : Ordered x a) (hb : Ordered y b) (hr : Ordered l r) :
    Ordered l (attach x a y b r) := by
  unfold attach
  split
  · exact .cons hx (.cons (by assumption) hb ha) hr
  · exact .cons hy (.cons (by omega) ha hb) hr

def pairs : Forest → Forest
  | node x a (node y b r) => attach x a y b (pairs r)
  | f => f

def combine (x : ℕ) (a : Forest) : Forest → Forest
  | nil => node x a nil
  | node y b r => attach x a y b r

def assemble : Forest → Forest
  | nil => nil
  | node x a r => combine x a (assemble r)

def pop (children : Forest) := assemble (pairs children)

theorem first (f : Forest) :
    mass (pairs f) = mass f ∧ bag (pairs f) = bag f ∧
    roots (pairs f) + roots f / 2 = roots f ∧
    roots f / 2 + pot (pairs f) ≤ pot f + 2 * Nat.log 2 (mass f) := by
  induction f using pairs.induct with
  | case1 x a y b r ih =>
    obtain ⟨h,g,c,p⟩ := ih
    obtain ⟨d,e,i,j⟩ := link x y a b (pairs r)
    rw [pairs,d,e,i,j,h,g]
    simp only [mass,bag,roots,pot]
    refine ⟨by omega,by ac_rfl,by omega,?_⟩
    let t := mass a + 1 + mass b
    have eq : mass a + 1 + (mass b + 1 + mass r) = t + 1 + mass r := by dsimp [t];omega
    rw [eq]
    have l := Nat.log_mono_right (b:=2) (show mass r ≤ mass b + 1 + mass r by omega)
    by_cases z : mass r = 0
    · have rr : r = nil := by cases r <;> simp [mass] at *
      subst r
      have u := Nat.log_mono_right (b:=2) (show t ≤ t + 1 + mass nil by omega)
      have w := DynamicPath.gap (x:=1) (y:=t+1+mass nil) (by decide) (by dsimp [t];omega)
      simp only [t,pairs,roots,pot,mass,Nat.log_zero_right] at *
      omega
    have u := DynamicPath.apart (show 0 < t by dsimp [t];omega)
      (Nat.pos_of_ne_zero z) (show t + mass r ≤ t + 1 + mass r by omega)
    simp only [t] at u ⊢
    omega
  | case2 f no =>
    rw [pairs] <;> try exact no
    have : roots f ≤ 1 := by
      cases f with
      | nil => simp [roots]
      | node x a r => cases r <;> first | simp [roots];done | exact (no _ _ _ _ _ rfl).elim
    exact ⟨rfl,rfl,by omega,by omega⟩


theorem second (f : Forest) :
    mass (assemble f) = mass f ∧ bag (assemble f) = bag f ∧
    roots (assemble f) = min 1 (roots f) ∧
    pot (assemble f) ≤ pot f + Nat.log 2 (mass f) := by
  induction f with
  | nil => simp [assemble,roots,pot]
  | node x a r _ ih =>
    rw [assemble]
    obtain ⟨h,g,c,p⟩ := ih
    cases e : assemble r with
    | nil =>
      rw [e,mass] at h
      have : r = nil := by cases r <;> simp [mass] at *; omega
      subst r
      simp [combine,roots]
    | node y b s =>
      rw [e] at h g c p
      have : s = nil := by cases s <;> simp [roots] at c ⊢; omega
      subst s
      obtain ⟨d,u,i,j⟩ := link x y a b nil
      rw [combine,d,u,i,j]
      simp only [mass,bag,roots,pot,add_zero] at *
      have le := Nat.log_mono_right (b:=2)
        (show mass a + 1 + mass b ≤ mass a + 1 + mass b + 1 by omega)
      rw [← h, ← g]
      simp only [add_assoc] at le ⊢
      rw [← h] at p
      exact ⟨trivial,trivial,by omega,by omega⟩

theorem sorted {l : ℕ} {f : Forest} (h : Ordered l f) :
    Ordered l (pop f) := by
  have p : Ordered l (pairs f) := by
    induction f using pairs.induct with
    | case1 x a y b r i =>
      cases h with
      | cons hx ha h =>
        cases h with
        | cons hy hb t => exact link_order hx hy ha hb (i t)
    | case2 f n => rw [pairs] <;> assumption
  unfold pop
  generalize pairs f = s at p ⊢
  clear h
  induction p with
  | nil => exact .nil
  | @cons x l a r hx ha _ _ i =>
    rw [assemble]
    generalize assemble r = q at i ⊢
    cases i with
    | nil => exact .cons hx ha .nil
    | cons hy hb hr => exact link_order hx hy ha hb hr

/-- Actual link counts in the two passes. -/
def links (f : Forest) := roots f / 2 + (roots (pairs f) - 1)

theorem deletion (x : ℕ) (f : Forest) :
    links f = roots f - 1 ∧
    bag (pop f) = bag f ∧ mass (pop f) = mass f ∧ roots (pop f) ≤ 1 ∧
    links f + 2 * pot (pop f) ≤ 2 * pot (node x f nil) + 4 * Nat.log 2 (mass f) := by
  obtain ⟨h,g,c,p⟩ := first f
  obtain ⟨h',g',c',p'⟩ := second (pairs f)
  rw [h] at p'
  have b := Nat.log_mono_right (b:=2) (show mass f ≤ mass f + 1 + mass nil by omega)
  unfold links pop
  simp only [pot,mass] at b ⊢
  exact ⟨by omega,g'.trans g,h'.trans h,by omega,by omega⟩


def leftCount : Forest → ℕ
  | node _ _ (node _ _ r) => 1 + leftCount r
  | _ => 0

def rightCount : Forest → ℕ
  | nil => 0
  | node _ _ r => rightCount r + min 1 (roots (assemble r))

theorem counted (f : Forest) : leftCount f + rightCount (pairs f) = links f := by
  have a : leftCount f = roots f / 2 := by
    induction f using leftCount.induct with
    | case1 _ _ _ _ _ i => rw [leftCount, roots, roots];omega
    | case2 g n =>
      rw [leftCount] <;> try exact n
      cases g with
      | nil => rfl
      | node x a r => cases r <;> first | simp [roots];done | exact (n _ _ _ _ _ rfl).elim
  have b (g : Forest) : rightCount g = roots g - 1 := by
    induction g with
    | nil => rfl
    | node x a r _ i => rw [rightCount,i,(second r).2.2.1,roots];omega
  rw [a,b,links]

/-- Cut a single node and its child list, leaving its siblings in place. -/
inductive Cut (y : ℕ) (b : Forest) : Forest → Forest → Prop
  | here {r} : Cut y b (node y b r) r
  | down {x a c r} : Cut y b a c → Cut y b (node x a r) (node x c r)
  | next {x a r s} : Cut y b r s → Cut y b (node x a r) (node x a s)

theorem splice {y b f g} (d : Cut y b f g) :
    mass f = mass g + 1 + mass b ∧ bag f = bag g + {y} + bag b ∧
    pot g + pot b + Nat.log 2 (mass b + 1) ≤ pot f := by
  induction d with
  | @here r =>
    have := Nat.log_mono_right (b:=2) (show mass b + 1 ≤ mass b + 1 + mass r by omega)
    simp only [mass,bag,pot]
    exact ⟨by omega,by ac_rfl,by omega⟩
  | @down x a c r _ ih =>
    obtain ⟨e,i,j⟩ := ih
    have := Nat.log_mono_right (b:=2)
      (show mass c + 1 + mass r ≤ mass a + 1 + mass r by omega)
    simp only [mass,bag,pot,i]
    exact ⟨by omega,by ac_rfl,by omega⟩
  | @next x a r s _ ih =>
    obtain ⟨e,i,j⟩ := ih
    have := Nat.log_mono_right (b:=2)
      (show mass a + 1 + mass s ≤ mass a + 1 + mass r by omega)
    simp only [mass,bag,pot,i]
    exact ⟨by omega,by ac_rfl,by omega⟩

theorem remains {y b f g l} (d : Cut y b f g) (h : Ordered l f) :
    Ordered l g ∧ Ordered y b := by
  induction d generalizing l with
  | here => cases h with | cons _ i j => exact ⟨j,i⟩
  | down _ ih =>
    cases h with
    | cons m i j =>
      obtain ⟨e,k⟩ := ih i
      exact ⟨.cons m e j,k⟩
  | next _ ih =>
    cases h with
    | cons m i j =>
      obtain ⟨e,k⟩ := ih j
      exact ⟨.cons m i e,k⟩

/-- Relink even if the new key still exceeds its old parent's key. -/
def lower (x : ℕ) (g : Forest) (z : ℕ) (b : Forest) := attach x g z b nil

theorem decrease {x y z b f g} (d : Cut y b f g) (lt : z ≤ y) (h : Ordered x f) :
    let t := lower x g z b
    Ordered 0 t ∧ roots t = 1 ∧ mass t = mass (node x f nil) ∧
    bag t + {y} = bag (node x f nil) + {z} ∧
    pot t + Nat.log 2 (mass b + 1) ≤ pot (node x f nil) + Nat.log 2 (mass f) := by
  obtain ⟨e,i,j⟩ := splice d
  obtain ⟨u,v⟩ := remains d h
  obtain ⟨a,c,w,p⟩ := link x z g b nil
  refine ⟨link_order (Nat.zero_le _) (Nat.zero_le _) u (weaken v lt) .nil,a,?_⟩
  simp only [lower,c,w,p,mass,bag,pot,i,e,add_zero]
  exact ⟨trivial,by ac_rfl,by omega⟩

theorem meld (x y : ℕ) (a b : Forest) :
    let f := attach x a y b nil
    let l := Nat.log 2 (mass a + 1)
    let r := Nat.log 2 (mass b + 1)
    pot f + min l r ≤ pot (node x a nil) + pot (node y b nil) +
      Nat.log 2 (mass f - 1) + 1 := by
  have bound (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (e : w = u + v) :
      Nat.log 2 w ≤ max (Nat.log 2 u) (Nat.log 2 v) + 1 := by
    rcases le_total u v with h|h
    · have := Nat.log_mono_right (b:=2) (show w ≤ v * 2 by omega)
      rw [Nat.log_mul_base (by decide) hv.ne'] at this
      omega
    have := Nat.log_mono_right (b:=2) (show w ≤ u * 2 by omega)
    rw [Nat.log_mul_base (by decide) hu.ne'] at this
    omega
  obtain ⟨_,u,_,p⟩ := link x y a b nil
  have := bound (mass a+1) (mass b+1) (mass a+1+mass b+1) (by omega) (by omega) (by omega)
  simp only [u,p,mass,pot,add_zero,Nat.add_sub_cancel]
  omega


/-- Charge a logarithm of a ratio, rounded at both endpoints. -/
def fee (n m : ℕ) := 2 * (Nat.log 2 n - Nat.log 2 m) + 1

def credit (s : List Forest) := (s.map (fun t => 2 * pot t)).sum

/-- Mixed heaps. Insert creates a singleton and optionally melds.
The two counters record real links and the proposed charges, respectively. -/
inductive Run : List Forest → List Forest → ℕ → ℕ → Prop
  | start (x) : Run [] [node x nil nil] 0 0
  | empty : Run [nil] [] 0 0
  | unite (x y a b) : Run [node x a nil,node y b nil] [attach x a y b nil] 1
      (fee (mass a + 1 + mass b) (min (mass a+1) (mass b+1)) + 2)
  | root {x z a} : z ≤ x → Run [node x a nil] [node z a nil] 0 0
  | dec {x y z b f g} : Cut y b f g → z ≤ y → Ordered x f →
      Run [node x f nil] [lower x g z b] 1 (fee (mass f) (mass b + 1))
  | delete (x f) : Run [node x f nil] [pop f] (links f) (4 * Nat.log 2 (mass f))
  | reorder {s t} : s.Perm t → Run s t 0 0
  | frame {s t c d} (f) : Run s t c d → Run (f::s) (f::t) c d
  | seq {s t u a b c d} : Run s t a b → Run t u c d → Run s u (a+c) (b+d)

theorem amortized {s t a b} (h : Run s t a b) :
    a + credit t ≤ credit s + b := by
  induction h with
  | start => simp [credit,pot,mass]
  | empty => simp [credit,pot]
  | unite x y a b =>
    have := meld x y a b
    dsimp only at this
    rw [(link x y a b nil).2.1] at this
    have m := Nat.log_mono_right (b:=2) (min_le_left (mass a+1) (mass b+1))
    have k := Nat.log_mono_right (b:=2) (min_le_right (mass a+1) (mass b+1))
    simp only [mass,add_zero,Nat.add_sub_cancel] at this
    simp only [credit,fee,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  | root => simp [credit,pot,mass]
  | dec d lt h =>
    have := (decrease d lt h).2.2.2.2
    simp [credit,fee]
    omega
  | delete x f =>
    simp only [credit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (deletion x f).2.2.2.2
  | reorder p => simp only [credit,(p.map (fun t => 2 * pot t)).sum_eq,zero_add,add_zero,le_refl]
  | frame _ _ ih => simp only [credit,List.map_cons,List.sum_cons] at ih ⊢;omega
  | seq _ _ i j => omega

/-- A star under a single internal node. Cut its leaves from right
below that node and make each one a direct child of the minimum. -/
def repeatLeaf (x : ℕ) : ℕ → Forest → Forest
  | 0, f => f
  | n+1, f => node x nil (repeatLeaf x n f)

def star (n m : ℕ) := repeatLeaf 2 n (node 1 (repeatLeaf 3 m nil) nil)

theorem star_shape (n m : ℕ) :
    roots (star n m) = n+1 ∧ mass (star n m) = n+1+m ∧ Ordered 0 (star n m) := by
  induction n with
  | zero =>
    have t : mass (repeatLeaf 3 m nil) = m ∧ Ordered 1 (repeatLeaf 3 m nil) := by
      induction m with
      | zero => exact ⟨rfl,.nil⟩
      | succ m ih => exact ⟨by simp only [repeatLeaf,mass,ih.1];omega,
          .cons (by decide) .nil ih.2⟩
    exact ⟨rfl,by simp only [star,repeatLeaf,mass,t.1];omega,.cons (by decide) t.2 .nil⟩
  | succ n ih =>
    change roots (node 2 nil (star n m)) = _ ∧ mass (node 2 nil (star n m)) = _ ∧ _
    exact ⟨by rw [roots,ih.1];omega,by rw [mass,mass,ih.2.1];omega,
      .cons (by decide) .nil ih.2.2⟩

theorem moves (m n : ℕ) : ∃ b,
    Run [node 0 (star n m) nil] [node 0 (star (n+m) 0) nil] m b := by
  induction m generalizing n with
  | zero => exact ⟨0,.root le_rfl⟩
  | succ m ih =>
    have cut : Cut 3 nil (star n (m+1)) (star n m) := by
      induction n with
      | zero => exact .down .here
      | succ _ i => exact .next i
    have d := Run.dec cut (show 2 ≤ 3 by decide) (star_shape n (m+1)).2.2
    obtain ⟨b,h⟩ := ih (n+1)
    rw [show n+(m+1) = n+1+m by omega]
    have t := Run.seq d h
    rw [Nat.add_comm 1 m] at t
    exact ⟨_,t⟩

theorem deferred (k : ℕ) : links (star 0 k) = 0 ∧ links (star k 0) = k ∧
    ∃ b, Run [node 0 (star 0 k) nil] [pop (star k 0)] (2*k) b := by
  have a := (deletion 0 (star 0 k)).1
  have d := (deletion 0 (star k 0)).1
  rw [(star_shape 0 k).1] at a
  rw [(star_shape k 0).1,Nat.add_sub_cancel] at d
  obtain ⟨b,h⟩ := moves k 0
  rw [zero_add] at h
  have t := Run.seq h (Run.delete 0 (star k 0))
  rw [d,← two_mul] at t
  exact ⟨a,d,_,t⟩


/-! Audit of the transfer argument in Xu and Tarjan, arXiv:2612.27212v1.
These are separate implications. They do not identify a rank history
for a concrete execution of Run. -/

/-- Positive post-link ranks in Lemma 5.14. -/
theorem rank_drop (v u w : ℝ) (h : (2:ℝ)^w ≤ 2^v - 2^u) (s : v-u ≤ 1) :
    w ≤ v-1 := by
  have a : (2:ℝ)^(v-1) ≤ 2^u :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have b : (2:ℝ)^v = 2^(v-1)*2 := by
    conv => lhs;arg 2;rw [← sub_add_cancel v 1]
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  by_contra! hw
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hw
  linarith

/-- A small-rank exception costs one. Other pass-two links pay their
own charge, and unused nonnegative ranks can be discarded. -/
theorem threshold {α : Type} (r p : Finset α) (w : α → ℝ) (hp : p ⊆ r)
    (hn : ∀ i ∈ r, 0 ≤ w i) :
    (p.card : ℝ) ≤ (∑ i ∈ r, w i) + (p.filter (fun i => w i < 1)).card := by
  have l : (∑ i ∈ p, w i) ≤ ∑ i ∈ r, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hp (fun i hi _ => hn i hi)
  have d : (∑ _i ∈ p, (1:ℝ)) ≤ ∑ i ∈ p, (w i + if w i < 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have := hn i (hp hi)
    split <;> linarith
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at d
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at d
  linarith

/-- Aggregate inputs of the last counting argument. The variables
A,M,D,Z count inserts, melds, decreases and deletions. L,H sum
log log sizes on decreases and log sizes on deletions. B is the
unabsorbed rank budget, S the weight, P the pass-two count. -/
def accounts (A M D Z L H B G S P I O T : ℝ) : Prop :=
  G ≤ 12*L + 9*D + 39*H + 37*Z ∧
  S ≤ I/8 + B ∧
  P ≤ S + 3*L + D + 7*H + 8*Z ∧
  I ≤ 4*P + 4*G + 5*A + 8*D ∧
  O ≤ I + 6*G + A + D ∧
  T ≤ A + M + D + 2*(I+O)

theorem transfer {A M D Z L H B G S P I O T : ℝ}
    (p : accounts A M D Z L H B G S P I O T) :
    T ≤ 32*B + 624*L + 495*D + 1940*H + 1884*Z + 43*A + M := by
  obtain ⟨g,s,h,i,o,t⟩ := p
  linarith

/-- A quadratic budget already permits superlinear *abstract* counts
even with nonnegative weights and zero small-rank exceptions.
This refutes an inference from these inequalities alone. -/
theorem insufficient (c : ℝ) (hc : 0 ≤ c) :
    ∃ l : ℝ, 1 ≤ l ∧
      accounts 0 0 1 0 l 0 (l^2) 0 (2*l^2) (2*l^2) (8*l^2) (8*l^2) (32*l^2) ∧
      c*(l+1) < 32*l^2 := by
  refine ⟨c+1,by linarith,?_,?_⟩
  · unfold accounts
    constructor <;> repeat' first | constructor | nlinarith
  · nlinarith [sq_nonneg c]

end AlgorithmAnalysis.Pairing
