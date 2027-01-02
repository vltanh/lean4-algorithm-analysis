module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Sparse Li Chao trees for integer affine functions on [a,a+2^h).
Queries carry an arbitrary initial ceiling. No finite infinity is needed. -/
@[expose] public section
namespace AlgorithmAnalysis.LiChao

structure Line where
  slope : ℤ
  offset : ℤ
  deriving Repr

def eval (f : Line) (x : ℤ) := f.slope * x + f.offset

def pair (f g : Line) (x : ℤ) :=
  if eval f x ≤ eval g x then (f,g) else (g,f)

theorem pair_spec (f g : Line) (m x : ℤ) :
    let p := pair f g m
    eval p.1 m ≤ eval p.2 m ∧
      min (eval p.1 x) (eval p.2 x) = min (eval f x) (eval g x) := by
  unfold pair
  split <;> simp [*,min_comm]; omega

private theorem dominates {f g : Line} {m x : ℤ} (h : eval f m ≤ eval g m)
    (s : (f.slope ≤ g.slope ∧ m ≤ x) ∨ (g.slope ≤ f.slope ∧ x ≤ m)) :
    eval f x ≤ eval g x := by
  have hz : 0 ≤ (g.slope-f.slope)*(x-m) := by
    rcases s with a|a
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e : eval g x - eval f x = eval g m - eval f m + (g.slope-f.slope)*(x-m) := by
    unfold eval
    ring
  omega

inductive Tree
  | empty
  | node (f : Line) (l r : Tree)
  deriving Repr
open Tree
inductive Visit | nodeVisit

def put (a : ℤ) (g : Line) : ℕ → Tree → Measured Visit Tree
  | _, empty => ⟨node g empty empty,1⟩
  | 0, node f l r => ⟨node (pair f g a).1 l r,1⟩
  | h+1, node f l r =>
    let m := a + 2^h
    let (u,v) := pair f g m
    if u.slope ≤ v.slope then
      let z := put a v h l
      ⟨node u z.value r,z.cost+1⟩
    else
      let z := put m v h r
      ⟨node u l z.value,z.cost+1⟩

def query (a x c : ℤ) : ℕ → Tree → Measured Visit ℤ
  | _, empty => .pure c
  | 0, node f _ _ => ⟨min (eval f x) c,1⟩
  | h+1, node f l r =>
    let m := a + 2^h
    let z := if x < m then query a x c h l else query m x c h r
    ⟨min (eval f x) z.value,z.cost+1⟩

def nodes : Tree → ℕ
  | empty => 0
  | node _ l r => nodes l + nodes r + 1

theorem query_cost (a x c : ℤ) (h : ℕ) (t : Tree) : (query a x c h t).cost ≤ h+1 := by
  induction h generalizing a t with
  | zero => cases t <;> simp [query,Measured.pure]
  | succ h ih =>
    cases t with
    | empty => simp [query,Measured.pure]
    | node f l r =>
      simp only [query]
      split <;> exact Nat.succ_le_succ (ih _ _)

theorem put_cost (a : ℤ) (g : Line) (h : ℕ) (t : Tree) :
    let z := put a g h t
    z.cost ≤ h+1 ∧ nodes z.value ≤ nodes t+1 := by
  induction h generalizing a g t with
  | zero => cases t <;> simp [put,nodes]
  | succ h ih =>
    cases t with
    | empty => simp [put,nodes]
    | node f l r =>
      simp only [put]
      generalize pair f g (a+2^h) = p
      rcases p with ⟨u,v⟩
      dsimp only
      split
      · have := ih a v l
        simp only [nodes]
        omega
      · have := ih (a+2^h) v r
        simp only [nodes]
        omega

private theorem fresh (a x c : ℤ) (h : ℕ) (g : Line) :
    (query a x c h (node g empty empty)).value = min (eval g x) c := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [query]
    split <;> simp [Measured.pure]

theorem put_spec (a x c : ℤ) (g : Line) (h : ℕ) (t : Tree)
    (lo : a ≤ x) (hi : x < a + 2^h) :
    (query a x c h (put a g h t).value).value =
      min (eval g x) (query a x c h t).value := by
  induction h generalizing a g t with
  | zero =>
    cases t with
    | empty => simp [put,query,Measured.pure]
    | node f l r =>
      have eq : x=a := by simp only [pow_zero] at hi; omega
      subst x
      simp only [put,query,pair]
      split <;> dsimp only <;> omega
  | succ h ih =>
    cases t with
    | empty => rw [put]; exact fresh _ _ _ _ _
    | node f l r =>
      rw [pow_succ] at hi
      have hp := pair_spec f g (a+2^h) x
      simp only [put,query]
      generalize pair f g (a+2^h) = p at hp ⊢
      rcases p with ⟨u,v⟩
      obtain ⟨hm,eq⟩ := hp
      dsimp only at hm eq ⊢
      by_cases hs : u.slope ≤ v.slope <;> by_cases hx : x < a+2^h <;>
        simp only [hs,hx,↓reduceIte,query]
      · rw [ih a v l lo hx]
        omega
      · have := dominates hm (x:=x) (.inl ⟨hs,by omega⟩)
        omega
      · have := dominates hm (x:=x) (.inr ⟨by omega,by omega⟩)
        omega
      · rw [ih (a+2^h) v r (by omega) (by omega)]
        omega

def build (a : ℤ) (h : ℕ) : List Line → Measured Visit Tree
  | [] => .pure empty
  | f::fs => (build a h fs).bind (put a f h)

theorem build_spec (a x c : ℤ) (h : ℕ) (fs : List Line)
    (lo : a ≤ x) (hi : x < a + 2^h) :
    let z := build a h fs
    (query a x c h z.value).value = fs.foldr (fun f b => min (eval f x) b) c ∧
      z.cost ≤ fs.length*(h+1) ∧ nodes z.value ≤ fs.length := by
  induction fs with
  | nil => simp [build,Measured.pure,query,nodes]
  | cons f fs ih =>
    obtain ⟨v,b,n⟩ := ih
    obtain ⟨p,q⟩ := put_cost a f h (build a h fs).value
    simp only [build,Measured.bind,List.foldr_cons,List.length_cons,Nat.succ_mul,
      put_spec a x c f h _ lo hi,v]
    exact ⟨trivial,Nat.add_le_add b p,by omega⟩

theorem size_cost (a : ℤ) (f : Line) (h : ℕ) (t : Tree) :
    (put a f h t).cost ≤ nodes t + 1 := by
  induction h generalizing a f t with
  | zero => cases t <;> simp [put,nodes]
  | succ h ih =>
    cases t with
    | empty => simp [put,nodes]
    | node g l r =>
      simp only [put,nodes]
      generalize pair g f (a+2^h) = p
      rcases p with ⟨u,v⟩
      dsimp only
      split
      · have := ih a v l
        dsimp only; omega
      · have := ih (a+2^h) v r
        dsimp only; omega

def budget (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => budget h n + min (n+1) (h+1)

theorem build_bound (a : ℤ) (h : ℕ) (fs : List Line) :
    (build a h fs).cost ≤ budget h fs.length ∧ nodes (build a h fs).value ≤ fs.length := by
  induction fs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons f fs ih =>
    obtain ⟨b,n⟩ := ih
    obtain ⟨p,q⟩ := put_cost a f h (build a h fs).value
    have := size_cost a f h (build a h fs).value
    simp only [build,Measured.bind,List.length_cons,budget]
    omega

def spine (f : Line) : ℕ → ℕ → Tree
  | _,0 => empty
  | 0,_+1 => node f empty empty
  | h+1,n+1 => node f (spine f h n) empty

private theorem repeat_put (a : ℤ) (f : Line) (h n : ℕ) :
    put a f h (spine f h n) = ⟨spine f h (n+1),min (n+1) (h+1)⟩ := by
  induction h generalizing n with
  | zero => cases n <;> simp [spine,put,pair]
  | succ h ih =>
    cases n with
    | zero => simp [spine,put]
    | succ n => simp [spine,put,pair,ih]

theorem sharp (a : ℤ) (f : Line) (h n : ℕ) :
    build a h (List.replicate n f) = ⟨spine f h n,budget h n⟩ := by
  induction n with
  | zero => simp [build,Measured.pure,spine,budget]
  | succ n ih => simp [List.replicate_succ,build,ih,Measured.bind,repeat_put,budget]

theorem query_sharp (a c : ℤ) (f : Line) (h : ℕ) :
    (query a a c h (build a h (List.replicate (h+1) f)).value).cost = h+1 := by
  rw [sharp]
  dsimp only
  induction h with
  | zero => rfl
  | succ h ih =>
    have pos : (0 : ℤ) < 2^h := pow_pos (by decide) _
    simp only [spine,query,ite_eq_left (show a < a+2^h by omega),ih]

end AlgorithmAnalysis.LiChao
