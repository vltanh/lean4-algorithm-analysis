module
public import AlgorithmAnalysis.DataStructures.MonotoneHull
import Mathlib.Tactic.Ring

/-!
# Minimum cost of forward jumps

A jump from height s to height t costs the squared height difference
plus a fixed fee. The traveler must reach the final stone and may visit
any subsequence of the intermediate stones. The fee and the heights
are integers. Heights along the input are nondecreasing.
-/

@[expose] public section
namespace AlgorithmAnalysis.SquaredJumps
open LiChao MonotoneHull

def energy (k t : ℤ) : ℤ → List ℤ → ℤ
  | s,[] => (t-s)^2+k
  | s,x::xs => (x-s)^2+k+energy k t x xs

def line (s d : ℤ) : Line := ⟨-2*s,d+s^2⟩
def quote (k t : ℤ) (f : Line) := eval f t+t^2+k

theorem quote_eq (k s d t : ℤ) : quote k t (line s d) = d+(t-s)^2+k := by
  simp only [quote,eval,line]
  ring

theorem via (k s t x : ℤ) (xs : List ℤ) :
    energy k t s (xs ++ [x]) = quote k t (line x (energy k x s xs)) := by
  rw [quote_eq]
  induction xs generalizing s with
  | nil => simp [energy,add_assoc]
  | cons y ys ih =>
    rw [List.cons_append,energy,energy,ih]
    omega

structure Best (k s t : ℤ) (xs : List ℤ) (v : ℤ) : Prop where
  achieved : ∃ ys, ys.Sublist xs ∧ energy k t s ys = v
  bound : ∀ ys, ys.Sublist xs → v ≤ energy k t s ys

structure Prices (k s lo : ℤ) (xs : List ℤ) (fs : List Line) : Prop where
  slope : ∀ f ∈ fs, -2*lo ≤ f.slope
  sound : ∀ f ∈ fs, ∃ ys, ys.Sublist xs ∧ ∀ t, energy k t s ys = quote k t f
  bound : ∀ ys, ys.Sublist xs → ∃ f ∈ fs, ∀ t, quote k t f ≤ energy k t s ys

variable {k s t x lo d : ℤ} {xs : List ℤ} {fs : List Line} {q : Queue}

theorem initial (k s : ℤ) : Prices k s s [] [line s 0] := by
  refine ⟨by simp [line],?_,?_⟩
  · intro f m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨[],.refl _,fun t => by simp [energy,quote_eq]⟩
  · intro ys h
    obtain rfl := List.sublist_nil.mp h
    exact ⟨_,.head _,fun t => by simp [energy,quote_eq]⟩

theorem Prices.add (p : Prices k s lo xs fs) (hx : lo ≤ x) (best : Best k s x xs d) :
    Prices k s x (xs ++ [x]) (line x d::fs) := by
  constructor
  · intro f m
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    have := p.slope _ m
    omega
  · intro f m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨ys,h,rfl⟩ := best.achieved
      exact ⟨_,h.append_right [x],fun t => via _ _ _ _ _⟩
    obtain ⟨ys,h,e⟩ := p.sound f m
    exact ⟨ys,h.trans (List.sublist_append_left _ _),e⟩
  · intro ys h
    obtain ⟨zs,us,rfl,sub,last⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_singleton.mp last with rfl|rfl
    · obtain ⟨f,m,b⟩ := p.bound _ sub
      exact ⟨f,.tail _ m,by simpa using b⟩
    · refine ⟨_,.head _,fun t => ?_⟩
      rw [via,quote_eq,quote_eq]
      have := best.bound _ sub
      omega

def price (k t : ℤ) (q : Queue) := ((q.front.map (quote k t)).getD 0)

theorem Prices.best (p : Prices k s lo xs fs) (h : Minimum t fs q.front) :
    Best k s t xs (price k t q) := by
  obtain ⟨a,m,_⟩ := p.bound [] (List.nil_sublist _)
  obtain ⟨f,e,_⟩ := h.least a m
  rw [price,e,Option.map_some,Option.getD_some]
  obtain ⟨ys,sub,eq⟩ := p.sound _ (h.sound _ e)
  refine ⟨⟨ys,sub,eq t⟩,?_⟩
  intro zs sub'
  obtain ⟨g,m',b⟩ := p.bound _ sub'
  have le : eval f t ≤ eval g t := h.le e m'
  apply le_trans _ (b t)
  unfold quote
  omega

/-- The last stone is mandatory. Only intermediate stones contribute new lines. -/
def run (k t : ℤ) (q : Queue) : List ℤ → Joint Event ℤ
  | [] => (advance t q).map (price k t)
  | x::us => (advance x q).bind fun r =>
      (insert (line x (price k x r)) r).bind (fun u => run k t u us)

theorem run_spec (us : List ℤ) (p : Prices k s lo xs fs) (h : Valid lo fs q)
    (sorted : (lo::(us ++ [t])).Pairwise (· ≤ ·)) :
    let z := run k t q us
    Best k s t (xs ++ us) z.value ∧ z.cost .inspect ≤ q.size+3*us.length+1 ∧
      z.cost .copy ≤ q.first+q.size+us.length := by
  induction us generalizing lo xs fs q with
  | nil =>
    have b : lo ≤ t := by simpa using sorted
    obtain ⟨_,m,tests,copies⟩ := h.advanced b
    simp only [run,Joint.map,List.append_nil,List.length_nil]
    exact ⟨p.best m,by omega,by omega⟩
  | cons u us ih =>
    rw [List.cons_append,List.pairwise_cons] at sorted
    have b := sorted.1 u (.head _)
    obtain ⟨ok,m,tests,copies⟩ := h.advanced b
    have opt := p.best m
    have slope : ∀ a ∈ fs, (line u (price k u (advance u q).value)).slope ≤ a.slope := by
      intro f mem
      have := p.slope f mem
      simp only [line]
      omega
    obtain ⟨ok',tests',copies'⟩ := ok.inserted slope
    obtain ⟨answer,n,d⟩ := ih (p.add b opt) ok' sorted.2
    rw [List.append_assoc,List.singleton_append] at answer
    simp only [run,Joint.bind,Pi.add_apply,List.length_cons]
    exact ⟨answer,by omega,by omega⟩

def solve (k s t : ℤ) (xs : List ℤ) := run k t (Deque.empty.push (line s 0)) xs

theorem solve_spec (k s t : ℤ) (xs : List ℤ)
    (sorted : (s::(xs ++ [t])).Pairwise (· ≤ ·)) :
    let z := solve k s t xs
    Best k s t xs z.value ∧ z.cost .inspect ≤ 3*xs.length+2 ∧ z.cost .copy ≤ xs.length+1 := by
  have valid : Valid s [line s 0] (Deque.empty.push (line s 0)) := by
    constructor
    · rw [Deque.push_eq]
      change Convex [line s 0]
      trivial
    · rw [Deque.push_eq]
      exact Covers.refl _ _
  obtain ⟨opt,n,d⟩ := run_spec xs (initial k s) valid sorted
  have size : (Deque.empty.push (line s 0)).size = 1 := by simp [Deque.size,Deque.push,Deque.empty]
  rw [size] at n d
  have e : (Deque.empty.push (line s 0)).first = 0 := rfl
  rw [e] at d
  unfold solve
  exact ⟨by simpa using opt,by omega,by omega⟩

end AlgorithmAnalysis.SquaredJumps
