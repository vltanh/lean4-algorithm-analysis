module
public import AlgorithmAnalysis.Graphs.Engine.Phase

@[expose] public section
/-! Dense numbering of the live blocks. Delete t by redirecting t to s
then renaming the last live block into the vacated slot. -/
namespace SW
open Nagamochi1992 Engine
open scoped Classical
noncomputable section

structure Part (G : Graph) where
  k : ℕ
  f : ℕ → ℕ
  valid : ∀ i < G.n, f i < k
  onto : ∀ j < k, ∃ i < G.n, f i = j

namespace Part
variable {G : Graph} (P : Part G)
def init (G : Graph) : Part G := ⟨G.n,id,fun _ h => h,fun j h => ⟨j,h,rfl⟩⟩
def graph : Graph where
  n := P.k
  m := G.m
  src i := P.f (G.src i)
  dst i := P.f (G.dst i)
  wt := G.wt
  valid i h := ⟨P.valid _ (G.valid i h).1,P.valid _ (G.valid i h).2⟩
  pos := G.pos

theorem sym (H : G.Symmetric) : P.graph.Symmetric :=
  fun A B => H (A ∘ P.f) (B ∘ P.f)
theorem pull (c : Side) : P.graph.cut c = G.cut (c ∘ P.f) := rfl
theorem split {c : Side} (h : P.graph.Split c) : G.Split (c ∘ P.f) := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  obtain ⟨i,hi,ie⟩ := P.onto x hx
  obtain ⟨j,hj,je⟩ := P.onto y hy
  exact ⟨i,hi,j,hj,by simpa [ie,je] using ne⟩

def shrink (t s last z : ℕ) :=
  let u := if z = t then s else z
  if u = last then t else u

def merge {t s : ℕ} (ht : t < P.k) (hs : s < P.k) (ne : t ≠ s) : Part G where
  k := P.k-1
  f i := shrink t s (P.k-1) (P.f i)
  valid i h := by
    have := P.valid i h
    unfold shrink
    dsimp only
    split_ifs <;> omega
  onto j h := by
    by_cases e : j = t
    · obtain ⟨i,hi,ei⟩ := P.onto (P.k-1) (by omega)
      exact ⟨i,hi,by simp [ei,shrink,show P.k-1 ≠ t by omega,e]⟩
    obtain ⟨i,hi,ei⟩ := P.onto j (by omega)
    exact ⟨i,hi,by simp [ei,shrink,e,ne_of_lt h]⟩

theorem survives {t s : ℕ} (ht : t < P.k) (hs : s < P.k) (ne : t ≠ s)
    {c : Side} (sp : P.graph.Split c) (same : c s = c t) :
    ∃ d, (P.merge ht hs ne).graph.Split d ∧ (P.merge ht hs ne).graph.cut d = P.graph.cut c := by
  let d : Side := fun u => if u = t then c (P.k-1) else c u
  have eq (z) : d (shrink t s (P.k-1) z) = c z := by
    unfold d shrink
    dsimp only
    by_cases zt : z = t
    · subst z; by_cases h : s = P.k-1
      · rw [← h]; simp [same]
      · simp [h,Ne.symm ne,same]
    by_cases h : z = P.k-1
    · subst z; simp [zt]
    simp [zt,h]
  obtain ⟨i,hi,j,hj,nij⟩ := P.split sp
  refine ⟨d,⟨_,(P.merge ht hs ne).valid i hi,_,(P.merge ht hs ne).valid j hj,?_⟩,?_⟩
  · change d (shrink _ _ _ _) ≠ d (shrink _ _ _ _)
    rw [eq,eq]
    exact nij
  rw [pull,pull,show d ∘ (P.merge ht hs ne).f = c ∘ P.f from funext fun _ => eq _]

end Part

def marked (s : Memory) : Side := fun i => s.natArray "side" i = 1
structure Answer (G : Graph) (s : Memory) : Prop where
  nontrivial : G.Split (marked s)
  value : s.real "opt" = G.cut (marked s)
  minimum : ∀ c, G.Split c → s.real "opt" ≤ G.cut c

/-- A current best witness, and a disjunction for each original cut. -/
structure History {G : Graph} (P : Part G) (s : Memory) : Prop where
  size : P.k ≤ G.n
  seen : P.k < G.n → G.Split (marked s) ∧ s.real "opt" = G.cut (marked s)
  cover : ∀ c, G.Split c → (P.k < G.n ∧ s.real "opt" ≤ G.cut c) ∨
    ∃ d, P.graph.Split d ∧ P.graph.cut d = G.cut c

variable {G : Graph} {P : Part G} {s u v : Memory}
theorem History.init (G : Graph) (s : Memory) : History (Part.init G) s :=
  ⟨le_rfl,fun h => (Nat.lt_irrefl _ h).elim,fun c h => .inr ⟨c,h,rfl⟩⟩

theorem History.frame (H : History P s) (val : u.real "opt" = s.real "opt")
    (side : u.natArray "side" = s.natArray "side") : History P u := by
  have e : marked u = marked s := by unfold marked; rw [side]
  exact ⟨H.size,by rw [val,e]; exact H.seen,by rw [val]; exact H.cover⟩

theorem History.finish (H : History P s) (n : 2 ≤ G.n) (small : P.k ≤ 1) : Answer G s := by
  obtain ⟨a,b⟩ := H.seen (by omega)
  refine ⟨a,b,fun c h => ?_⟩
  rcases H.cover c h with h|⟨d,⟨x,hx,y,hy,ne⟩,_⟩
  · exact h.2
  · change x < P.k at hx
    change y < P.k at hy
    exact (ne (congrArg d (by omega))).elim

def chosen (P : Part G) (s : Memory) : Side := fun i => P.f i = s.nat "x"
def score (s : Memory) := s.realArray "r" (s.nat "x")

structure Saved (P : Part G) (s u : Memory) : Prop where
  witness : ((∀ i < G.n, marked u i ↔ chosen P s i) ∧ u.real "opt" = score s) ∨
    (P.k < G.n ∧ marked u = marked s ∧ u.real "opt" = s.real "opt")
  improves : P.k < G.n → u.real "opt" ≤ s.real "opt"
  beats : u.real "opt" ≤ score s

theorem History.next (H : History P s) (R : P.graph.Result s) (D : Saved P s u) :
    History (P.merge R.last R.prev R.ne) u := by
  have lt : P.k-1 < G.n := by
    have n := H.size
    have h : s.nat "x" < P.k := R.last
    omega
  refine ⟨lt.le,fun _ => ?_,fun c h => ?_⟩
  · rcases D.witness with ⟨e,w⟩ | ⟨l,e,w⟩
    · have sp : G.Split (chosen P s) := P.split (c := (· = s.nat "x"))
        ⟨_,R.last,_,R.prev,fun h => R.ne (Eq.mp h rfl).symm⟩
      obtain ⟨i,hi,j,hj,nij⟩ := sp
      refine ⟨⟨i,hi,j,hj,?_⟩, w.trans (R.value.trans ?_)⟩
      · rw [e i hi,e j hj]; exact nij
      exact G.congrFlow (fun i hi => not_congr (e i hi).symm) (fun i hi => (e i hi).symm)
    rw [e,w]
    exact H.seen l
  rcases H.cover c h with ⟨l,le⟩|⟨d,sp,w⟩
  · exact .inl ⟨lt,(D.improves l).trans le⟩
  by_cases e : d (s.nat "pen") = d (s.nat "x")
  · obtain ⟨q,z,b⟩ := P.survives R.last R.prev R.ne sp e
    exact .inr ⟨q,z,b.trans w⟩
  exact .inl ⟨lt,D.beats.trans ((R.light d e).trans_eq w)⟩

end
end SW
