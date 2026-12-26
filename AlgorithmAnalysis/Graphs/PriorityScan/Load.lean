module
public import AlgorithmAnalysis.Graphs.PriorityScan.FlatArcs
public import AlgorithmAnalysis.Graphs.PriorityScan.Program

@[expose] public section
namespace AlgorithmAnalysis.FlatArcs
open Engine AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program Function
variable {G : Graph} {P : Part G} {s t : Memory}

structure Input (G : Graph) (s : Memory) : Prop where
  n : s.nat "n" = G.n
  arcs : s.nat "M" = G.m
  src : ∀ i < G.m, s.natArray "U" i = G.src i
  dst : ∀ i < G.m, s.natArray "V" i = G.dst i
  wt : ∀ i < G.m, s.realArray "wt" i = G.wt i

structure State (P : Part G) (s : Memory) : Prop extends Input G s where
  live : s.nat "N" = P.k
  rep : ∀ i < G.n, s.natArray "rep" i = P.f i

theorem Input.copy (H : Input G s) (n : t.nat "n" = s.nat "n") (m : t.nat "M" = s.nat "M")
    (u : t.natArray "U" = s.natArray "U") (v : t.natArray "V" = s.natArray "V")
    (w : t.realArray "wt" = s.realArray "wt") : Input G t :=
  ⟨n.trans H.n,m.trans H.arcs,by rw [u]; exact H.src,by rw [v]; exact H.dst,by rw [w]; exact H.wt⟩

theorem State.copy (H : State P s) (n : t.nat "n" = s.nat "n") (m : t.nat "M" = s.nat "M")
    (u : t.natArray "U" = s.natArray "U") (v : t.natArray "V" = s.natArray "V")
    (w : t.realArray "wt" = s.realArray "wt") (k : t.nat "N" = s.nat "N")
    (r : t.natArray "rep" = s.natArray "rep") : State P t :=
  ⟨H.toInput.copy n m u v w,k.trans H.live,by rw [r]; exact H.rep⟩

def identity : Program := "N" ≔ "n" ;; forLt "z" "n" ("rep"⟦"z"⟧ ≔ "z")
def reset : Program := forLt "z" "N" ("head"⟦"z"⟧ ≔ 𝟎 ;; "seed"⟦"z"⟧ ≔ᵣ .zero)
def scatter : Program := forLt "z" "M" (
  "a" ≔ "rep"⟪"U"⟪"z"⟫⟫ ;;
  "next"⟦"z"⟧ ≔ "head"⟪"a"⟫ ;;
  "head"⟦"a"⟧ ≔ .succ "z" ;;
  "dst"⟦"z"⟧ ≔ "rep"⟪"V"⟪"z"⟫⟫)
def load : Program := reset ;; scatter

theorem id_spec (I : Input G s) :
    Within identity s (3*G.n+3) (State (Part.init G)) := by
  apply Within.of_wp
  rw [identity,wp_seq,wp_setNat]
  refine ⟨by omega,?_⟩
  let a := s.setNat "N" (s.nat "n")
  have run : Within (forLt "z" "n" ("rep"⟦"z"⟧ ≔ "z")) a (3*G.n+2)
      (fun u => (∀ j < G.n, u.natArray "rep" j = j) ∧ u.nat "n" = G.n ∧ u.nat "z" = G.n) := by
    refine Within.forLt (c := 1) (fun i t => ∀ j < i, t.natArray "rep" j = j)
      (by decide) I.n (by simp) ?_
    intro i t _ ti tn h
    apply Within.of_wp
    rw [wp_setNatArray]
    refine ⟨le_rfl,ti,tn,fun j hj => ?_⟩
    simp only [Memory.natArray_setNat,Memory.natArray_setNatArray,ite_true,NatExpr.eval,ti]
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e]; exact h j (by omega)
  refine run.wp (by omega) ?_
  rintro u k ⟨h,_,_⟩ f _
  refine ⟨I.copy (f.nat _ (by decide)) (f.nat _ (by decide)) (f.natArray _ (by decide))
    (f.natArray _ (by decide)) (f.realArray _ (by decide)),?_,h⟩
  rw [f.nat _ (by decide)]
  exact I.n

def Cleared (k : ℕ) (t : Memory) := ∀ j < k, t.natArray "head" j = 0 ∧ t.realArray "seed" j = 0

theorem clear_spec (I : State P s) :
    Within reset s (4*P.k+2) fun t => Cleared P.k t ∧ t.nat "N" = P.k ∧ t.nat "z" = P.k := by
  refine Within.forLt (c := 2) Cleared (by decide) I.live (by simp [Cleared]) ?_
  intro i t _ ti tn h
  apply Within.of_wp
  rw [wp_seq,wp_setNatArray,wp_setRealArray]
  refine ⟨by decide,by decide,ti,tn,fun j hj => ?_⟩
  simp only [Memory.natArray_setNat,Memory.natArray_setRealArray,Memory.natArray_setNatArray,
    Memory.realArray_setNat,Memory.realArray_setRealArray,Memory.realArray_setNatArray,
    Memory.nat_setNatArray,ite_true,NatExpr.eval,RealExpr.eval,ti]
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne e,update_of_ne e]; exact h j (by omega)

structure Built (P : Part G) (i : ℕ) (s : Memory) : Prop where
  rep : ∀ j < G.n, s.natArray "rep" j = P.f j
  src : ∀ j < G.m, s.natArray "U" j = G.src j
  dst : ∀ j < G.m, s.natArray "V" j = G.dst j
  arcs : ∀ j < i, s.natArray "dst" j = P.graph.dst j
  links : ∀ j < P.k, Chain (s.natArray "next") (s.natArray "head" j) (P.graph.adj j i)

set_option maxHeartbeats 1000000 in
theorem scatter_spec (I : State P s) (L : Cleared P.k s) :
    Within scatter s (6*G.m+2) fun t => Built P G.m t ∧ t.nat "M" = G.m ∧ t.nat "z" = G.m := by
  refine Within.forLt (c := 4) (Built P) (by decide) I.arcs
    ⟨I.rep,I.src,I.dst,by simp,fun j hj => by simp [Graph.adj,(L j hj).1]⟩ ?_
  intro i t hi ti tn H
  have u := H.rep _ (G.valid i hi).1
  have v := H.rep _ (G.valid i hi).2
  apply Within.of_wp
  simp only [wp_seq,wp_setNat,wp_setNatArray,NatExpr.eval,ti,Memory.nat_setNat,
    Memory.nat_setNatArray,Memory.natArray_setNat,Memory.natArray_setNatArray,
    String.reduceEq, reduceIte,H.src _ hi,H.dst _ hi,u,v]
  refine ⟨by decide,by decide,by decide,by decide,trivial,tn,?_,?_,?_,?_,?_⟩
  · simpa using H.rep
  · simpa using H.src
  · simpa using H.dst
  · intro j hj
    change update (t.natArray "dst") i (P.graph.dst i) j = P.graph.dst j
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e]; exact H.arcs _ (by omega)
  · intro j hj
    change Chain (update (t.natArray "next") i (t.natArray "head" (P.graph.src i)))
      (update (t.natArray "head") (P.graph.src i) (i+1) j) (P.graph.adj j (i+1))
    have fresh : i ∉ P.graph.adj j i := fun h => (Nat.lt_irrefl i) (P.graph.mem_adj h).1
    rw [Graph.adj]
    by_cases e : P.graph.src i = j
    · subst j
      rw [ite_eq_left rfl,update_self]; exact (H.links _ hj).push fresh
    rw [ite_eq_right e,update_of_ne (Ne.symm e)]
    exact (H.links _ hj).update fresh

theorem load_spec (I : State P s) :
    Within load s (4*P.k+6*G.m+4) (Engine.Input P.graph.net) := by
  apply Within.of_wp
  rw [load,wp_seq]
  refine (clear_spec I).wp (by omega) ?_
  rintro t k ⟨h,_,_⟩ f hk
  have J : State P t := I.copy (f.nat _ (by decide)) (f.nat _ (by decide))
    (f.natArray _ (by decide)) (f.natArray _ (by decide)) (f.realArray _ (by decide))
    (f.nat _ (by decide)) (f.natArray _ (by decide))
  refine (scatter_spec J h).wp (by omega) ?_
  rintro u b ⟨B,um,_⟩ a _
  refine ⟨⟨B.links,?_⟩,(a.nat _ (by decide)).trans J.live,?_,?_⟩
  · intro x _ i hi
    have lt : i < G.m := (P.graph.mem_adj hi).1
    rw [a.realArray _ (by decide)]
    exact ⟨B.arcs i lt,J.wt i lt⟩
  · rw [P.graph.count]; exact um
  · intro j hj
    rw [a.realArray _ (by decide)]
    exact (h j hj).2

end AlgorithmAnalysis.FlatArcs
