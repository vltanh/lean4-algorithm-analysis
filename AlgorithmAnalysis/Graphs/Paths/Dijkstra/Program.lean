module
public import AlgorithmAnalysis.RAM.Charges
public import AlgorithmAnalysis.Graphs.Paths.Dijkstra.Sources

@[expose] public section

/-! Complete directed multisource Dijkstra from the input arrays. -/
namespace AlgorithmAnalysis.Dijkstra
open Engine AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program AlgorithmAnalysis.FlatArcs Function
variable {G : Graph} {s t : Memory}

def findMax : Program := "W" ≔ᵣ .zero ;;
  forLt "z" "M" (.cond ("W" <ᵣ "wt"⟪"z"⟫ᵣ) ("W" ≔ᵣ "wt"⟪"z"⟫ᵣ) .skip)
def ceiling : Program := "D" ≔ᵣ (.one +ᵣ "W") ;;
  forLt "z" "N" ("D" ≔ᵣ "D" +ᵣ "W")
def seed : Program := forLt "z" "N"
  (.cond ("start"⟪"z"⟫ =ₙ 𝟏) ("seed"⟦"z"⟧ ≔ᵣ .zero) ("seed"⟦"z"⟧ ≔ᵣ "D"))
def sources (s : Memory) : Side := fun i => s.natArray "start" i = 1
def dijkstra : Program := identity ;; AlgorithmAnalysis.FlatArcs.load ;; findMax ;; ceiling ;; seed ;; Dual.dijkstra

structure High (G : Graph) (i : ℕ) (t : Memory) : Prop where
  wt : ∀ j < G.m, t.realArray "wt" j = G.wt j
  pos : 0 ≤ t.real "W"
  high : ∀ j < i, G.wt j ≤ t.real "W"

theorem max_spec (I : AlgorithmAnalysis.FlatArcs.Input G s) :
    Within findMax s (4*G.m+3) fun t => Upper G.net (t.real "W") := by
  let a := s.setReal "W" 0
  have R : Within (forLt "z" "M" (.cond ("W" <ᵣ "wt"⟪"z"⟫ᵣ) ("W" ≔ᵣ "wt"⟪"z"⟫ᵣ) .skip))
      a (4*G.m+2) (fun t => High G G.m t ∧ t.nat "M" = G.m ∧ t.nat "z" = G.m) := by
    refine Within.forLt (c := 2) (High G) (by decide) I.arcs ⟨I.wt,le_rfl,by simp⟩ ?_
    intro i t hi ti tn H
    apply Within.of_wp
    simp only [wp_cond,wp_setReal,wp_skip,Test.Holds,NatExpr.eval,RealExpr.eval,ti,H.wt _ hi]
    refine ⟨by decide,fun e => ⟨by decide,ti,tn,H.wt,H.pos.trans e.le,?_⟩,
      fun e => ⟨by decide,trivial,tn,H.wt,H.pos,?_⟩⟩
    · intro j hj
      change G.wt j ≤ G.wt i
      by_cases ji : j = i
      · exact (congrArg _ ji).le
      exact (H.high j (by omega)).trans e.le
    · intro j hj
      by_cases ji : j = i
      · subst j; exact le_of_not_gt e
      exact H.high j (by omega)
  apply Within.of_wp
  rw [findMax,wp_seq,wp_setReal]
  refine ⟨by omega,R.wp (by omega) ?_⟩
  rintro u k ⟨A,_,_⟩ _ _
  refine ⟨A.pos,fun x y w e => ?_⟩
  obtain ⟨i,hi,_,_,rfl⟩ := flat_edge.mp e
  exact A.high _ hi

theorem cap_spec {n : ℕ} (h : s.nat "N" = n) :
    Within ceiling s (3*n+3) fun t => (n:ℝ)*s.real "W" + s.real "W" < t.real "D" := by
  let a := s.setReal "D" (1+s.real "W")
  let I := fun (i : ℕ) (t : Memory) => t.real "W" = s.real "W" ∧
    t.real "D" = 1 + s.real "W" + (i:ℝ)*s.real "W"
  have R : Within (forLt "z" "N" ("D" ≔ᵣ "D" +ᵣ "W")) a (3*n+2)
      (fun t => I n t ∧ t.nat "N" = n ∧ t.nat "z" = n) := by
    refine Within.forLt (c := 1) I (by decide) h (by simp [I,a]) ?_
    rintro i t _ ti tn ⟨u,v⟩
    apply Within.of_wp
    rw [wp_setReal]
    refine ⟨le_rfl,ti,tn,u,?_⟩
    simp [RealExpr.eval,v,u,add_mul,add_assoc]
  apply Within.of_wp
  rw [ceiling,wp_seq,wp_setReal]
  refine ⟨by omega,R.wp (by omega) ?_⟩
  rintro t _ ⟨⟨_,e⟩,_,_⟩ _ _
  rw [e,add_comm ((n:ℝ)*_),add_assoc 1]
  exact lt_add_of_pos_left _ zero_lt_one

noncomputable def seededNet (G : Graph) (s : Memory) := setSeeds G.net (sources s) (s.real "D")

theorem seed_spec (I : Engine.Input G.net s) :
    Within seed s (4*G.n+2) (Engine.Input (seededNet G s)) := by
  let A := fun (j : ℕ) (t : Memory) => t.real "D" = s.real "D" ∧
    t.natArray "start" = s.natArray "start" ∧
    ∀ i < j, t.realArray "seed" i = (seededNet G s).seed i
  have R : Within seed s (4*G.n+2)
      (fun t => A G.n t ∧ t.nat "N" = G.n ∧ t.nat "z" = G.n) := by
    refine Within.forLt (c := 2) A (by decide) I.nodes ⟨rfl,rfl,by simp⟩ ?_
    rintro i t _ ti tn ⟨d,mask,h⟩
    apply Within.of_wp
    simp only [wp_cond,wp_setRealArray,Test.Holds,NatExpr.eval,RealExpr.eval,ti,mask,d]
    refine ⟨by decide,fun e => ⟨by decide,ti,tn,d,mask,?_⟩,
      fun e => ⟨by decide,ti,tn,d,mask,?_⟩⟩
    all_goals
      intro j hj
      simp only [Memory.realArray_setNat,Memory.realArray_setRealArray,ite_true]
      by_cases eq : j = i
      · subst j; simp [seededNet,setSeeds,sources,e]
      rw [update_of_ne eq]
      exact h j (by omega)
  apply Within.of_wp
  refine R.wp le_rfl ?_
  rintro t _ ⟨⟨_,_,h⟩,n,_⟩ f _
  have L := I.toLists.copy (t := t) (f.natArray _ (by decide)) (f.natArray _ (by decide))
    (f.natArray _ (by decide)) (f.realArray _ (by decide))
  exact ⟨⟨L.links,L.data⟩,n,(f.nat _ (by decide)).trans I.arcs,h⟩

def time (n m : ℕ) := 303*m + 265*n + 92*(n*Nat.log 2 n) + 39

set_option maxHeartbeats 900000 in
theorem verified (I : AlgorithmAnalysis.FlatArcs.Input G s) :
    ∃ k t, Runs dijkstra s k t ∧ k ≤ time G.n G.m ∧
    Exact G.net (sources s) (t.real "D") (t.realArray "r") (t.natArray "par") := by
  change Within dijkstra s (time G.n G.m) _
  apply Within.of_wp
  rw [dijkstra,wp_seq]
  unfold time
  refine (id_spec I).wp (by omega) ?_
  intro a j A fa ha
  rw [wp_seq]
  have load : Within AlgorithmAnalysis.FlatArcs.load a (4*G.n+6*G.m+4) (Engine.Input G.net) := load_spec A
  refine load.wp (by omega) ?_
  intro b k B fb hb
  have IB : AlgorithmAnalysis.FlatArcs.Input G b := A.toInput.copy (fb.nat _ (by decide)) (fb.nat _ (by decide))
    (fb.natArray _ (by decide)) (fb.natArray _ (by decide)) (fb.realArray _ (by decide))
  rw [wp_seq]
  refine (max_spec IB).wp (by omega) ?_
  intro c l W fc hc
  have cn : c.nat "N" = G.n := (fc.nat _ (by decide)).trans B.nodes
  rw [wp_seq]
  refine (cap_spec cn).wp (by omega) ?_
  intro d o cap fd hd
  have L := B.toLists.copy (t := d)
    ((fd.natArray _ (by decide)).trans (fc.natArray _ (by decide)))
    ((fd.natArray _ (by decide)).trans (fc.natArray _ (by decide)))
    ((fd.natArray _ (by decide)).trans (fc.natArray _ (by decide)))
    ((fd.realArray _ (by decide)).trans (fc.realArray _ (by decide)))
  have ID : Engine.Input G.net d :=
    ⟨L,(fd.nat _ (by decide)).trans cn,(fd.nat _ (by decide)).trans
      ((fc.nat _ (by decide)).trans B.arcs),by
        rw [fd.realArray _ (by decide),fc.realArray _ (by decide)]; exact B.seeds⟩
  rw [wp_seq]
  refine (seed_spec ID).wp (by omega) ?_
  intro e g E fe he
  have R := seeded E (show Nonneg (seededNet G d) from flat_pos G)
  have cost : Engine.time (seededNet G d).n (seededNet G d).m = Engine.time G.n G.m := by
    change Engine.time G.n G.net.m = _
    rw [G.count]
  rw [cost] at R
  refine R.wp (by unfold Engine.time; omega) ?_
  rintro t _ ⟨H,_⟩ ft _
  have equiv : sources s = sources d := by
    unfold sources
    rw [fd.natArray _ (by decide),fc.natArray _ (by decide),fb.natArray _ (by decide),
      fa.natArray _ (by decide)]
  rw [ft.real _ (by decide),fe.real _ (by decide),equiv]
  exact exact_of_seeded (flat_pos G) W cap H
end AlgorithmAnalysis.Dijkstra

namespace AlgorithmAnalysis.Charges
open Engine AlgorithmAnalysis.RAM
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem dijkstra_peak : peak fee Dijkstra.dijkstra = 9 := by decide

theorem dijkstra_fine {G : AlgorithmAnalysis.FlatArcs.Graph} {s : Memory} (I : AlgorithmAnalysis.FlatArcs.Input G s) :
    ∃ u t, Bill fee Dijkstra.dijkstra s u t ∧ u ≤ 9 * Dijkstra.time G.n G.m ∧
      Dijkstra.Exact G.net (Dijkstra.sources s) (t.real "D") (t.realArray "r") (t.natArray "par") :=
  within (Dijkstra.verified I) dijkstra_peak.le
end AlgorithmAnalysis.Charges
