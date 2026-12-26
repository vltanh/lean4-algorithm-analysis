module
public import AlgorithmAnalysis.RAM.Charges
public import AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Update

@[expose] public section
/-! Stoer–Wagner as a single RAM program from flat symmetric arcs.
The cost sum uses the shrinking number of live supervertices. -/
namespace AlgorithmAnalysis.SW
open AlgorithmAnalysis.FlatArcs
open Engine AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program Finset

def roundCode : Program := load ;; greedy Engine.attach ;; remember ;; compress
def stoerWagner : Program := identity ;; .loop (𝟏 <ₙ "N") roundCode

def price (n m k : ℕ) := 299*m + 255*k + 10*n + 92*(k * Nat.log 2 k) + 37
def remaining (n m k : ℕ) := (∑ i ∈ range (k-1), price n m (i+2)) + 1
def time (n m : ℕ) := 3*n + 3 + remaining n m n

theorem time_le (n m : ℕ) :
    time n m ≤ 3*n + 4 + (n-1)*(299*m + 265*n + 92*(n*Nat.log 2 n) + 37) := by
  have h : (∑ i ∈ range (n-1), price n m (i+2)) ≤
      ∑ _i ∈ range (n-1), (299*m + 265*n + 92*(n * Nat.log 2 n) + 37) := by
    refine sum_le_sum fun i hi => ?_
    have l := mem_range.mp hi
    have le : i+2 ≤ n := by omega
    have := Nat.mul_le_mul le (Nat.log_mono_right (b := 2) le)
    unfold price
    omega
  rw [sum_const,card_range,smul_eq_mul] at h
  unfold time remaining
  omega

variable {G : Graph} {P : Part G} {s : Memory}
theorem round_spec (I : State P s) (H : History P s) (sym : G.Symmetric) (n : 2 ≤ P.k) :
    Within roundCode s (price G.n G.m P.k - 1)
      fun t => ∃ Q : Part G, Q.k = P.k-1 ∧ State Q t ∧ History Q t := by
  apply Within.of_wp
  rw [roundCode,wp_seq]
  unfold price
  refine (load_spec I).wp (by omega) ?_
  intro a j A fa ha
  have IA : State P a := I.copy (fa.nat _ (by decide)) (fa.nat _ (by decide))
    (fa.natArray _ (by decide)) (fa.natArray _ (by decide)) (fa.realArray _ (by decide))
    (fa.nat _ (by decide)) (fa.natArray _ (by decide))
  have HA : History P a := H.frame (fa.real _ (by decide)) (fa.natArray _ (by decide))
  have phase : Within (greedy Engine.attach) a (Engine.time P.k G.m) P.graph.Result :=
    Graph.phase (P.sym sym) n A
  rw [wp_seq]
  refine phase.wp (by unfold Engine.time; omega) ?_
  intro b k R fb hb
  unfold Engine.time at hb
  have IB : State P b := IA.copy (fb.nat _ (by decide)) (fb.nat _ (by decide))
    (fb.natArray _ (by decide)) (fb.natArray _ (by decide)) (fb.realArray _ (by decide))
    (fb.nat _ (by decide)) (fb.natArray _ (by decide))
  have HB : History P b := HA.frame (fb.real _ (by decide)) (fb.natArray _ (by decide))
  rw [wp_seq]
  refine (remember_spec IB H.size).wp (by omega) ?_
  intro c l D fc hc
  have IC : State P c := IB.copy (fc.nat _ (by decide)) (fc.nat _ (by decide))
    (fc.natArray _ (by decide)) (fc.natArray _ (by decide)) (fc.realArray _ (by decide))
    (fc.nat _ (by decide)) (fc.natArray _ (by decide))
  have HC := HB.next R D
  refine (compress_spec IC _ _ (fc.nat _ (by decide)) (fc.nat _ (by decide))
    R.last R.prev R.ne).wp (by omega) ?_
  intro t _ J ft _
  exact ⟨_,rfl,J,HC.frame (ft.real _ (by decide)) (ft.natArray _ (by decide))⟩

theorem spec (I : AlgorithmAnalysis.FlatArcs.Input G s) (n : 2 ≤ G.n) (sym : G.Symmetric) :
    Within stoerWagner s (time G.n G.m) (Answer G) := by
  apply Within.of_wp
  rw [stoerWagner,wp_seq]
  unfold time
  refine (id_spec I).wp (by omega) ?_
  intro a j A _ ha
  refine wp_loop (fun t k => ∃ P : Part G, State P t ∧ History P t ∧
    remaining G.n G.m P.k ≤ k) ⟨_,A,History.init _ _,by change remaining _ _ G.n ≤ j; omega⟩ ?_
  rintro t k ⟨P,S,H,hk⟩
  have pos : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk
  simp only [Test.Holds,NatExpr.eval,S.live]
  refine ⟨pos,fun h => ?_,fun h => H.finish n (by omega)⟩
  have eq : remaining G.n G.m P.k = remaining G.n G.m (P.k-1) + price G.n G.m P.k := by
    unfold remaining
    nth_rw 1 [show P.k-1 = P.k-1-1+1 by omega]
    rw [sum_range_succ,show P.k-1-1+2 = P.k by omega]; omega
  have pr : 1 ≤ price G.n G.m P.k := by unfold price; omega
  refine (round_spec S H sym h).wp (by omega) ?_
  rintro u l ⟨Q,e,J,B⟩ _ hl
  exact ⟨Q,J,B,by rw [e]; omega⟩

/-- An exact cut in the input vertex names, including ties, parallel arcs,
loops, zero capacities and disconnected instances. -/
theorem verified (I : AlgorithmAnalysis.FlatArcs.Input G s) (n : 2 ≤ G.n) (sym : G.Symmetric) :
    ∃ k t, Runs stoerWagner s k t ∧ k ≤ time G.n G.m ∧
      k ≤ 3*G.n + 4 + (G.n-1)*(299*G.m + 265*G.n + 92*(G.n*Nat.log 2 G.n) + 37) ∧
      G.Split (marked t) ∧ t.real "opt" = G.cut (marked t) ∧
      ∀ c, G.Split c → t.real "opt" ≤ G.cut c := by
  obtain ⟨k,t,r,h,A⟩ := spec I n sym
  exact ⟨k,t,r,h,h.trans (time_le _ _),A.nontrivial,A.value,A.minimum⟩

end AlgorithmAnalysis.SW

namespace AlgorithmAnalysis.Charges
open Engine AlgorithmAnalysis.RAM
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem stoerWagner_peak : peak fee SW.stoerWagner = 9 := by decide

theorem sw_fine {G : AlgorithmAnalysis.FlatArcs.Graph} {s : Memory} (I : AlgorithmAnalysis.FlatArcs.Input G s) (n : 2 ≤ G.n)
    (sym : ∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x) :
    ∃ u t, Bill fee SW.stoerWagner s u t ∧ u ≤ 9 * SW.time G.n G.m ∧ SW.Answer G t :=
  within (SW.spec I n (G.symmetric_iff.mpr sym)) stoerWagner_peak.le

end AlgorithmAnalysis.Charges
