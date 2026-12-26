module
-- CAPFOREST budget adapted from formal-network-science/lean4-nagamochi1992 at
-- 8b0d817a1ef2a510cde1fa489c44a80cf36e13da (Apache-2.0). See NOTICE.
public import AlgorithmAnalysis.Graphs.PriorityScan.Row

@[expose] public section

/-! Generic greedy scans, with explicit RAM step constants. -/
namespace AlgorithmAnalysis.Engine
open AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program
open AlgorithmAnalysis.RAM.HollowHeap Function Finset

def fill : Program :=
  forLt "j" "N" ("y" ≔ "j" ;; "r"⟦"y"⟧ ≔ᵣ "seed"⟪"y"⟫ᵣ ;; "done"⟦"y"⟧ ≔ 𝟎 ;; heapInsert)

def iteration (d : Rule) : Program := "pen" ≔ "x" ;; heapDeleteMax ;; "done"⟦"x"⟧ ≔ 𝟏 ;; scan d

def greedy (d : Rule) : Program := heapInit ;; fill ;; forLt "j" "N" (iteration d)

structure Input (G : Network) (s : Memory) : Prop extends Lists G s where
  nodes : s.nat "N" = G.n
  arcs : s.nat "M" = G.m
  seeds : ∀ y < G.n, s.realArray "seed" y = G.seed y

def Network.cap (G : Network) := G.n + G.m

variable {G : Network} {s t : Memory} {X : Finset ℕ} {Φ : ℕ}
structure Built (G : Network) (j : ℕ) (t : Memory) : Prop where
  seeds : ∀ y < G.n, t.realArray "seed" y = G.seed y
  init : ∀ y, y < j → t.realArray "r" y = G.seed y ∧ t.natArray "done" y = 0
  size : t.nat "size" = j
  heap : IsHeap G.cap t ↑(range j) (t.realArray "r") (18*j)

set_option maxHeartbeats 1000000 in
theorem fill_spec (N : s.nat "N" = G.n) (L : ∀ y < G.n, s.realArray "seed" y = G.seed y)
    (H : IsHeap G.cap s ∅ (s.realArray "r") 0) (sz : s.nat "size" = 0) :
    Within fill s (23 * G.n + 2) fun t => Built G G.n t ∧ t.nat "N" = G.n ∧ t.nat "j" = G.n := by
  refine Within.forLt (c := 21) (Built G) (by decide) N ?_ ?_
  · refine ⟨L,by simp,sz,?_⟩
    rw [range_zero,coe_empty,Nat.mul_zero]
    exact H.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
  rintro j t hj tj tn ⟨low,ini,size,heap⟩
  apply Within.of_wp
  simp only [wp_seq,wp_setNat,wp_setNatArray,wp_setRealArray,NatExpr.eval,RealExpr.eval,tj,
    Memory.nat_setNat,Memory.nat_setRealArray,Memory.realArray_setNat,ite_true,low j hj]
  refine ⟨by decide,by decide,by decide, Within.wp (heapInsert_spec (B := G.cap)
    (Φ := 18*j) (X := ↑(range j)) (κ := t.realArray "r") ?_ ?_ ?_) (by decide) ?_⟩
  · exact heap.congr rfl rfl (by simp) (by simp) fun _ _ => rfl
  · simp
  · simp [size,Network.cap]; omega
  rintro u k ⟨U,us⟩ hf -
  have ur := hf.realArray "r" (by decide)
  have ud := hf.natArray "done" (by decide)
  have uj := hf.nat "j" (by decide)
  have un := hf.nat "N" (by decide)
  have ul := hf.realArray "seed" (by decide)
  simp [tj,tn,size] at ur ud U us uj un ul
  refine ⟨uj,un,by rw [Memory.realArray_setNat,ul]; exact low,?_,us,?_⟩
  · intro y hy
    rw [Memory.realArray_setNat,Memory.natArray_setNat,ur,ud]
    by_cases e : y = j
    · rw [e,update_self,update_self]; exact ⟨rfl,rfl⟩
    rw [update_of_ne e,update_of_ne e]
    exact ini y (by omega)
  · simp only [Memory.realArray_setNat, ur,Nat.mul_succ]
    rw [show (↑(range (j+1)) : Set ℕ) = Set.Iic j by ext; simp]
    exact U.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)

variable {d : Rule}

structure LoopInv (d : Rule) (G : Network) (X : Finset ℕ) (Φ : ℕ) (s : Memory) : Prop where
  lists : Lists G s
  flags : Flags G X s
  heap : IsHeap G.cap s X (s.realArray "r") Φ
  space : s.nat "size" + G.work X ≤ G.cap
  ready : Trace d G X (s.realArray "r") (s.natArray "par") (s.nat "x") (s.nat "pen")

theorem LoopInv.counter (A : LoopInv d G X Φ s) (j : ℕ) : LoopInv d G X Φ (s.setNat "j" j) :=
  ⟨A.lists.copy rfl rfl rfl rfl, A.flags, A.heap.congr rfl rfl (fun _ _ => rfl) rfl
    (fun _ _ => rfl), A.space, A.ready⟩

def load (G : Network) (X : Finset ℕ) (Φ : ℕ) :=
  Φ + 181 * G.work X + (92 * (Nat.log 2 G.cap + 1) + 6) * X.card + 1

set_option maxHeartbeats 1800000 in
theorem iteration_spec {k : ℕ} (A : LoopInv d G X Φ s) (non : X.Nonempty)
    (hk : load G X Φ ≤ k) :
    1 ≤ k ∧ wp (iteration d) (fun t k' => ∃ (Y : Finset ℕ) (Ψ : ℕ), Y.card + 1 = X.card ∧
      LoopInv d G Y Ψ t ∧ load G Y Ψ + 1 ≤ k') s (k-1) := by
  have hc : 0 < X.card := Finset.card_pos.mpr non
  have hc' : 92 * (Nat.log 2 G.cap + 1) + 6 ≤ (92 * (Nat.log 2 G.cap + 1) + 6) * X.card :=
    Nat.le_mul_of_pos_right _ hc
  unfold load at hk
  refine ⟨by omega, ?_⟩
  rw [iteration, wp_seq, wp_setNat, wp_seq]
  let v₀ := s.setNat "pen" (s.nat "x")
  have HV : IsHeap G.cap v₀ X (s.realArray "r") Φ :=
    A.heap.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
  refine ⟨by omega, wp_call (heapDeleteMax_spec (k := k-1-1) HV non (by omega)) ?_⟩
  rintro t k' ⟨Ψ,T,hx,best,ts,tk⟩ hf
  generalize xt : t.nat "x" = x at T hx best
  change x ∈ X at hx
  have xg := A.ready.sub _ hx
  have er : (↑(X.erase x) : Set ℕ) = (↑X : Set ℕ) \ {x} := by ext; simp [and_comm]
  rw [← er] at T
  have dec : (X.erase x).card + 1 = X.card := by rw [card_erase_of_mem hx]; omega
  have work : G.work (X.erase x) + (G.adj x).length = G.work X :=
    sum_erase_add X (fun y => (G.adj y).length) hx
  rw [← dec,Nat.mul_succ,← work] at hk
  have tr := hf.realArray "r" (by decide)
  have tp := hf.natArray "par" (by decide)
  have td := hf.natArray "done" (by decide)
  simp only [Memory.natArray_setNat,Memory.realArray_setNat] at td tp tr
  have tl : Lists G t := A.lists.copy (hf.natArray _ (by decide)) (hf.natArray _ (by decide))
    (hf.natArray _ (by decide)) (hf.realArray _ (by decide))
  have tpen : t.nat "pen" = s.nat "x" := by
    rw [hf.nat _ (by decide)]; rfl
  change t.nat "size" = s.nat "size" at ts
  have sp := A.space
  rw [← work] at sp
  let u := t.setNatArray "done" x 1
  have ul : Lists G u := tl.copy (by simp [u]) (by simp [u]) (by simp [u]) rfl
  have ud : Flags G (X.erase x) u := by
    intro y hy
    simp only [u, Memory.natArray_setNatArray,ite_true,td,mem_erase]
    by_cases e : y = x
    · rw [e,update_self]; simp
    rw [update_of_ne e,A.flags y hy]
    simp [e]
  have U : IsHeap G.cap u ↑(X.erase x) (u.realArray "r") Ψ :=
    T.congr rfl rfl (by simp [u]) rfl (fun _ _ => by simp [u,tr])
  rw [wp_seq,wp_setNatArray]
  simp only [NatExpr.eval,xt,Nat.zero_add]
  refine ⟨by omega,Within.wp (scan_spec (d := d) ul ud xg xt U (by simp only [Memory.nat_setNatArray]; omega))
    (by omega) ?_⟩
  rintro v k'' ⟨Ξ,hΞ,V,vs,R⟩ vf vk
  have vl : Lists G v := ul.copy (vf.natArray _ (by exact of_decide_eq_true rfl)) (vf.natArray _ (by exact of_decide_eq_true rfl))
    (vf.natArray _ (by exact of_decide_eq_true rfl)) (vf.realArray _ (by exact of_decide_eq_true rfl))
  have ve : Flags G (X.erase x) v := by
    intro y hy
    rw [vf.natArray "done" (by exact of_decide_eq_true rfl)]
    exact ud y hy
  simp only [Memory.nat_setNatArray] at vs
  have up : u.natArray "par" = s.natArray "par" := by simp [u,tp]
  have ur : u.realArray "r" = s.realArray "r" := tr
  rw [up,ur] at R
  refine ⟨X.erase x, Ξ,dec,⟨vl,ve,V,by omega,?_⟩,by unfold load; omega⟩
  rw [vf.nat "x" (by exact of_decide_eq_true rfl),vf.nat "pen" (by exact of_decide_eq_true rfl)]
  simp only [Memory.nat_setNatArray,xt,tpen]
  exact A.ready.step hx best R

/-- A heap bound in terms of created nodes only costs one extra linear term.
The estimate includes n=0 and n=1. Adapted from upstream Capforest.lean. -/
theorem log_budget (n m : ℕ) :
    n * (Nat.log 2 (n+m) + 1) ≤ n * Nat.log 2 n + 2*n + m := by
  by_cases hn : n = 0
  · simp [hn]
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hle : 2 ^ Nat.log 2 (n+m) ≤ n+m := Nat.pow_log_le_self 2 (by omega)
  rcases le_total (Nat.log 2 (n+m)) (Nat.log 2 n + 1) with h | h
  · have := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at this ⊢
    omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    have h1 : n * (t + 1) ≤ n + m :=
      calc n * (t + 1) ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ t :=
            Nat.mul_le_mul hlt.le (Nat.lt_two_pow_self (n := t))
        _ = 2 ^ Nat.log 2 (n + m) := by rw [ht, ← pow_add]
        _ ≤ n + m := hle
    rw [ht,show n * (Nat.log 2 n + 1 + t + 1) = n * Nat.log 2 n + n + n * (t + 1) by ring]
    omega

theorem main_loop (A : LoopInv d G (range G.n) Φ s) (sn : s.nat "N" = G.n) :
    Within (forLt "j" "N" (iteration d)) s (load G (range G.n) Φ + 1) fun t =>
      Trace d G ∅ (t.realArray "r") (t.natArray "par") (t.nat "x") (t.nat "pen") := by
  apply Within.of_wp
  refine wp_forLt (fun j t k => ∃ (X : Finset ℕ) (Ψ : ℕ), X.card + j = G.n ∧
    LoopInv d G X Ψ t ∧ load G X Ψ ≤ k) (by decide) sn
    ⟨by omega,range G.n,Φ,by simp,A.counter 0,by omega⟩ ?_ ?_
  · rintro j u k hj uj un ⟨X,Ψ,card,I,hk⟩
    obtain ⟨one,body⟩ := iteration_spec I (Finset.card_pos.mp (by omega)) hk
    refine ⟨one,wp_call body ?_⟩
    rintro v k' ⟨Y,Ξ,cc,J,hk'⟩ hf
    exact ⟨(hf.nat "j" (by exact of_decide_eq_true rfl)).trans uj,(hf.nat "N" (by exact of_decide_eq_true rfl)).trans un,
      by omega,Y,Ξ,by omega,J.counter _,by omega⟩
  · rintro t k _ _ ⟨X,Ψ,card,I,hk⟩
    obtain rfl : X = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨by unfold load at hk; omega,I.ready⟩

def time (n m : ℕ) := 293*m + 251*n + 92*(n*Nat.log 2 n) + 24

set_option maxHeartbeats 1400000 in
theorem greedy_spec (d : Rule) (inp : Input G s) :
    Within (greedy d) s (time G.n G.m) fun t =>
      Trace d G ∅ (t.realArray "r") (t.natArray "par") (t.nat "x") (t.nat "pen") := by
  have hi := heapInit_spec s (s.realArray "r")
  rw [inp.nodes,inp.arcs] at hi
  have budget : 20*(G.n+G.m+1) + (23*G.n+2) + (load G (range G.n) (18*G.n) + 1)
      ≤ time G.n G.m := by
    unfold load time Network.cap
    rw [card_range,show G.work (range G.n) = G.m from rfl]
    rw [show (92*(Nat.log 2 (G.n+G.m)+1)+6)*G.n =
         92*(G.n*(Nat.log 2 (G.n+G.m)+1))+6*G.n by ring]
    have := log_budget G.n G.m
    omega
  apply Within.of_wp
  rw [greedy, wp_seq]
  refine hi.wp (by omega) ?_
  rintro t k ⟨T,ts⟩ hf hk
  have tn := (hf.nat "N" (by decide)).trans inp.nodes
  have tl : ∀ y < G.n, t.realArray "seed" y = G.seed y := by rw [hf.realArray _ (by decide)]; exact inp.seeds
  have lists : Lists G t := inp.toLists.copy (hf.natArray _ (by decide)) (hf.natArray _ (by decide))
    (hf.natArray _ (by decide)) (hf.realArray _ (by decide))
  have T' : IsHeap G.cap t ∅ (t.realArray "r") 0 :=
    T.congr rfl rfl (fun _ _ => rfl) rfl (fun _ hy => (Set.notMem_empty _ hy).elim)
  rw [wp_seq]
  refine (fill_spec tn tl T' ts).wp (by omega) ?_
  rintro u k' ⟨U,un,_⟩ fu hk'
  have ul : Lists G u := lists.copy (fu.natArray _ (by decide)) (fu.natArray _ (by decide))
    (fu.natArray _ (by decide)) (fu.realArray _ (by decide))
  have I : LoopInv d G (range G.n) (18*G.n) u := by
    refine ⟨ul,fun y hy => iff_of_true (U.init y hy).2 (mem_range.mpr hy),U.heap,?_,
      Trace.start fun y hy => (U.init y hy).1⟩
    rw [U.size]; exact le_rfl
  exact (main_loop I un).wp (by omega) (fun _ _ out _ _ => out)

/-- A single program per expression, with a uniform constant for all
inputs, including the empty network. No postulated queue costs. -/
theorem generic_time (d : Rule) (inp : Input G s) :
    ∃ k t, Runs (greedy d) s k t ∧ k ≤ time G.n G.m ∧
      Trace d G ∅ (t.realArray "r") (t.natArray "par") (t.nat "x") (t.nat "pen") :=
  greedy_spec d inp

end AlgorithmAnalysis.Engine
