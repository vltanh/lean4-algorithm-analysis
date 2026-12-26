module
public import AlgorithmAnalysis.Graphs.PriorityScan.Model
public import AlgorithmAnalysis.RAM.HollowHeap

@[expose] public section

namespace AlgorithmAnalysis.Engine
open AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program
open AlgorithmAnalysis.RAM.HollowHeap Function

/-- Only reachable list entries are constrained. -/
structure Lists (G : Network) (s : Memory) : Prop where
  links : ∀ x, x < G.n → Chain (s.natArray "next") (s.natArray "head" x) (G.adj x)
  data : ∀ x, x < G.n → ∀ i ∈ G.adj x,
    s.natArray "dst" i = G.dst i ∧ s.realArray "wt" i = G.wt i

variable {G : Network} {s t : Memory} {Y : Finset ℕ} {x i Φ B : ℕ}
theorem Lists.copy (h : Lists G s)
    (a : t.natArray "next" = s.natArray "next") (b : t.natArray "head" = s.natArray "head")
    (c : t.natArray "dst" = s.natArray "dst") (d : t.realArray "wt" = s.realArray "wt") :
    Lists G t :=
  ⟨by rw [a,b]; exact h.links, by rw [c,d]; exact h.data⟩

def Flags (G : Network) (Y : Finset ℕ) (s : Memory) :=
  ∀ y, y < G.n → (s.natArray "done" y = 0 ↔ y ∈ Y)

variable {d : Rule}

def updateOne (d : Rule) : Program :=
  "y" ≔ "dst"⟪.pred "h"⟫ ;;
  .cond ("done"⟪"y"⟫ =ₙ 𝟎)
    (.cond ("r"⟪"y"⟫ᵣ <ᵣ d.code)
      ("r"⟦"y"⟧ ≔ᵣ d.code ;; "par"⟦"y"⟧ ≔ "x" ;; heapIncrease)
      .skip)
    .skip

def scan (d : Rule) : Program :=
  "h" ≔ "head"⟪"x"⟫ ;;
  .loop (𝟎 <ₙ "h") (updateOne d ;; "h" ≔ "next"⟪.pred "h"⟫)

set_option maxHeartbeats 1200000 in
theorem one_spec (L : Lists G s) (D : Flags G Y s) (hx : x < G.n) (hi : i ∈ G.adj x)
    (sx : s.nat "x" = x) (sh : s.nat "h" = i+1)
    (H : IsHeap B s Y (s.realArray "r") Φ) (sz : s.nat "size" < B) :
    Within (updateOne d) s 92 fun t =>
      ∃ Ψ ≤ Φ + 87, IsHeap B t Y (t.realArray "r") Ψ ∧
        t.nat "size" ≤ s.nat "size" + 1 ∧ Change x (G.dst i)
          (d.eval (s.realArray "r" x) (s.realArray "r" (G.dst i)) (G.wt i)) Y
          (s.realArray "r") (s.natArray "par") (t.realArray "r") (t.natArray "par") := by
  have hd := D (G.dst i) (G.valid x hx i hi)
  obtain ⟨a,b⟩ := L.data x hx i hi
  apply Within.of_wp
  simp only [updateOne, wp_seq, wp_setNat, wp_cond, wp_setNatArray, wp_setRealArray, wp_skip,
    Test.Holds, NatExpr.eval, Rule.sound, RealExpr.eval, Memory.nat_setNat, Memory.nat_setRealArray,
    Memory.natArray_setNat, Memory.realArray_setNat, sh, Nat.add_sub_cancel, a, b,
    reduceIte, String.reduceEq, sx]
  refine ⟨by decide, by decide, fun h => ⟨by decide, fun hw => ⟨by decide, by decide, ?_⟩,
    fun hw => ?_⟩, fun h => ?_⟩
  · refine Within.wp (heapIncrease_spec (B := B) (Φ := Φ) (X := ↑Y) (κ := s.realArray "r")
      ?_ ?_ ?_ ?_) (by decide) ?_
    · exact H.congr rfl rfl (by simp) (by simp) fun _ _ => rfl
    · simpa using hd.mp h
    · simpa using hw.le
    · simpa using sz
    rintro t k ⟨H',st⟩ hf -
    have rr := hf.realArray "r" (by decide)
    have pp := hf.natArray "par" (by decide)
    simp at rr pp H' st
    refine ⟨Φ+87, le_rfl, ?_, by omega, ⟨.inr ⟨hd.mp h,hw,rr,pp⟩,fun _ => ?_⟩⟩
    · rw [rr]
      exact H'
    · rw [rr,update_self]
  · exact ⟨by decide, Φ, by omega, H.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl),
      Nat.le_succ _, ⟨.inl ⟨rfl,rfl⟩,fun _ => le_of_not_gt hw⟩⟩
  · exact ⟨by decide, Φ, by omega, H.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl),
      Nat.le_succ _, ⟨.inl ⟨rfl,rfl⟩,fun e => absurd (hd.mpr e) h⟩⟩

structure State (d : Rule) (G : Network) (x : ℕ) (Y : Finset ℕ) (B S : ℕ) (s t : Memory)
    (l : List ℕ) (Ψ : ℕ) : Prop where
  xs : t.nat "x" = x
  lists : Lists G t
  chain : Chain (t.natArray "next") (t.nat "h") l
  sub : ∀ i ∈ l, i ∈ G.adj x
  flags : Flags G Y t
  queue : IsHeap B t Y (t.realArray "r") Ψ
  space : t.nat "size" + l.length ≤ S
  progress : ∀ {r p}, Batch d G x Y l (t.realArray "r") (t.natArray "par") r p →
    Batch d G x Y (G.adj x) (s.realArray "r") (s.natArray "par") r p

set_option maxHeartbeats 1200000 in
theorem scan_spec (L : Lists G s) (D : Flags G Y s) (hx : x < G.n) (sx : s.nat "x" = x)
    (H : IsHeap B s Y (s.realArray "r") Φ) (sz : s.nat "size" + (G.adj x).length ≤ B) :
    Within (scan d) s (94 * (G.adj x).length + 2) fun t =>
      ∃ Ψ ≤ Φ + 87 * (G.adj x).length, IsHeap B t Y (t.realArray "r") Ψ ∧
        t.nat "size" ≤ s.nat "size" + (G.adj x).length ∧
        Batch d G x Y (G.adj x) (s.realArray "r") (s.natArray "par") (t.realArray "r") (t.natArray "par") := by
  apply Within.of_wp
  rw [scan,wp_seq,wp_setNat]
  refine ⟨by omega, wp_loop (fun t k => ∃ l Ψ,
    State d G x Y B (s.nat "size" + (G.adj x).length) s t l Ψ ∧
    Ψ + 87*l.length ≤ Φ + 87*(G.adj x).length ∧ 94*l.length+1 ≤ k) ?_ ?_⟩
  · refine ⟨G.adj x, Φ, ⟨by simp [sx], L.copy rfl rfl rfl rfl, ?_, fun _ h => h,
      D, H.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl), le_rfl, ?_⟩, le_rfl, by omega⟩
    · simpa [sx] using L.links x hx
    · exact fun h => h
  rintro t k ⟨l,Ψ,A,hΦ,hk⟩
  cases l with
  | nil =>
    have z : t.nat "h" = 0 := A.chain
    refine ⟨by omega,fun h => absurd h (by simp [z]), fun _ =>
      ⟨Ψ,by simpa using hΦ,A.queue,by simpa using A.space,
        A.progress .nil⟩⟩
  | cons i l =>
    obtain ⟨th,tl⟩ := A.chain
    have hi := A.sub i List.mem_cons_self
    have st := A.space
    simp only [List.length_cons] at st hΦ hk
    refine ⟨by omega, fun _ => ?_, fun h => absurd h (by simp [th])⟩
    rw [wp_seq]
    refine Within.wp (one_spec (d := d) A.lists A.flags hx hi A.xs th A.queue (by omega)) (by omega) ?_
    rintro u k' ⟨ω',hw,U,us,C⟩ hf hk'
    rw [wp_setNat]
    have ll : Lists G u := A.lists.copy (hf.natArray _ (by exact of_decide_eq_true rfl)) (hf.natArray _ (by exact of_decide_eq_true rfl))
      (hf.natArray _ (by exact of_decide_eq_true rfl)) (hf.realArray _ (by exact of_decide_eq_true rfl))
    refine ⟨by omega,l,ω',⟨?_,ll.copy rfl rfl rfl rfl,?_,
      fun j hj => A.sub j (List.mem_cons_of_mem i hj),?_,
      U.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl),?_,?_⟩,by omega,by omega⟩
    · simp [hf.nat "x" (by exact of_decide_eq_true rfl),A.xs]
    · simpa [hf.nat "h" (by exact of_decide_eq_true rfl),hf.natArray "next" (by exact of_decide_eq_true rfl),th] using tl
    · intro y hy
      rw [Memory.natArray_setNat,hf.natArray "done" (by exact of_decide_eq_true rfl)]
      exact A.flags y hy
    · simp; omega
    · exact fun h => A.progress (.cons C h)

end AlgorithmAnalysis.Engine
