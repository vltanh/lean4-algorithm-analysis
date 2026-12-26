module
public import AlgorithmAnalysis.Graphs.Prim.Certificate
public import AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.PriorityQueue

@[expose] public section

namespace Prim
open Nagamochi1992 Nagamochi1992.Programs Nagamochi1992.Program
open Nagamochi1992.External.FredmanTarjan1984 Function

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

def updateOne : Program :=
  "y" ≔ "dst"⟪.pred "h"⟫ ;;
  .cond ("done"⟪"y"⟫ =ₙ 𝟎)
    (.cond ("r"⟪"y"⟫ᵣ <ᵣ "wt"⟪.pred "h"⟫ᵣ)
      ("r"⟦"y"⟧ ≔ᵣ "wt"⟪.pred "h"⟫ᵣ ;; "par"⟦"y"⟧ ≔ "x" ;; heapIncrease)
      .skip)
    .skip

def scan : Program :=
  "h" ≔ "head"⟪"x"⟫ ;;
  .loop (𝟎 <ₙ "h") (updateOne ;; "h" ≔ "next"⟪.pred "h"⟫)

structure Change (x y : ℕ) (w : ℝ) (Y : Finset ℕ) (s t : Memory) : Prop where
  form : (t.realArray "r" = s.realArray "r" ∧ t.natArray "par" = s.natArray "par") ∨
    (y ∈ Y ∧ s.realArray "r" y < w ∧ t.realArray "r" = update (s.realArray "r") y w ∧
      t.natArray "par" = update (s.natArray "par") y x)
  covers : y ∈ Y → w ≤ t.realArray "r" y

set_option maxHeartbeats 1200000 in
theorem one_spec (L : Lists G s) (D : Flags G Y s) (hx : x < G.n) (hi : i ∈ G.adj x)
    (sx : s.nat "x" = x) (sh : s.nat "h" = i+1)
    (H : IsHeap B s Y (s.realArray "r") Φ) (sz : s.nat "size" < B) :
    Within updateOne s 92 fun t =>
      ∃ Ψ ≤ Φ + 87, IsHeap B t Y (t.realArray "r") Ψ ∧
        t.nat "size" ≤ s.nat "size" + 1 ∧ Change x (G.dst i) (G.wt i) Y s t := by
  have hd := D (G.dst i) (G.valid x hx i hi).1
  obtain ⟨a,b⟩ := L.data x hx i hi
  apply Within.of_wp
  simp only [updateOne, wp_seq, wp_setNat, wp_cond, wp_setNatArray, wp_setRealArray, wp_skip,
    Test.Holds, NatExpr.eval, RealExpr.eval, Memory.nat_setNat, Memory.nat_setRealArray,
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

/-- Entries outside l have already been covered. -/
structure Partial (G : Network) (x : ℕ) (Y : Finset ℕ) (s t : Memory) (l : List ℕ) : Prop where
  mono : ∀ y, s.realArray "r" y ≤ t.realArray "r" y
  change : ∀ y, (t.realArray "r" y = s.realArray "r" y ∧ t.natArray "par" y = s.natArray "par" y) ∨
    (y ∈ Y ∧ t.natArray "par" y = x ∧ G.edge x y (t.realArray "r" y))
  upper : ∀ j ∈ G.adj x, j ∉ l → G.dst j ∈ Y → G.wt j ≤ t.realArray "r" (G.dst j)

theorem Partial.advance {l : List ℕ} {u : Memory} (P : Partial G x Y s t (i::l))
    (hx : x < G.n) (hi : i ∈ G.adj x) (C : Change x (G.dst i) (G.wt i) Y t u) :
    Partial G x Y s u l := by
  have mono (y) : t.realArray "r" y ≤ u.realArray "r" y := by
    rcases C.form with ⟨h,_⟩ | ⟨_,hw,h,_⟩
    · rw [h]
    rw [h]
    by_cases e : y = G.dst i
    · rw [e,update_self]; exact hw.le
    rw [update_of_ne e]
  refine ⟨fun y => (P.mono y).trans (mono y), ?_, ?_⟩
  · intro y
    rcases C.form with ⟨h,q⟩ | ⟨hy,_,h,q⟩
    · rw [h,q]; exact P.change y
    rw [h,q]
    by_cases e : y = G.dst i
    · rw [e,update_self,update_self]
      exact .inr ⟨hy,rfl,hx,i,hi,rfl,rfl⟩
    rw [update_of_ne e,update_of_ne e]
    exact P.change y
  · intro j hj hne hy
    by_cases e : j = i
    · subst j; exact C.covers hy
    exact (P.upper j hj (by simp [e,hne]) hy).trans (mono _)

structure State (G : Network) (x : ℕ) (Y : Finset ℕ) (B S : ℕ) (s t : Memory)
    (l : List ℕ) (Ψ : ℕ) : Prop where
  xs : t.nat "x" = x
  lists : Lists G t
  chain : Chain (t.natArray "next") (t.nat "h") l
  sub : ∀ i ∈ l, i ∈ G.adj x
  flags : Flags G Y t
  queue : IsHeap B t Y (t.realArray "r") Ψ
  space : t.nat "size" + l.length ≤ S
  progress : Partial G x Y s t l

set_option maxHeartbeats 1200000 in
theorem scan_spec (L : Lists G s) (D : Flags G Y s) (hx : x < G.n) (sx : s.nat "x" = x)
    (H : IsHeap B s Y (s.realArray "r") Φ) (sz : s.nat "size" + (G.adj x).length ≤ B) :
    Within scan s (94 * (G.adj x).length + 2) fun t =>
      ∃ Ψ ≤ Φ + 87 * (G.adj x).length, IsHeap B t Y (t.realArray "r") Ψ ∧
        t.nat "size" ≤ s.nat "size" + (G.adj x).length ∧
        Relaxed G x Y (s.realArray "r") (s.natArray "par") (t.realArray "r") (t.natArray "par") := by
  apply Within.of_wp
  rw [scan,wp_seq,wp_setNat]
  refine ⟨by omega, wp_loop (fun t k => ∃ l Ψ,
    State G x Y B (s.nat "size" + (G.adj x).length) s t l Ψ ∧
    Ψ + 87*l.length ≤ Φ + 87*(G.adj x).length ∧ 94*l.length+1 ≤ k) ?_ ?_⟩
  · refine ⟨G.adj x, Φ, ⟨by simp [sx], L.copy rfl rfl rfl rfl, ?_, fun _ h => h,
      D, H.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl), le_rfl, ?_⟩, le_rfl, by omega⟩
    · simpa [sx] using L.links x hx
    · exact ⟨fun y => le_rfl,fun y => .inl ⟨rfl,rfl⟩,fun _ hi hn => (hn hi).elim⟩
  rintro t k ⟨l,Ψ,A,hΦ,hk⟩
  cases l with
  | nil =>
    have z : t.nat "h" = 0 := A.chain
    refine ⟨by omega,fun h => absurd h (by simp [z]), fun _ =>
      ⟨Ψ,by simpa using hΦ,A.queue,by simpa using A.space,
        A.progress.mono,A.progress.change,?_⟩⟩
    rintro y w hy ⟨_,i,hi,rfl,rfl⟩
    exact A.progress.upper i hi (by simp) hy
  | cons i l =>
    obtain ⟨th,tl⟩ := A.chain
    have hi := A.sub i List.mem_cons_self
    have st := A.space
    simp only [List.length_cons] at st hΦ hk
    refine ⟨by omega, fun _ => ?_, fun h => absurd h (by simp [th])⟩
    rw [wp_seq]
    refine Within.wp (one_spec A.lists A.flags hx hi A.xs th A.queue (by omega)) (by omega) ?_
    rintro u k' ⟨ω',hw,U,us,C⟩ hf hk'
    rw [wp_setNat]
    have ll : Lists G u := A.lists.copy (hf.natArray _ (by decide)) (hf.natArray _ (by decide))
      (hf.natArray _ (by decide)) (hf.realArray _ (by decide))
    refine ⟨by omega,l,ω',⟨?_,ll.copy rfl rfl rfl rfl,?_,
      fun j hj => A.sub j (List.mem_cons_of_mem i hj),?_,
      U.congr rfl rfl (fun _ _ => rfl) rfl (fun _ _ => rfl),?_,?_⟩,by omega,by omega⟩
    · simp [hf.nat "x" (by decide),A.xs]
    · simpa [hf.nat "h" (by decide),hf.natArray "next" (by decide),th] using tl
    · intro y hy
      rw [Memory.natArray_setNat,hf.natArray "done" (by decide)]
      exact A.flags y hy
    · simp; omega
    · have a := A.progress.advance hx hi C
      exact ⟨a.mono,a.change,a.upper⟩

end Prim
