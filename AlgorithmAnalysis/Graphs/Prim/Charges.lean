module
public import AlgorithmAnalysis.Graphs.Prim.Program

@[expose] public section

/-! Repricing works directly on the deep embedding. A charge at a conditional
or loop covers its guard, not the unexecuted program text. -/
namespace Charges
open Nagamochi1992 Nagamochi1992.Programs

def nat : NatExpr → ℕ
  | .zero | .reg _ => 1
  | .succ i | .pred i | .get _ i => nat i + 1
def real : RealExpr → ℕ
  | .zero | .one | .reg _ => 1
  | .get _ i => nat i + 1
  | .add i j => real i + real j + 1
def test : Test → ℕ
  | .natLt i j | .natEq i j => nat i + nat j
  | .realLt i j => real i + real j

def atom : Program → Prop
  | .seq _ _ | .cond _ _ _ | .loop _ _ => False
  | _ => True

/-- Every executed event pays one plus this surcharge. -/
def fee : Program → ℕ
  | .setNat _ e => nat e
  | .setNatArray _ i e => nat i + nat e
  | .setReal _ e => real e
  | .setRealArray _ i e => nat i + real e
  | .cond b _ _ | .loop b _ => test b
  | _ => 0

def peak (a : Program → ℕ) : Program → ℕ
  | .seq p q => max (peak a p) (peak a q)
  | .cond b p q => max (a (.cond b p q) + 1) (max (peak a p) (peak a q))
  | .loop b p => max (a (.loop b p) + 1) (peak a p)
  | p => a p + 1

/-- The independent charging relation reuses just the single-step leaf rules. -/
inductive Bill (a : Program → ℕ) : Program → Memory → ℕ → Memory → Prop
  | leaf {p s t} : atom p → Runs p s 1 t → Bill a p s (a p+1) t
  | seq {p q s t u i j} : Bill a p s i t → Bill a q t j u → Bill a (.seq p q) s (i+j) u
  | yes {b : Test} {p q s t i} : b.Holds s → Bill a p s i t →
    Bill a (.cond b p q) s (i+(a (.cond b p q)+1)) t
  | no {b : Test} {p q s t i} : ¬ b.Holds s → Bill a q s i t →
    Bill a (.cond b p q) s (i+(a (.cond b p q)+1)) t
  | more {b : Test} {p s t u i j} : b.Holds s → Bill a p s i t →
    Bill a (.loop b p) t j u → Bill a (.loop b p) s (i+j+(a (.loop b p)+1)) u
  | stop {b : Test} {p s} : ¬ b.Holds s → Bill a (.loop b p) s (a (.loop b p)+1) s

theorem transfer {p : Program} {s t : Memory} {k : ℕ} (h : Runs p s k t)
    (a : Program → ℕ) (L : ℕ) (bound : peak a p ≤ L) :
    ∃ u, Bill a p s u t ∧ k ≤ u ∧ u ≤ L*k := by
  induction h with
  | skip => exact ⟨_,.leaf trivial (.skip _),by omega,by simpa [peak] using bound⟩
  | setNat => exact ⟨_,.leaf trivial (.setNat ..),by omega,by simpa [peak] using bound⟩
  | setNatArray => exact ⟨_,.leaf trivial (.setNatArray ..),by omega,by simpa [peak] using bound⟩
  | setReal => exact ⟨_,.leaf trivial (.setReal ..),by omega,by simpa [peak] using bound⟩
  | setRealArray => exact ⟨_,.leaf trivial (.setRealArray ..),by omega,by simpa [peak] using bound⟩
  | seq _ _ ip iq =>
    rw [peak,max_le_iff] at bound
    obtain ⟨i,x,_,_⟩ := ip bound.1
    obtain ⟨j,y,_,_⟩ := iq bound.2
    exact ⟨_,.seq x y,by omega,by rw [Nat.mul_add]; omega⟩
  | condTrue hb _ ip =>
    rw [peak,max_le_iff,max_le_iff] at bound
    obtain ⟨i,x,_,_⟩ := ip bound.2.1
    exact ⟨_,.yes hb x,by omega,by rw [Nat.mul_succ]; omega⟩
  | condFalse hb _ iq =>
    rw [peak,max_le_iff,max_le_iff] at bound
    obtain ⟨i,y,_,_⟩ := iq bound.2.2
    exact ⟨_,.no hb y,by omega,by rw [Nat.mul_succ]; omega⟩
  | loopTrue hb _ _ ip iq =>
    obtain ⟨j,y,_,_⟩ := iq bound
    rw [peak,max_le_iff] at bound
    obtain ⟨i,x,_,_⟩ := ip bound.2
    exact ⟨_,.more hb x y,by omega,by rw [Nat.mul_succ,Nat.mul_add]; omega⟩
  | loopFalse hb =>
    rw [peak,max_le_iff] at bound
    exact ⟨_,.stop hb,by omega,by rw [Nat.mul_one]; exact bound.1⟩

theorem erase {p : Program} {s t : Memory} {u : ℕ} {a : Program → ℕ}
    (h : Bill a p s u t) : ∃ k, Runs p s k t := by
  induction h with
  | leaf _ e => exact ⟨_,e⟩
  | seq _ _ ip iq =>
    obtain ⟨_,x⟩ := ip
    obtain ⟨_,y⟩ := iq
    exact ⟨_,.seq x y⟩
  | yes hb _ ip => obtain ⟨_,x⟩ := ip; exact ⟨_,.condTrue hb x⟩
  | no hb _ iq => obtain ⟨_,x⟩ := iq; exact ⟨_,.condFalse hb x⟩
  | more hb _ _ ip iq =>
    obtain ⟨_,x⟩ := ip
    obtain ⟨_,y⟩ := iq
    exact ⟨_,.loopTrue hb x y⟩
  | stop hb => exact ⟨_,.loopFalse hb⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem peaks : peak fee Prim.prim = 6 ∧ peak fee computeMinCut = 9 ∧
    peak fee computeConnectivityFast = 9 ∧ peak fee checkConnectivity = 7 := by decide

theorem within {p : Program} {s : Memory} {T L : ℕ} {Q : Memory → Prop}
    (run : Within p s T Q) (h : peak fee p ≤ L) :
    ∃ u t, Bill fee p s u t ∧ u ≤ L*T ∧ Q t := by
  obtain ⟨k,t,hr,hk,ht⟩ := run
  obtain ⟨u,hu,_,ub⟩ := transfer hr fee L h
  exact ⟨u,t,hu,ub.trans (Nat.mul_le_mul_left _ hk),ht⟩

theorem prim_fine {G : Prim.Network} {s : Memory} (inp : Prim.Input G s) :
    ∃ u t, Bill fee Prim.prim s u t ∧ u ≤ 6 * Prim.time G.n G.m ∧
    Prim.Certificate G (t.realArray "r") (t.natArray "par") :=
  within (Prim.prim_spec inp) peaks.1.le

end Charges
