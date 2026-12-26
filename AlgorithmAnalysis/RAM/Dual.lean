module
public import AlgorithmAnalysis.RAM.Logic

@[expose] public section
/-! An order-dual compiler for real expressions built by addition and subtraction. The code only
reverses comparisons. Negation lives entirely in the simulation proof. -/
namespace AlgorithmAnalysis.Dual
open AlgorithmAnalysis.RAM Function
noncomputable section
def neg (f : ℕ → ℝ) : ℕ → ℝ := fun i => -f i
def flip (s : Memory) : Memory := ⟨s.nat,s.natArray,fun x => -s.real x,fun x => neg (s.realArray x)⟩
@[simp] theorem twice (s : Memory) : flip (flip s) = s := by
  ext <;> simp [flip,neg]
@[simp] theorem nat (e : NatExpr) (s : Memory) : e.eval (flip s) = e.eval s := by
  induction e <;> simp_all [NatExpr.eval,flip]

def good : RealExpr → Bool
  | .one | .mul _ _ | .div _ _ => false
  | .add a b | .sub a b => good a && good b
  | _ => true

theorem real (e : RealExpr) (s : Memory) (h : good e = true) :
    e.eval (flip s) = -e.eval s := by
  induction e with
  | one | mul | div => contradiction
  | add a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    simp [RealExpr.eval,ha x,hb y,add_comm]
  | sub a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [RealExpr.eval,RealExpr.eval,ha x,hb y,neg_sub_neg,neg_sub]
  | get => simp only [RealExpr.eval,nat]; rfl
  | zero => simp [RealExpr.eval]
  | reg => rfl

end
def valid : Test → Bool
  | .realLt a b => good a && good b
  | _ => true
def swap : Test → Test
  | .realLt a b => .realLt b a
  | k => k

theorem test (t : Test) (s : Memory) (h : valid t = true) :
    (swap t).Holds (flip s) ↔ t.Holds s := by
  cases t with
  | realLt a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
    simp [Test.Holds,swap,real a s x,real b s y]
  | _ => simp [Test.Holds,swap]

def validP : Program → Bool
  | .setReal _ e | .setRealArray _ _ e => good e
  | .seq a b => validP a && validP b
  | .cond g a b => valid g && validP a && validP b
  | .loop g p => valid g && validP p
  | _ => true

def compile : Program → Program
  | .cond g a b => .cond (swap g) (compile a) (compile b)
  | .loop g p => .loop (swap g) (compile p)
  | .seq a b => .seq (compile a) (compile b)
  | p => p

private theorem out {P : Program} {s t u : Memory} {k : ℕ} (r : Runs P s k t)
    (e : t = u) : Runs P s k u := e ▸ r

theorem run {P : Program} {s t : Memory} {k : ℕ} (r : Runs P s k t)
    (ok : validP P = true) : Runs (compile P) (flip s) k (flip t) := by
  induction r with
  | skip => exact .skip _
  | setNat s x e => simpa only [nat] using! Runs.setNat (flip s) x e
  | setNatArray s a i e => simpa only [nat] using! Runs.setNatArray (flip s) a i e
  | setReal s x e =>
    have h := Runs.setReal (flip s) x e
    rw [real _ _ ok] at h
    refine out h ?_
    ext y <;> simp [flip,neg]
    by_cases f : y = x <;> simp [f]
  | setRealArray s a i e =>
    have h := Runs.setRealArray (flip s) a i e
    rw [real _ _ ok,nat] at h
    refine out h ?_
    ext y j <;> simp [flip,neg]
    by_cases e : y = a <;> simp [e,neg]
    by_cases d : j = i.eval s <;> simp [d,neg]
  | seq _ _ a b =>
    simp only [validP,Bool.and_eq_true] at ok
    exact .seq (a ok.1) (b ok.2)
  | condTrue e _ ih =>
    simp only [validP,Bool.and_eq_true] at ok
    exact .condTrue ((test _ _ ok.1.1).mpr e) (ih ok.1.2)
  | condFalse e _ ih =>
    simp only [validP,Bool.and_eq_true] at ok
    exact .condFalse (fun h => e ((test _ _ ok.1.1).mp h)) (ih ok.2)
  | loopTrue e _ _ body rest =>
    have h := rest ok
    simp only [validP,Bool.and_eq_true] at ok
    exact .loopTrue ((test _ _ ok.1).mpr e) (body ok.2) h
  | loopFalse e =>
    simp only [validP,Bool.and_eq_true] at ok
    exact .loopFalse (fun h => e ((test _ _ ok.1).mp h))

end AlgorithmAnalysis.Dual
