module
public import AlgorithmAnalysis.RAM.Logic

/-! # Programs that use some of the real operations

A result about a machine with fewer operations, say one that only adds, needs programs that use no
other operation. `P.usesOnly o` says that the text of `P` has only the real operations that `o`
allows. For a given program it holds by computation. -/

@[expose] public section
namespace AlgorithmAnalysis.RAM

/-- The operations that a real expression may use, besides reading registers and arrays. -/
structure RealOps where
  one : Bool := false
  add : Bool := false
  sub : Bool := false
  mul : Bool := false
  div : Bool := false

/-- The expression uses only the operations of `o`. -/
def RealExpr.usesOnly (o : RealOps) : RealExpr → Bool
  | zero | reg _ | get _ _ => true
  | one => o.one
  | add e e' => o.add && e.usesOnly o && e'.usesOnly o
  | sub e e' => o.sub && e.usesOnly o && e'.usesOnly o
  | mul e e' => o.mul && e.usesOnly o && e'.usesOnly o
  | div e e' => o.div && e.usesOnly o && e'.usesOnly o

/-- The test uses only the operations of `o`. -/
def Test.usesOnly (o : RealOps) : Test → Bool
  | realLt e e' => e.usesOnly o && e'.usesOnly o
  | natLt _ _ | natEq _ _ => true

/-- The program uses only the operations of `o`. -/
def Program.usesOnly (o : RealOps) : Program → Bool
  | skip | setNat _ _ | setNatArray _ _ _ => true
  | setReal _ e | setRealArray _ _ e => e.usesOnly o
  | seq P Q => P.usesOnly o && Q.usesOnly o
  | cond b P Q => b.usesOnly o && P.usesOnly o && Q.usesOnly o
  | loop b P => b.usesOnly o && P.usesOnly o

end AlgorithmAnalysis.RAM
