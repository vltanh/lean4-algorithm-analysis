-- Adapted for Lean 4.26 from formal-network-science/lean4-nagamochi1992 (Apache-2.0). See NOTICE.

import Nagamochi1992.Programs.Code

/-! # What the memory of the programs represents -/


namespace Nagamochi1992.Programs


/-- The pointer `p` leads through the array `next` to the entries of the list `l`, in order. A
pointer to the entry `i` is `i + 1`, and `0` is the end of a list. -/
def Chain (next : ℕ → ℕ) : ℕ → List ℕ → Prop
  | p, [] => p = 0
  | p, i :: l => p = i + 1 ∧ Chain next (next i) l

end Nagamochi1992.Programs
