module
public import AlgorithmAnalysis.Graphs.Traversal.CoinCollector
public import AlgorithmAnalysis.Graphs.Traversal.Cost

/-!
# Dominance and deletion

A reachable vertex is dominated by itself. For other candidates,
blocking the candidate's outgoing edges tests whether a walk can
avoid it. The dominators of any reachable vertex form a chain.
-/
@[expose] public section
namespace AlgorithmAnalysis.Dominance
open Bucket Search Condensation Finset Measured
variable {n : ℕ} {a : Row n} {s u v x y : V n}

def block (a : Row n) (v : V n) : Row n := Function.update a v []

def Dom (a : Row n) (s u v : V n) :=
  Path a s v ∧ (u=v ∨ ¬Path (block a u) s v)

theorem extend {u x y : V n} (p : Path (block a u) s x) (e : y ∈ a x) (ne : x ≠ u) :
    Path (block a u) s y :=
  .step p (by simpa [block,ne] using e)

theorem unblocked (p : Path (block a u) s v) (ne : u ≠ v) :
    ∃ S, Trip a s v S ∧ u ∉ S := by
  induction p with
  | root => exact ⟨_,.stop _,by simp [ne]⟩
  | @step x y p e ih =>
    have b : x ≠ u := by rintro rfl; simp [block] at e
    obtain ⟨S,t,z⟩ := ih (Ne.symm b)
    have g : y ∈ a x := by simpa [block,b] using e
    exact ⟨_,t.append (.step g (.stop _)),by simp [z,Ne.symm b,ne]⟩

theorem blocked {S : Finset (V n)} (p : Trip a s v S) (ne : u ∉ S) :
    u ≠ v ∧ Path (block a u) s v := by
  induction p with
  | stop => exact ⟨by simpa using ne,.root⟩
  | step e _ ih =>
    simp only [mem_insert,not_or] at ne
    obtain ⟨l,r⟩ := ne
    obtain ⟨b,q⟩ := ih r
    exact ⟨b,(extend .root e (Ne.symm l)).append q⟩

theorem dom_iff :
    Dom a s u v ↔ Path a s v ∧ ∀ S, Trip a s v S → u ∈ S := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun S t => by_contra fun ne => ?_⟩
    obtain ⟨b,e⟩ := blocked t ne
    exact (h.resolve_left b) e
  · rintro ⟨p,h⟩
    refine ⟨p,or_iff_not_imp_left.mpr (fun ne q => ?_)⟩
    obtain ⟨S,t,e⟩ := unblocked q ne
    exact e (h S t)

theorem Dom.live (h : Dom a s u v) : Path a s u := by
  obtain ⟨S,t⟩ := path_trip h.1
  exact t.reaches ((dom_iff.mp h).2 S t)

theorem root (p : Path a s v) : Dom a s s v :=
  dom_iff.mpr ⟨p,fun _ h => h.source⟩

theorem refl (p : Path a s v) : Dom a s v v := ⟨p,.inl rfl⟩

theorem Dom.trans (h : Dom a s u v) (d : Dom a s v x) : Dom a s u x := by
  rcases h.2 with rfl|b
  · exact d
  rcases d.2 with rfl|c
  · exact h
  refine ⟨d.1,.inr (fun p => c ?_)⟩
  clear c d
  induction p with
  | root => exact .root
  | @step x y r e ih =>
    have ne : x ≠ u := by rintro rfl; simp [block] at e
    exact extend ih (by simpa [block,ne] using e) (fun eq => b (eq ▸ r))

theorem Dom.antisymm (h : Dom a s u v) (d : Dom a s v u) : u=v := by
  rcases h.2 with e|b
  · exact e
  rcases d.2 with e|c
  · exact e.symm
  have bypass {x : V n} (p : Path a s x) : Path (block a u) s x ∧ Path (block a v) s x := by
    induction p with
    | root => exact ⟨.root,.root⟩
    | step _ e ih =>
      exact ⟨extend ih.1 e (fun r => c (r ▸ ih.2)),extend ih.2 e (fun r => b (r ▸ ih.1))⟩
  exact (b (bypass h.1).1).elim

theorem Dom.chain (h : Dom a s u x) (d : Dom a s v x) : Dom a s u v ∨ Dom a s v u := by
  rcases h.2 with rfl|b
  · exact .inr d
  rcases d.2 with rfl|c
  · exact .inl h
  by_cases l : Path (block a u) s v
  case neg => exact .inl ⟨d.live,.inr l⟩
  by_cases r : Path (block a v) s u
  case neg => exact .inr ⟨h.live,.inr r⟩
  by_cases ne : u=v
  · exact .inl ⟨d.live,.inl ne⟩
  have bypass {y} (p : Path a s y) : Path (block a u) s y ∨ Path (block a v) s y := by
    induction p with
    | root => exact .inl .root
    | @step z y _ e ih =>
      by_cases zu : z=u
      · subst z; exact .inr (extend r e ne)
      by_cases zv : z=v
      · subst z; exact .inl (extend l e (Ne.symm ne))
      exact ih.imp (fun q => extend q e zu) (fun q => extend q e zv)
  exact (c ((bypass h.1).resolve_left b)).elim

def arcs (a : Row n) := Bucket.arcs ⟨a,fun _ => []⟩

theorem arcs_block (a : Row n) (u : V n) : arcs (block a u) ≤ arcs a := by
  simp only [arcs,Bucket.arcs,degree,List.length_nil,Nat.add_zero,
    ← List.sum_toFinset _ (List.nodup_finRange _)]
  apply sum_le_sum
  intro x _
  by_cases h : x=u <;> simp [block,h,degree]

abbrev Test (n : ℕ) := V n → V n → Bool

def classify (a : Row n) (s : V n) : Measured Bounds.QueueEvent (Test n) :=
  (Bounds.traverse ⟨a,fun _ => []⟩ [s]).bind fun live =>
  (tabulate fun x => Bounds.traverse ⟨block a x,fun _ => []⟩ [s]).map fun rows =>
    fun u v => live[v].isSome && (u==v || !(rows u)[v].isSome)

def Accurate (a : Row n) (s : V n) (test : Test n) :=
  ∀ u v, test u v ↔ Dom a s u v

theorem classify_spec (a : Row n) (s : V n) :
    (classify a s).Ensures ((n+1)*(1+arcs a)) (Accurate a s) := by
  simp only [classify,Measured.bind,Measured.map,tabulate_value,tabulate_cost,Ensures]
  refine ⟨?_,fun u v => ?_⟩
  · have c : (Bounds.traverse ⟨a,fun _ => []⟩ [s]).cost ≤ 1+arcs a := Bounds.stack_bound a [s]
    have b := sum_le_sum (s := univ) fun u _ =>
      (Bounds.stack_bound (block a u) [s]).trans (Nat.add_le_add_left (arcs_block a u) 1)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at b
    rw [Nat.succ_mul,Nat.add_comm (n*_)]
    exact Nat.add_le_add c b
  · change (reach a s v && (u == v || !reach (block a u) s v)) ↔ _
    simp [Dom,reach_iff,Bool.eq_false_iff]

end AlgorithmAnalysis.Dominance
