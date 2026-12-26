module
public import AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Contract
public import AlgorithmAnalysis.Graphs.PriorityScan.Load

@[expose] public section
namespace AlgorithmAnalysis.SW
open AlgorithmAnalysis.FlatArcs
open AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program Function
open scoped Classical
variable {G : Graph} {P : Part G} {s t : Memory}

def stamp : Program :=
  "opt" ≔ᵣ "r"⟪"x"⟫ᵣ ;;
  forLt "z" "n" (.cond ("rep"⟪"z"⟫ =ₙ "x") ("side"⟦"z"⟧ ≔ 𝟏) ("side"⟦"z"⟧ ≔ 𝟎))
def remember : Program :=
  .cond ("N" =ₙ "n") stamp (.cond ("r"⟪"x"⟫ᵣ <ᵣ "opt") stamp .skip)
def move : Program :=
  .cond ("rep"⟪"z"⟫ =ₙ "x") ("a" ≔ "pen") ("a" ≔ "rep"⟪"z"⟫) ;;
  .cond ("a" =ₙ "N") ("rep"⟦"z"⟧ ≔ "x") ("rep"⟦"z"⟧ ≔ "a")
def compress : Program := "N" ≔ .pred "N" ;; forLt "z" "n" move

structure CopyInv (P : Part G) (s : Memory) (i : ℕ) (t : Memory) : Prop where
  rep : ∀ j < G.n, t.natArray "rep" j = P.f j
  last : t.nat "x" = s.nat "x"
  ok : ∀ j < i, marked t j ↔ chosen P s j

theorem stamp_spec (I : State P s) :
    Within stamp s (4*G.n+3) fun t =>
      (∀ i < G.n, marked t i ↔ chosen P s i) ∧ t.real "opt" = score s := by
  let t := s.setReal "opt" (score s)
  let body := Program.cond ("rep"⟪"z"⟫ =ₙ "x") ("side"⟦"z"⟧ ≔ 𝟏) ("side"⟦"z"⟧ ≔ 𝟎)
  have h : Within (forLt "z" "n" body) t (4*G.n+2)
      (fun u => CopyInv P s G.n u ∧ u.nat "n" = G.n ∧ u.nat "z" = G.n) := by
    refine Within.forLt (c := 2) (CopyInv P s) (by decide) I.n ⟨I.rep,rfl,by simp⟩ ?_
    intro i u hi ui un A
    apply Within.of_wp
    simp only [body,wp_cond,wp_setNatArray,Test.Holds,NatExpr.eval,ui,A.rep _ hi,A.last]
    refine ⟨by decide,fun e => ⟨by decide,ui,un,?_,?_,?_⟩,fun e => ⟨by decide,ui,un,?_,?_,?_⟩⟩
    all_goals try first | exact A.rep | exact A.last
    all_goals
      intro j hj
      simp only [marked,Memory.natArray_setNat,Memory.natArray_setNatArray,ite_true]
      by_cases eq : j = i
      · subst j; simp [chosen,e]
      rw [update_of_ne eq]
      exact A.ok _ (by omega)
  apply Within.of_wp
  rw [stamp,wp_seq,wp_setReal]
  refine ⟨by omega,h.wp (by omega) ?_⟩
  rintro u k ⟨a,_,_⟩ f _
  rw [f.real _ (by decide)]
  exact ⟨a.ok,rfl⟩

theorem remember_spec (I : State P s) (le : P.k ≤ G.n) :
    Within remember s (4*G.n+5) (Saved P s) := by
  have yes (h : P.k < G.n → score s ≤ s.real "opt") :
      Within stamp s (4*G.n+3) (Saved P s) := by
    refine (stamp_spec I).mono le_rfl ?_
    rintro t ⟨a,b⟩
    exact ⟨.inl ⟨a,b⟩,fun l => b.trans_le (h l),b.le⟩
  apply Within.of_wp
  simp only [remember,wp_cond,Test.Holds,NatExpr.eval,RealExpr.eval,I.live,I.n]
  refine ⟨by omega,fun e => (yes (by intro; omega)).wp (by omega) (fun _ _ h _ _ => h),
    fun e => ⟨by omega,fun w => (yes (fun _ => w.le)).wp (by omega) (fun _ _ h _ _ => h),?_⟩⟩
  intro w
  rw [wp_skip]
  exact ⟨by omega,.inr ⟨by omega,rfl,rfl⟩,fun _ => le_rfl,le_of_not_gt w⟩

structure Moving (P : Part G) (x b i : ℕ) (t : Memory) : Prop where
  last : t.nat "x" = x
  pen : t.nat "pen" = b
  top : t.nat "N" = P.k-1
  before : ∀ j < i, t.natArray "rep" j = Part.shrink x b (P.k-1) (P.f j)
  after : ∀ j < G.n, i ≤ j → t.natArray "rep" j = P.f j

theorem compress_spec (I : State P s) (x b : ℕ) (hx : s.nat "x" = x) (hb : s.nat "pen" = b)
    (xt : x < P.k) (bt : b < P.k) (ne : x ≠ b) :
    Within compress s (6*G.n+3) (State (P.merge xt bt ne)) := by
  let t := s.setNat "N" (P.k-1)
  have h : Within (forLt "z" "n" move) t (6*G.n+2)
      (fun u => Moving P x b G.n u ∧ u.nat "n" = G.n ∧ u.nat "z" = G.n) := by
    refine Within.forLt (c := 4) (Moving P x b) (by decide) I.n
      ⟨hx,hb,rfl,by simp,fun j hj _ => I.rep j hj⟩ ?_
    intro i u hi ui un A
    have next : Moving P x b (i+1)
        ((u.setNatArray "rep" i (Part.shrink x b (P.k-1) (P.f i))).setNat "z" (i+1)) := by
      refine ⟨A.last,A.pen,A.top,?_,?_⟩
      · intro j hj
        simp only [Memory.natArray_setNat,Memory.natArray_setNatArray,ite_true]
        by_cases e : j = i
        · subst j; simp
        rw [update_of_ne e]; exact A.before _ (by omega)
      · intro j hj ge
        simp only [Memory.natArray_setNat,Memory.natArray_setNatArray,ite_true]
        rw [update_of_ne (show j ≠ i by omega)]
        exact A.after _ hj (by omega)
    apply Within.of_wp
    simp only [move,wp_seq,wp_cond,wp_setNat,wp_setNatArray,Test.Holds,NatExpr.eval,
      Memory.nat_setNat,Memory.nat_setNatArray,String.reduceEq,reduceIte,
      ui,A.after _ hi le_rfl,A.last,A.pen,A.top]
    refine ⟨by decide,fun e => ⟨by decide,by decide,fun f => ⟨by decide,trivial,un,?_⟩,
      fun f => ⟨by decide,trivial,un,?_⟩⟩,fun e => ⟨by decide,by decide,
      fun f => ⟨by decide,trivial,un,?_⟩,fun f => ⟨by decide,trivial,un,?_⟩⟩⟩
    all_goals
      unfold Part.shrink at next
      dsimp only at next
      first | rw [ite_eq_left e,ite_eq_left f] at next | rw [ite_eq_left e,ite_eq_right f] at next | rw [ite_eq_right e,ite_eq_left f] at next | rw [ite_eq_right e,ite_eq_right f] at next
      exact ⟨A.last,A.pen,A.top,next.before,next.after⟩
  apply Within.of_wp
  rw [compress,wp_seq,wp_setNat]
  simp only [NatExpr.eval,I.live]
  refine ⟨by omega,h.wp (by omega) ?_⟩
  rintro u k ⟨a,_,_⟩ f _
  exact ⟨I.toInput.copy (f.nat _ (by decide)) (f.nat _ (by decide))
    (f.natArray _ (by decide)) (f.natArray _ (by decide)) (f.realArray _ (by decide)),
    a.top,a.before⟩

end AlgorithmAnalysis.SW
