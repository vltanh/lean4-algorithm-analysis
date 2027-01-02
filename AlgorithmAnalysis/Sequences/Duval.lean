module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Infix
public import AlgorithmAnalysis.Sequences.WordOrder
public import Mathlib.Data.List.Rotate

/-!
# Duval's Lyndon factorization

The scan reads copies of a Lyndon word followed by a proper prefix.
A larger letter promotes the whole run to a Lyndon word. A smaller
letter ends the run, leaving the partial copy for the next scan.
Each comparison of letters returns their three-way order.
-/
@[expose] public section
namespace AlgorithmAnalysis.Duval

abbrev Word := List ℕ

def Lyndon (w : Word) :=
  w ≠ [] ∧ ∀ v, v <:+ w → v ≠ [] → v.length < w.length → w < v

variable {w v u r s : Word} {a c : ℕ}

theorem single (a : ℕ) : Lyndon [a] := by
  refine ⟨by simp,fun v _ non lt => ?_⟩
  have := List.length_pos_of_ne_nil non
  simp at lt
  contradiction

private theorem change_tail (r u v s : Word) (lt : r ++ u < v) (len : v.length ≤ r.length) :
    r ++ s < v := by
  induction r generalizing v with
  | nil =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst v
    exact False.elim (List.not_lt_nil _ lt)
  | cons a r ih =>
    change a :: (r ++ u) < v at lt
    cases lt with
    | rel h => exact List.Lex.rel h
    | cons h => exact List.Lex.cons (ih _ h (Nat.le_of_succ_le_succ len))

private theorem separate (h : w < v) (size : v.length ≤ w.length) (x y : Word) :
    w ++ x < v ++ y :=
  List.Lex.append_right _ _ (change_tail w [] v x (by simpa) size)

theorem Lyndon.join (left : Lyndon w) (right : Lyndon v)
    (lt : w ++ v < v) : Lyndon (w ++ v) := by
  refine ⟨by simp [left.1],fun s sub ne short => ?_⟩
  have last := List.suffix_append w v
  by_cases h : s.length ≤ v.length
  · have tail := List.suffix_of_suffix_length_le sub last h
    rcases h.eq_or_lt with eq | small
    · rwa [tail.eq_of_length eq]
    exact lt_trans lt (right.2 s tail ne small)
  obtain ⟨p,rfl⟩ := List.suffix_of_suffix_length_le last sub (by omega)
  have smaller : p.length < w.length := by simpa using short
  have proper : p <:+ w := List.suffix_append_self_iff.mp sub
  have live : p ≠ [] := by rintro rfl; simp at h
  exact separate (left.2 _ proper live smaller) smaller.le _ _

/-- Increasing a letter and cutting there preserves the Lyndon property. -/
theorem Lyndon.raise (h : Lyndon (r ++ a::s)) (lt : a < c) :
    Lyndon (r ++ [c]) := by
  refine ⟨by simp,fun q sub non short => ?_⟩
  obtain ⟨p,rfl,hp⟩ := (List.suffix_concat_iff.mp sub).resolve_left non
  have size : p.length < r.length := by simpa using short
  have tail : p ++ a::s <:+ r ++ a::s := List.suffix_append_self_iff.mpr hp
  have less := h.2 _ tail (by simp) (by simp [size])
  have up : p ++ a::s < p ++ [c] := List.Lex.append_left _ (.rel lt) _
  exact change_tail r (a::s) _ [c] (lt_trans less up) (by simp; omega)

def copies (w : Word) (n : ℕ) := (List.replicate n w).flatten

@[simp] theorem copies_zero (w : Word) : copies w 0 = [] := rfl

theorem copies_succ (w : Word) (n : ℕ) : copies w (n+1) = w ++ copies w n := by
  simp [copies,List.replicate_succ]

theorem copies_right (w : Word) (n : ℕ) : copies w (n+1) = copies w n ++ w := by
  simp [copies,List.replicate_succ']

theorem Lyndon.promote (h : Lyndon w) (eq : w = r ++ a::s) (lt : a < c) (n : ℕ) :
    Lyndon (copies w n ++ (r ++ [c])) := by
  have grow (i : ℕ) :
      w ++ (copies w i ++ (r ++ [c])) < copies w i ++ (r ++ [c]) := by
    induction i with
    | zero =>
      simp only [copies_zero,List.nil_append]
      rw [eq,List.append_assoc]
      exact List.Lex.append_left _ (.rel lt) _
    | succ i ih =>
      rw [copies_succ,List.append_assoc]
      exact List.Lex.append_left _ ih _
  induction n with
  | zero => simpa using Lyndon.raise (eq ▸ h) lt
  | succ n ih =>
    rw [copies_succ,List.append_assoc]
    exact h.join ih (grow n)


structure Run where
  base : Word
  times : ℕ
  rest : Word
  deriving Repr

inductive Work | comparison

/-- The partial prefix r is stored backwards. The list tail holds the
letters still expected in the current copy. -/
def scan (w : Word) (n : ℕ) (r tail : Word) : Word → Measured Work Run
  | [] => .pure ⟨w,n,r.reverse⟩
  | c::xs =>
    match tail with
    | [] => .pure ⟨w,n,r.reverse ++ c::xs⟩
    | a::s =>
      (Measured.tick Work (compare a c)).bind fun o =>
        match o with
        | .gt => .pure ⟨w,n,r.reverse ++ c::xs⟩
        | .lt =>
          let y := copies w n ++ (r.reverse ++ [c])
          scan y 1 [] y xs
        | .eq =>
          if s = [] then scan w (n+1) [] w xs
          else scan w n (c::r) s xs

structure Scanned (text : Word) (m : ℕ) (z : Measured Work Run) : Prop where
  positive : 0 < z.value.times
  word : Lyndon z.value.base
  split : copies z.value.base z.value.times ++ z.value.rest = text
  smaller : z.value.rest < z.value.base
  tests : z.cost ≤ m
  overlap : z.cost + z.value.rest.length ≤ m + z.value.base.length

theorem Scanned.advance {u v : Word} {m : ℕ} {z : Measured Work Run} (h : Scanned u m z)
    (eq : u = v) : Scanned v (m+1) ⟨z.value,1 + z.cost⟩ := by
  exact ⟨h.positive,h.word,h.split.trans eq,h.smaller,
    by have := h.tests; change 1 + z.cost ≤ _; omega,
    by have := h.overlap; change 1 + z.cost + z.value.rest.length ≤ m+1+z.value.base.length; omega⟩

theorem scan_spec (xs : Word) (n : ℕ) (live : 0 < n) (h : Lyndon w)
    (eq : w = r.reverse ++ v) (tail : v ≠ []) :
    Scanned (copies w n ++ (r.reverse ++ xs)) xs.length (scan w n r v xs) := by
  induction xs generalizing w v n r with
  | nil =>
    rcases v with _ | ⟨a,s⟩
    · contradiction
    rw [scan]
    refine ⟨live,h,by simp [Measured.pure],?_,le_rfl,?_⟩
    · change r.reverse < w
      rw [eq]
      simpa using (List.Lex.append_left (· < ·) (t₂:=a::s) List.Lex.nil r.reverse)
    · simp [Measured.pure,eq]
  | cons c xs ih =>
    rcases v with _ | ⟨a,s⟩
    · contradiction
    rw [scan]
    simp only [Measured.bind,Measured.tick_value,Measured.tick_cost,List.length_cons]
    cases order : compare a c with
    | gt =>
      have lt := Nat.compare_eq_gt.mp order
      refine ⟨live,h,rfl,?_,by simp [Measured.pure],?_⟩
      · change r.reverse ++ c::xs < w
        rw [eq]
        exact List.Lex.append_left _ (.rel lt) _
      · simp [Measured.pure,eq]; omega
    | lt =>
      have hy := h.promote eq (Nat.compare_eq_lt.mp order) n
      apply (ih 1 Nat.one_pos hy (r:=[]) (by simp) hy.1).advance
      simp [copies]
    | eq =>
      have same := Nat.compare_eq_eq.mp order
      subst a
      simp only
      split
      next endCopy =>
        subst s
        apply (ih (n+1) (Nat.zero_lt_succ _) h (r:=[]) (by simp) h.1).advance
        rw [copies_right]
        simp [eq]
      next more =>
        apply (ih n live h (r:=c::r) (v:=s) (by simp [eq]) more).advance
        simp


def run (a : ℕ) (xs : Word) := scan [a] 1 [] [a] xs

theorem run_spec (a : ℕ) (xs : Word) : Scanned (a::xs) xs.length (run a xs) := by
  simpa [run,copies] using scan_spec xs 1 Nat.one_pos (single a) (r:=[]) (v:=[a]) rfl (by simp)

def decompose : ℕ → Word → Measured Work (List Word)
  | 0,_ | _+1,[] => .pure []
  | fuel+1,a::xs => (run a xs).bind fun z =>
    (decompose fuel z.rest).map (List.replicate z.times z.base ++ ·)

def factor (w : Word) := decompose w.length w

structure Factors (text : Word) (fs : List Word) : Prop where
  join : fs.flatten = text
  primitive : ∀ p ∈ fs, Lyndon p
  order : fs.Pairwise fun x y => y ≤ x

theorem Factors.le {fs : List Word} (ok : Factors w fs) : ∀ p ∈ fs, p ≤ w := by
  cases fs with
  | nil => simp
  | cons f fs =>
    have h : f ≤ w := by
      rw [← ok.join,List.flatten_cons]
      exact not_lt.mp (List.not_lt.mpr (List.prefix_append f fs.flatten).le)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact h
    · exact ((List.pairwise_cons.mp ok.order).1 p mem).trans h

theorem Scanned.progress {text : Word} {m : ℕ} {z : Measured Work Run}
    (h : Scanned text m z) :
    z.value.base.length + z.value.rest.length ≤ text.length ∧
    z.value.rest.length < text.length := by
  have count := h.positive
  have eq := congrArg List.length h.split
  have pos := List.length_pos_of_ne_nil h.word.1
  cases e : z.value.times with
  | zero => omega
  | succ k =>
    rw [e,copies_succ,List.length_append,List.length_append] at eq
    omega

theorem decompose_spec (fuel : ℕ) (w : Word) (enough : w.length ≤ fuel) :
    let z := decompose fuel w
    Factors w z.value ∧ z.cost ≤ 2*w.length - 2 := by
  induction fuel generalizing w with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst w
    exact ⟨⟨rfl,by simp [decompose,Measured.pure],.nil⟩,le_rfl⟩
  | succ fuel ih =>
    cases w with
    | nil => exact ⟨⟨rfl,by simp [decompose,Measured.pure],.nil⟩,le_rfl⟩
    | cons a xs =>
      have h := run_spec a xs
      obtain ⟨size,small⟩ := h.progress
      obtain ⟨ok,price⟩ := ih (run a xs).value.rest (by omega)
      simp only [decompose,Measured.bind,Measured.map]
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · rw [List.flatten_append,ok.join]
        exact h.split
      · intro p hp
        rcases List.mem_append.mp hp with m | m
        · exact (List.mem_replicate.mp m).2.symm ▸ h.word
        · exact ok.primitive p m
      · refine List.pairwise_append.mpr
          ⟨List.pairwise_replicate.mpr (.inr le_rfl),ok.order,?_⟩
        intro p hp q hq
        rw [(List.mem_replicate.mp hp).2]
        exact (ok.le _ hq).trans h.smaller.le
      · have tests := h.tests
        have overlap := h.overlap
        rw [List.length_cons] at size ⊢
        omega

theorem factor_spec (w : Word) :
    Factors w (factor w).value ∧ (factor w).cost ≤ 2*w.length - 2 :=
  decompose_spec _ _ le_rfl


private theorem ordered_cases {u v : Word} (le : u ≤ v) :
    u <+: v ∨ ∀ x y : Word, u ++ x < v ++ y := by
  rcases lt_or_eq_of_le le with lt | rfl
  · clear le
    induction lt with
    | nil => exact .inl List.nil_prefix
    | rel h => exact .inr fun x y => List.Lex.rel h
    | cons h ih =>
      rcases ih with ⟨s,rfl⟩ | ih
      · exact .inl ⟨s,rfl⟩
      · exact .inr fun x y => List.Lex.cons (ih x y)
  · exact .inl (List.prefix_refl _)

theorem Lyndon.ahead (h : Lyndon w) (fs : List Word) (live : ∀ p ∈ fs, p ≠ [])
    (ordered : ∀ p ∈ fs, p ≤ w) : fs.flatten < w ++ fs.flatten := by
  induction fs with
  | nil =>
    rcases w with _ | ⟨a,w⟩
    · exact False.elim (h.1 rfl)
    · exact List.Lex.nil
  | cons p fs ih =>
    have lt := ih (fun q m => live q (List.mem_cons_of_mem _ m))
      (fun q m => ordered q (List.mem_cons_of_mem _ m))
    have pos := List.length_pos_of_ne_nil (live _ List.mem_cons_self)
    rw [List.flatten_cons]
    rcases ordered_cases (ordered p List.mem_cons_self) with ⟨s,eq⟩ | strong
    · rw [← eq,List.append_assoc]
      apply List.Lex.append_left
      by_cases empty : s = []
      · subst s
        rw [List.nil_append]
        simp only [List.append_nil] at eq
        rwa [eq]
      have tail : s <:+ w := ⟨p,eq⟩
      have len : s.length < w.length := by rw [← eq,List.length_append]; omega
      exact lt_trans lt (separate (h.2 s tail empty len) len.le _ _)
    · exact strong _ _

/-- Among the first k starting positions, use the last factor boundary. -/
def select (k : ℕ) : List Word → Word
  | [] => []
  | w::fs => if k ≤ w.length then w ++ fs.flatten else select (k-w.length) fs

structure Minimum (w : Word) (k : ℕ) (u : Word) : Prop where
  sub : u <:+ w
  early : w.length < u.length + k
  least : ∀ v, v <:+ w → w.length < v.length + k → u ≤ v

theorem Factors.select_spec (fs : List Word) (ok : Factors w fs) (k : ℕ)
    (pos : 0 < k) (le : k ≤ w.length) : Minimum w k (select k fs) := by
  induction fs generalizing w k with
  | nil => rw [← ok.join] at le; simp at le; omega
  | cons p fs ih =>
    obtain ⟨rfl,l,ord⟩ := ok
    obtain ⟨upper,order⟩ := List.pairwise_cons.mp ord
    have ly := l p List.mem_cons_self
    have good (q) (m : q ∈ fs) := l q (List.mem_cons_of_mem _ m)
    have tail : Factors fs.flatten fs := ⟨rfl,good,order⟩
    have small := ly.ahead _ (fun q m => (good q m).1) upper
    rw [List.flatten_cons] at le ⊢
    have best (v : Word) (sub : v <:+ p ++ fs.flatten) (len : fs.flatten.length < v.length) :
        p ++ fs.flatten ≤ v := by
      obtain ⟨r,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) sub len.le
      have proper := List.suffix_append_self_iff.mp sub
      rcases proper.length_le.eq_or_lt with eq | lt
      · rw [proper.eq_of_length eq]
      · have nz : r ≠ [] := by rintro rfl; simp at len
        exact (separate (ly.2 _ proper nz lt) lt.le _ _).le
    have length : (p ++ fs.flatten).length = p.length + fs.flatten.length := List.length_append
    rw [select]
    split
    next stop =>
      exact ⟨List.suffix_refl _,by omega,fun v hv h => best v hv (by omega)⟩
    next cont =>
      have m := ih tail (k-p.length) (by omega) (by omega)
      have size := m.early
      refine ⟨m.sub.trans (List.suffix_append _ _),by omega,?_⟩
      intro v sub hv
      by_cases len : v.length ≤ fs.flatten.length
      · exact m.least v (List.suffix_of_suffix_length_le sub (List.suffix_append _ _) len)
          (by omega)
      · exact (m.least _ (List.suffix_refl _) (by omega)).trans
          (small.le.trans (best _ sub (by omega)))


theorem windows (w : Word) (i : ℕ) (le : i ≤ w.length) :
    ((w ++ w).drop i).take w.length = w.rotate i := by
  rw [List.rotate_eq_drop_append_take le,List.drop_append_of_le_length le,List.take_append,
    List.take_of_length_le (by simp),List.length_drop,Nat.sub_sub_self le]

def rotation (w : Word) := (factor (w ++ w)).map fun fs => (select w.length fs).take w.length

theorem rotation_spec (w : Word) :
    let z := rotation w
    (∃ i, z.value = w.rotate i) ∧ (∀ j, z.value ≤ w.rotate j) ∧
    z.cost ≤ 4*w.length - 2 := by
  obtain ⟨ok,cost⟩ := factor_spec (w ++ w)
  refine ⟨?_,?_,by rw [List.length_append] at cost; exact cost.trans (by omega)⟩
  · by_cases empty : w = []
    · subst w; exact ⟨0,rfl⟩
    have pos := List.length_pos_of_ne_nil empty
    have m := ok.select_spec _ w.length pos (by simp)
    have early := m.early
    let s := select w.length (factor (w++w)).value
    have le : (w++w).length - s.length ≤ w.length := by unfold s; omega
    exact ⟨_,(congrArg (List.take w.length) (List.suffix_iff_eq_drop.mp m.sub)).trans
      (windows _ _ le)⟩
  · intro j
    by_cases empty : w = []
    · subst w; rw [List.rotate_nil]; exact le_rfl
    have pos := List.length_pos_of_ne_nil empty
    have m := ok.select_spec _ w.length pos (by simp)
    have small := Nat.mod_lt j pos
    have sub := List.drop_suffix (j % w.length) (w ++ w)
    have le := m.least _ sub (by rw [List.length_drop,List.length_append]; omega)
    exact (WordOrder.take_mono le w.length).trans_eq
      ((windows _ _ small.le).trans (List.rotate_mod _ _))


theorem final_factor (fs : List Word) (p : Word) (live : p ≠ []) :
    select (fs ++ [p]).flatten.length (fs ++ [p]) = p := by
  induction fs with
  | nil => simp [select]
  | cons x fs ih =>
    have pos : 0 < (fs ++ [p]).flatten.length := by
      have := List.length_pos_of_ne_nil live
      simp; omega
    rw [List.cons_append,List.flatten_cons,List.length_append,select,
      ite_eq_right (by omega),Nat.add_sub_cancel_left,ih]

theorem last_le {fs : List Word} {p : Word} (ok : Factors w (fs ++ [p]))
    (sub : v <:+ w) (ne : v ≠ []) : p ≤ v := by
  have pos := List.length_pos_of_ne_nil ne
  have le := sub.length_le
  have m := ok.select_spec _ w.length (by omega) le_rfl
  have eq := final_factor fs p (ok.primitive _ (by simp)).1
  rw [ok.join] at eq
  rw [← eq]
  exact m.least v sub (by omega)

theorem Factors.init {fs : List Word} {p : Word} (h : Factors w (fs ++ [p])) :
    Factors fs.flatten fs :=
  ⟨rfl,fun y hy => h.primitive y (List.mem_append.mpr (.inl hy)),
    (List.pairwise_append.mp h.order).1⟩

theorem Factors.endWord {fs : List Word} {p : Word} (h : Factors w (fs ++ [p])) :
    p <:+ w ∧ p ≠ [] := by
  refine ⟨⟨fs.flatten,?_⟩,(h.primitive _ (by simp)).1⟩
  simpa using h.join

theorem Factors.unique {fs gs : List Word} (ha : Factors w fs) (hb : Factors w gs) : fs = gs := by
  induction fs using List.reverseRecOn generalizing gs w with
  | nil =>
    rcases List.eq_nil_or_concat gs with rfl | ⟨t,x,rfl⟩
    · rfl
    rw [List.concat_eq_append] at hb
    have ⟨sub,ne⟩ := hb.endWord
    exact False.elim (sub.ne_nil ne ha.join.symm)
  | append_singleton fs p ih =>
    rcases List.eq_nil_or_concat gs with rfl | ⟨t,q,rfl⟩
    · exact False.elim (ha.endWord.1.ne_nil ha.endWord.2 hb.join.symm)
    rw [List.concat_eq_append] at hb ⊢
    have same := le_antisymm (last_le ha hb.endWord.1 hb.endWord.2)
      (last_le hb ha.endWord.1 ha.endWord.2)
    subst q
    have tails : fs.flatten = t.flatten := by simpa using ha.join.trans hb.join.symm
    have eq := ih ha.init (tails.symm ▸ hb.init)
    rw [eq]

end AlgorithmAnalysis.Duval
