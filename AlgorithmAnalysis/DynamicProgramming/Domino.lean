module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Domino tilings by broken profiles

Number the cells in row-major order. Bit k of the current profile
records whether a domino started earlier covers the cell k steps ahead.
One row of the table describes a cell and every possible profile there.
The specification counts unordered sets of disjoint dominoes.
-/
@[expose] public section
namespace AlgorithmAnalysis.Domino
open Finset

abbrev Piece := ℕ × ℕ
def touches (e : Piece) (x : ℕ) := e.1 = x ∨ e.2 = x
def right (w i : ℕ) := i % w + 1 < w
instance (w i : ℕ) : Decidable (right w i) := inferInstanceAs (Decidable (i % w + 1 < w))
def adjacent (w i j : ℕ) := (right w i ∧ j = i+1) ∨ (0 < w ∧ j = i+w)

structure Tiled (w : ℕ) (s : Finset ℕ) (d : Finset Piece) : Prop where
  inside : ∀ e ∈ d, e.1 ∈ s ∧ e.2 ∈ s ∧ adjacent w e.1 e.2
  cover : ∀ x ∈ s, ∃ e ∈ d, touches e x
  unique : ∀ e ∈ d, ∀ f ∈ d, ∀ x, touches e x → touches f x → e = f

noncomputable def tilings (w : ℕ) (s : Finset ℕ) : Finset (Finset Piece) := by
  classical
  exact (s ×ˢ s).powerset.filter (Tiled w s)

variable {w i j x : ℕ} {s : Finset ℕ} {d : Finset Piece}

theorem mem_tilings : d ∈ tilings w s ↔ Tiled w s d := by
  classical
  rw [tilings,mem_filter,mem_powerset]
  exact and_iff_right_of_imp (fun ok e m =>
    mem_product.mpr ⟨(ok.inside _ m).1,(ok.inside _ m).2.1⟩)

@[simp] theorem tilings_empty (w : ℕ) : tilings w ∅ = {∅} := by
  ext d
  rw [mem_tilings,mem_singleton]
  constructor
  · intro ok
    exact eq_empty_iff_forall_notMem.mpr (fun e m => notMem_empty _ (ok.inside e m).1)
  · rintro rfl; constructor <;> simp

def remove (s : Finset ℕ) (i j : ℕ) := (s.erase i).erase j

theorem Tiled.cell (ok : Tiled w s d) {e : Piece} (m : e ∈ d) (h : touches e x) : x ∈ s :=
  h.elim (fun eq => eq ▸ (ok.inside _ m).1) (fun eq => eq ▸ (ok.inside _ m).2.1)

theorem Tiled.strip (ok : Tiled w s d) (m : (i,j) ∈ d) :
    Tiled w (remove s i j) (d.erase (i,j)) := by
  have take (e) (h : e ∈ d.erase (i,j)) (x : ℕ) (a : touches e x) : x ∈ remove s i j := by
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    have no : ¬ touches (i,j) x := fun b => ne (ok.unique _ mem _ m x a b)
    exact mem_erase.mpr ⟨fun eq => no (.inr eq.symm),
      mem_erase.mpr ⟨fun eq => no (.inl eq.symm),ok.cell mem a⟩⟩
  constructor
  · intro e h
    exact ⟨take _ h _ (.inl rfl),take _ h _ (.inr rfl),
      (ok.inside _ (mem_erase.mp h).2).2.2⟩
  · intro x h
    obtain ⟨nj,ni,h⟩ := (show x ≠ j ∧ x ≠ i ∧ x ∈ s by simpa [remove] using h)
    obtain ⟨e,a,b⟩ := ok.cover x h
    have ne : e ≠ (i,j) := by rintro rfl; exact b.elim (Ne.symm ni) (Ne.symm nj)
    exact ⟨_,mem_erase.mpr ⟨ne,a⟩,b⟩
  · exact fun e a f b => ok.unique e (mem_erase.mp a).2 f (mem_erase.mp b).2

theorem glue (hi : i ∈ s) (hj : j ∈ s) (adj : adjacent w i j)
    (ok : Tiled w (remove s i j) d) : Tiled w s (insert (i,j) d) := by
  have no (e) (m : e ∈ d) (x : ℕ) (a : touches e x) (b : touches (i,j) x) : False := by
    obtain ⟨nj,h⟩ := mem_erase.mp (ok.cell m a)
    exact b.elim (Ne.symm (mem_erase.mp h).1) (Ne.symm nj)
  constructor
  · intro e h
    rcases mem_insert.mp h with rfl | m
    · exact ⟨hi,hj,adj⟩
    obtain ⟨a,b,c⟩ := ok.inside e m
    exact ⟨(mem_erase.mp (mem_erase.mp a).2).2,(mem_erase.mp (mem_erase.mp b).2).2,c⟩
  · intro x h
    by_cases near : touches (i,j) x
    · exact ⟨_,mem_insert_self _ _,near⟩
    obtain ⟨e,m,a⟩ := ok.cover x (mem_erase.mpr ⟨fun eq => near (.inr eq.symm),
      mem_erase.mpr ⟨fun eq => near (.inl eq.symm),h⟩⟩)
    exact ⟨_,mem_insert_of_mem m,a⟩
  · intro e he f hf x a b
    rcases mem_insert.mp he with rfl | u <;> rcases mem_insert.mp hf with rfl | v
    · rfl
    · exact False.elim (no _ v _ b a)
    · exact False.elim (no _ u _ a b)
    · exact ok.unique _ u _ v _ a b

noncomputable def family (w : ℕ) (s : Finset ℕ) (i j : ℕ) :=
  if j ∈ s then (tilings w (remove s i j)).image (insert (i,j)) else ∅

theorem family_iff (hi : i ∈ s) (adj : adjacent w i j) :
    d ∈ family w s i j ↔ d ∈ tilings w s ∧ (i,j) ∈ d := by
  rw [family,mem_tilings]
  split
  next hj =>
    constructor
    · intro h
      obtain ⟨e,m,rfl⟩ := mem_image.mp h
      exact ⟨glue hi hj adj (mem_tilings.mp m),mem_insert_self _ _⟩
    · rintro ⟨ok,m⟩
      exact mem_image.mpr ⟨_,mem_tilings.mpr (ok.strip m),insert_erase m⟩
  next hj =>
    exact iff_of_false (notMem_empty _) (fun h => hj (h.1.inside _ h.2).2.1)

theorem family_card (w : ℕ) (s : Finset ℕ) (i j : ℕ) :
    (family w s i j).card = if j ∈ s then (tilings w (remove s i j)).card else 0 := by
  rw [family]
  split
  · have fresh {d : Finset Piece} (m : d ∈ tilings w (remove s i j)) : (i,j) ∉ d :=
      fun h => notMem_erase _ _ ((mem_tilings.mp m).inside _ h).2.1
    refine card_image_of_injOn ?_
    intro d a e b eq
    have := congrArg (fun x : Finset Piece => x.erase (i,j)) eq
    simpa only [erase_insert (fresh a),erase_insert (fresh b)] using this
  · rfl


noncomputable def choices (w : ℕ) (s : Finset ℕ) (i j : ℕ) :=
  if j ∈ s then (tilings w (remove s i j)).card else 0

theorem first_cell (hw : 0 < w) (hi : i ∈ s) (low : ∀ x ∈ s, i ≤ x) :
    (tilings w s).card =
      (if right w i then choices w s i (i+1) else 0) + choices w s i (i+w) := by
  have down (d : Finset Piece) : d ∈ family w s i (i+w) ↔
      d ∈ tilings w s ∧ (i,i+w) ∈ d := family_iff hi (.inr ⟨hw,rfl⟩)
  let h := if right w i then family w s i (i+1) else ∅
  have eq : tilings w s = h ∪ family w s i (i+w) := by
    ext d
    rw [mem_union,down]
    constructor
    · intro m
      have ok := mem_tilings.mp m
      obtain ⟨⟨a,b⟩,mem,cover⟩ := ok.cover _ hi
      obtain ⟨left,_,adj⟩ := ok.inside _ mem
      have le : i ≤ a := low _ left
      change a = i ∨ b = i at cover
      change (right w a ∧ b = a+1) ∨ 0 < w ∧ b = a+w at adj
      have e : a = i := by omega
      subst a
      rcases adj with ⟨can,rfl⟩ | ⟨_,rfl⟩
      · left
        rw [show h = _ from ite_eq_left can]
        exact (family_iff hi (.inl ⟨can,rfl⟩)).mpr ⟨m,mem⟩
      · exact .inr ⟨m,mem⟩
    · rintro (m | m)
      · unfold h at m
        split at m
        next can => exact ((family_iff hi (.inl ⟨can,rfl⟩)).mp m).1
        next => exact False.elim (notMem_empty _ m)
      · exact m.1
  have dis : Disjoint h (family w s i (i+w)) := by
    unfold h
    split
    next can =>
      apply disjoint_left.mpr
      intro d a b
      obtain ⟨m,e⟩ := (family_iff hi (.inl ⟨can,rfl⟩)).mp a
      have dup := (mem_tilings.mp m).unique _ e _ ((down d).mp b).2 i (.inl rfl) (.inl rfl)
      have same := (Prod.mk.inj dup).2
      unfold right at can
      omega
    next => simp
  rw [eq,card_union_of_disjoint dis,family_card]
  unfold h
  split <;> simp [choices,family_card]

def cells (size i mask : ℕ) :=
  (Ico i size).filter fun j => mask.testBit (j-i) = false

theorem mem_cells {size m : ℕ} :
    j ∈ cells size i m ↔ i ≤ j ∧ j < size ∧ m.testBit (j-i) = false := by
  simp [cells,and_assoc]

theorem shift (size i m : ℕ) :
    cells size (i+1) (m >>> 1) = (cells size i m).erase i := by
  ext x
  simp only [mem_cells,mem_erase,Nat.testBit_shiftRight]
  by_cases le : i+1 ≤ x
  · rw [show 1+(x-(i+1)) = x-i by omega]
    simp [le,show x ≠ i by omega,show i ≤ x by omega]
  · omega

def reserve (m delta : ℕ) := (m >>> 1) ||| (2^(delta-1))

theorem reserve_spec (size i m k : ℕ) (pos : 0 < k) :
    cells size (i+1) (reserve m k) = remove (cells size i m) i (i+k) := by
  rw [remove,← shift]
  ext x
  simp only [mem_cells,mem_erase,reserve,Nat.testBit_or,Bool.or_eq_false_iff,
    Nat.testBit_two_pow,decide_eq_false_iff_not]
  constructor
  · rintro ⟨le,lt,a,b⟩
    exact ⟨by omega,le,lt,a⟩
  · rintro ⟨ne,le,lt,a⟩
    exact ⟨le,lt,a,by omega⟩

abbrev Profile (w : ℕ) := Fin (2^w)
abbrev Row (w : ℕ) := Profile w → ℕ

def next (p : Profile w) : Profile w :=
  ⟨p.val >>> 1,(Nat.shiftRight_le _ _).trans_lt p.isLt⟩

def place (p : Profile w) (k : ℕ) (pos : 0 < k) (le : k ≤ w) : Profile w :=
  ⟨reserve p k,Nat.or_lt_two_pow (next p).isLt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))⟩

def attempt (size i : ℕ) (p : Profile w) (row : Row w) (k : ℕ) (pos : 0 < k) (le : k ≤ w) :=
  if i+k < size ∧ p.val.testBit k = false then row (place p k pos le) else 0

def value (size i : ℕ) (row : Row w) (p : Profile w) :=
  if p.val.testBit 0 then row (next p) else
    if hw : 0 < w then
      (if right w i then attempt size i p row 1 Nat.one_pos hw else 0) +
      attempt size i p row w hw le_rfl
    else 0


def Correct (size i : ℕ) (row : Row w) :=
  ∀ p : Profile w, row p = (tilings w (cells size i p.val)).card

theorem attempt_spec {size : ℕ} {row : Row w} (ok : Correct size (i+1) row)
    (p : Profile w) (k : ℕ) (pos : 0 < k) (le : k ≤ w) :
    attempt size i p row k pos le = choices w (cells size i p.val) i (i+k) := by
  unfold Correct at ok
  simp only [attempt,choices,ok,place,reserve_spec _ _ _ _ pos,mem_cells,
    Nat.le_add_right,Nat.add_sub_cancel_left,true_and]

theorem value_spec {size : ℕ} {row : Row w} (hw : 0 < w) (lt : i < size)
    (ok : Correct size (i+1) row) : Correct size i (value size i row) := by
  intro p
  by_cases bit : p.val.testBit 0 = true
  · have free : i ∉ cells size i p.val := by simp [mem_cells,bit]
    unfold Correct at ok
    simp only [value,ite_eq_left bit,ok,next,shift,erase_eq_of_notMem free]
  · have free : i ∈ cells size i p.val := by simp [mem_cells,bit,lt]
    rw [value,ite_eq_right bit,dite_eq_left hw,first_cell hw free (fun _ m => (mem_cells.mp m).1)]
    rw [attempt_spec ok,attempt_spec ok]

inductive Work | cell

def table (w size : ℕ) : ℕ → Measured Work (Row w)
  | 0 => .pure (fun _ => 1)
  | k+1 => (table w size k).bind fun row =>
    Measured.materialize Work (value size (size-(k+1)) row)

def count (h w : ℕ) :=
  (table w (h*w) (h*w)).map fun row => row ⟨0,Nat.two_pow_pos _⟩

theorem table_spec (w size k : ℕ) (room : k ≤ size) (positive : 0 < size → 0 < w) :
    let z := table w size k
    Correct size (size-k) z.value ∧ z.cost = k*2^w := by
  induction k with
  | zero =>
    have none (m : ℕ) : cells size size m = ∅ := by simp [cells]
    simp [table,Measured.pure,Correct,none]
  | succ k ih =>
    obtain ⟨ok,cost⟩ := ih (by omega)
    have h : Correct size (size-(k+1)+1) (table w size k).value :=
      by rw [show size-(k+1)+1 = size-k by omega]; exact ok
    have step := value_spec (positive (by omega)) (by omega) h
    simp only [table,Measured.bind,Measured.materialize_exact,cost,Nat.succ_mul,
      Correct,cache_at,and_true]
    exact step

theorem count_spec (h w : ℕ) :
    (count h w).value = (tilings w (range (h*w))).card ∧
    (count h w).cost = h*w*2^w := by
  obtain ⟨ok,price⟩ := table_spec w (h*w) (h*w) le_rfl (fun h => Nat.pos_of_mul_pos_left h)
  have result := ok ⟨0,Nat.two_pow_pos _⟩
  have all : cells (h*w) 0 0 = range (h*w) := by ext; simp [mem_cells]
  rw [Nat.sub_self] at result
  exact ⟨by simpa only [all] using! result,price⟩

end AlgorithmAnalysis.Domino
