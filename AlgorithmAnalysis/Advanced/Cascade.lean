module
public import AlgorithmAnalysis.Sequences.Boundary
public import Mathlib.Data.List.Sort

/-! Fractional cascading for a path of catalogs with repetitions.
Links store counts strictly below a key, including at duplicate keys.
Only the first augmented array needs binary search. -/
@[expose] public section
namespace AlgorithmAnalysis.Cascade
abbrev Keys := List ℕ
def sorted (l : Keys) := l.Pairwise (· ≤ ·)
def rank (q : ℕ) (l : Keys) := (l.filter (· < q)).length

def sample : Keys → Keys
  | _::y::l => y::sample l
  | _ => []

theorem half (l : Keys) : (sample l).length = l.length/2 := by
  match l with
  | [] => rfl
  | [_] => simp [sample]
  | _::y::l => rw [sample,List.length_cons,half l]; simp only [List.length_cons]; omega

theorem gap (q : ℕ) (l : Keys) (h : sorted l) :
    2*rank q (sample l) ≤ rank q l ∧ rank q l ≤ 2*rank q (sample l)+1 := by
  match l with
  | [] => simp [sample,rank]
  | [x] => by_cases a : x<q <;> simp [rank,sample,a]
  | x::y::l =>
    obtain ⟨hx,hy,hl⟩ := (show (∀ a ∈ y::l, x ≤ a) ∧ (∀ a ∈ l, y ≤ a) ∧ sorted l by
      simpa only [sorted,List.pairwise_cons] using h)
    have v := hx y (by simp)
    have u := gap q l hl
    by_cases a : y<q
    · have b := v.trans_lt a
      simp [sample,rank,a,b] at *
      omega
    · have f (z : Keys) (p : ∀ a ∈ z, y ≤ a) : rank q z = 0 := by
        unfold rank
        simp [List.filter_eq_nil_iff]
        intro i hi
        have := p i hi
        omega
      have e := f l hy
      have c : rank q (sample l) = 0 := by omega
      unfold rank at e c
      by_cases b : x<q <;> simp [rank,sample,a,b,e,c]

theorem below (q : ℕ) (l : Keys) (h : sorted l) (i : ℕ) (hi : i < l.length) :
    i < rank q l ↔ l[i] < q := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨p,t⟩ := List.pairwise_cons.mp h
    by_cases b : x<q
    · cases i with
      | zero => simp [rank,b]
      | succ i =>
        have u := ih t i (by simpa using hi)
        simpa [rank,b] using u
    · have e : (x::xs).filter (fun y => decide (y < q)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have yy : x ≤ y := (List.mem_cons.mp hy).elim (by rintro rfl;exact le_rfl) (p y)
        simp; omega
      have z := List.getElem_mem hi
      have uu : x ≤ (x::xs)[i] := (List.mem_cons.mp z).elim (fun e => e.symm.le) (p _)
      simp [rank,e]
      omega

def merge (a b : Keys) := (a ++ sample b).mergeSort (fun x y => decide (x≤y))

theorem ordered (a b : Keys) : sorted (merge a b) := by
  have z := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x≤y))
    (by simp; omega) (by simp; omega) (a++sample b)
  simpa [sorted,merge] using z

theorem bound (q : ℕ) (l : Keys) : rank q l ≤ l.length := List.length_filter_le _ _

def anchor (l : Keys) (i : ℕ) (a : Keys) :=
  match l[i]? with
  | some x => rank x a
  | none => a.length

theorem bridge (q : ℕ) (l a : Keys) (h : sorted l) (sub : ∀ x ∈ a, x ∈ l) :
    anchor l (rank q l) a = rank q a := by
  have f (x : ℕ) (hx : x ∈ a) := List.mem_iff_getElem.mp (sub x hx)
  unfold anchor
  by_cases e : rank q l < l.length
  · rw [List.getElem?_eq_getElem e]
    change (a.filter (fun x => decide (x < l[rank q l]))).length = (a.filter (fun x => decide (x < q))).length
    apply congrArg List.length
    apply List.filter_congr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := f x hx
    have p := below q l h i hi
    have t := below q l h _ e
    have u : l[rank q l] ≥ q := by omega
    by_cases z : i < rank q l
    · have := p.mp z
      exact decide_eq_decide.mpr (by omega)
    · have v : l[rank q l] ≤ l[i] := by
        rcases (le_of_not_gt z).eq_or_lt with eq|lt
        · subst i; exact le_rfl
        · exact List.pairwise_iff_getElem.mp h _ _ _ _ lt
      exact decide_eq_decide.mpr (by omega)
  · rw [List.getElem?_eq_none (le_of_not_gt e)]
    have g : a.filter (fun x => decide (x < q)) = a := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := f x hx
      exact decide_eq_true ((below q l h i hi).mp (by omega))
    exact (congrArg List.length g).symm


structure Level where
  keys : Array ℕ
  links : Array (ℕ × ℕ)

def top : List Level → Array ℕ
  | [] => #[]
  | h::_ => h.keys

def level (a b : Keys) : Level :=
  let l := merge a b
  ⟨l.toArray, Array.ofFn fun i : Fin (l.length+1) =>
    (anchor l i a,2*anchor l i (sample b))⟩

def build : List Keys → List Level
  | [] => []
  | a::xs =>
    let t := build xs
    level a (top t).toList :: t

theorem top_sorted (xs : List Keys) : sorted (top (build xs)).toList := by
  cases xs with
  | nil => simp [sorted,top,build]
  | cons a xs => exact ordered _ _

def correct (b : Array ℕ) (q i : ℕ) :=
  if h : i < b.size then if b[i] < q then i+1 else i else i

theorem adjust (q : ℕ) (b : Array ℕ) (h : sorted b.toList) :
    correct b q (2*rank q (sample b.toList)) = rank q b.toList := by
  let i := 2*rank q (sample b.toList)
  have u : i ≤ rank q b.toList ∧ rank q b.toList ≤ i+1 := gap _ _ h
  have v := bound q b.toList
  rw [Array.length_toList] at v
  change correct b q i = _
  unfold correct
  split
  next lt =>
    have p := below q b.toList h i (by simpa)
    rw [Array.getElem_toList] at p
    split <;> omega
  next => omega

def link (h : Level) (i : ℕ) := h.links[i]?.getD (0,0)

theorem links (a b : Keys) (q : ℕ) :
    link (level a b) (rank q (merge a b)) = (rank q a,2*rank q (sample b)) := by
  have l := ordered a b
  have x := bridge q _ a l (fun x h => by simp [merge,h])
  have y := bridge q _ (sample b) l (fun x h => by simp [merge,h])
  have h : rank q (merge a b) < (merge a b).length+1 := Nat.lt_succ_of_le (bound _ _)
  simp [link,level,h,x,y]

def follow (q : ℕ) : List Level → ℕ → List ℕ
  | [],_ => []
  | h::s,i =>
    let z := link h i
    z.1 :: follow q s (correct (top s) q z.2)

theorem all_ranks (q : ℕ) (xs : List Keys) :
    follow q (build xs) (rank q (top (build xs)).toList) = xs.map (rank q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let s := build xs
    change (link (level a (top s).toList) (rank q (merge a (top s).toList))).1 ::
        follow q s (correct (top s) q
          (link (level a (top s).toList) (rank q (merge a (top s).toList))).2) = _
    rw [links]
    simp only [adjust q _ (top_sorted xs),s,ih,List.map_cons]

def start (q : ℕ) (a : Array ℕ) := Boundary.lower (⟨a,rfl⟩ : Vector ℕ a.size) q

theorem binary (q : ℕ) (a : Array ℕ) (h : sorted a.toList) :
    (start q a).value = rank q a.toList ∧
    (start q a).cost ≤ Nat.clog 2 (a.size+1) := by
  let v : Vector ℕ a.size := ⟨a,rfl⟩
  have m : Monotone v.get := by
    intro i j e
    rcases e.eq_or_lt with rfl|lt
    · exact le_rfl
    · have r := List.pairwise_iff_getElem.mp h i.val j.val (by simp) (by simp) lt
      simpa [v,Vector.get] using r
  obtain ⟨cost,b,cut⟩ := Boundary.lower_spec v m q
  change (Boundary.lower v q).value = _ ∧ _
  refine ⟨?_,cost⟩
  have p (i : ℕ) (h' : i < a.size) :
      i < (Boundary.lower v q).value ↔ i < rank q a.toList := by
    rw [below q _ h _ (by simpa)]
    simpa [v,Vector.get] using cut ⟨i,h'⟩
  have u := bound q a.toList
  rw [Array.length_toList] at u
  rcases lt_trichotomy (Boundary.lower v q).value (rank q a.toList) with z|z|z
  · have := p _ (z.trans_le u); omega
  · exact z
  · have := p _ (z.trans_le b); omega


def entries (xs : List Keys) := (xs.map List.length).sum
def slots (s : List Level) := (s.map fun l => l.keys.size).sum
def words (s : List Level) := (s.map fun l => l.keys.size + 2*l.links.size).sum

theorem space (xs : List Keys) :
    let s := build xs
    s.length = xs.length ∧ (top s).size ≤ entries xs ∧
    slots s + (top s).size ≤ 2*entries xs ∧
    words s = 3*slots s + 2*xs.length := by
  induction xs with
  | nil => simp [build,slots,top,entries,words]
  | cons a xs ih =>
    let s := build xs
    let h := level a (top s).toList
    have sz : h.keys.size = a.length+(top s).size/2 := by simp [h,level,merge,half]
    have ln : h.links.size = h.keys.size+1 := by simp [h,level]
    have e : entries (a::xs) = a.length + entries xs := rfl
    have w : words (h::s) = h.keys.size + 2*h.links.size + words s := rfl
    have v : slots (h::s) = h.keys.size + slots s := rfl
    have z : build (a::xs) = h::s := rfl
    dsimp only at *
    rw [z,List.length_cons,List.length_cons,top,e,w,v]
    unfold s at *
    omega

theorem storage (xs : List Keys) (nonempty : ∀ l ∈ xs, l ≠ []) :
    words (build xs) ≤ 8*entries xs := by
  have n : xs.length ≤ entries xs := by
    induction xs with
    | nil => exact le_rfl
    | cons a xs ih =>
      have u := ih (fun l h => nonempty _ (by simp [h]))
      have v := List.length_pos_of_ne_nil (nonempty a (by simp))
      change xs.length + 1 ≤ a.length + entries xs
      omega
  have h := space xs
  dsimp only at h
  omega

def query (q : ℕ) (s : List Level) : Measured Boundary.Probe (List ℕ) :=
  let p := start q (top s)
  ⟨follow q s p.value,p.cost+(s.length-1)⟩

theorem search (q : ℕ) (xs : List Keys) :
    (query q (build xs)).value = xs.map (rank q) ∧
      (query q (build xs)).cost ≤ Nat.clog 2 (entries xs+1)+(xs.length-1) := by
  obtain ⟨m,u,_,_⟩ := space xs
  obtain ⟨h,c⟩ := binary q _ (top_sorted xs)
  dsimp only [query]
  rw [h,all_ranks,m]
  exact ⟨rfl,Nat.add_le_add_right (c.trans
    (Nat.clog_mono_right 2 (Nat.succ_le_succ u))) _⟩

end AlgorithmAnalysis.Cascade
