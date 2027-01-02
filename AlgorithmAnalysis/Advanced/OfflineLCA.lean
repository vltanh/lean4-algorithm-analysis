module
public import AlgorithmAnalysis.Advanced.Preorder

/-!
# Tarjan's offline common ancestors with path compression

Reverse preorder is a postorder. Just before finishing vertex `x`, each
finished subtree belongs to its first unfinished ancestor. Group each
query under its endpoint with earlier preorder time. Looking up the other
endpoint gives the common ancestor before the group of `x` is linked to
its parent.
-/
@[expose] public section
namespace AlgorithmAnalysis.OfflineLCA
open Lifting Measured
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z : Fin n} {a : Times n}

abbrev Links (n : ℕ) := Vector (Fin n) n
def get (f : Links n) (x : Fin n) : Fin n := f[x.val]
def set (f : Links n) (x y : Fin n) := f.set x.val y

theorem get_set (f : Links n) (x y z : Fin n) :
    get (set f x y) z = if x = z then y else get f z := by
  simp [get,set,Vector.getElem_set,Fin.val_inj]

/-- Every link goes upward, fixes the unfinished vertices and skips
only finished vertices. -/
def Valid (p : Row n) (a : Times n) (k : ℕ) (f : Links n) :=
  ∀ y, ancestor p y (get f y) ∧ (get f y = y ↔ a.enter y ≤ k) ∧
    ∀ w, ancestor p y w → a.enter w ≤ k → ancestor p (get f y) w

def First (p : Row n) (a : Times n) (k : ℕ) (y z : Fin n) :=
  ancestor p y z ∧ a.enter z ≤ k ∧
    ∀ w, ancestor p y w → a.enter w ≤ k → ancestor p z w

variable {k : ℕ} {f : Links n}

theorem Valid.compress (v : Valid p a k f) (fst : First p a k y z)
    (closed : k < a.enter y) : Valid p a k (set f y z) := by
  intro u
  rw [get_set]
  split
  · subst u
    have := fst.2.1
    exact ⟨fst.1,⟨by rintro rfl; omega,by omega⟩,fst.2.2⟩
  · exact v _

theorem Valid.link (v : Valid p a (k+1) f) (h : Rooted p d r) (t : Tour p a)
    (whenX : a.enter x = k+1) (zero : a.enter r = 0) :
    Valid p a k (set f x (p x)) := by
  have nr : x ≠ r := by rintro rfl; omega
  intro u
  rw [get_set]
  split
  · subst u
    have np : p x ≠ x := by
      intro e
      have := congrArg d e
      rw [h.step] at this
      have := (h.zero _).not.mpr nr
      omega
    refine ⟨⟨1,rfl⟩,by simp [np,whenX],fun w aw ew => ?_⟩
    exact (h.parent_iff.mpr ⟨aw,by rintro rfl; omega⟩).2
  · rename_i ne
    have tne : a.enter x ≠ a.enter u := fun eq => ne (t.inj h eq)
    obtain ⟨up,b,fwd⟩ := v u
    exact ⟨up,by rw [b]; omega,fun w aw ew => fwd w aw (by omega)⟩

inductive Work | read | compress | link

def find : ℕ → Links n → Fin n → Measured Work (Fin n × Links n)
  | 0,f,y => .pure (y,f)
  | fuel+1,f,y =>
    (tick Work (get f y)).bind fun z =>
      if z = y then .pure (y,f) else
        (find fuel f z).bind fun u => tick Work (u.1,set u.2 y u.1)

theorem find_spec (h : Rooted p d r) (v : Valid p a k f) (fuel : ℕ) (enough : d y < fuel) :
    let q := find fuel f y
    First p a k y q.value.1 ∧ Valid p a k q.value.2 ∧
      q.cost + 2*d q.value.1 ≤ 2*d y + 1 := by
  induction fuel generalizing y with
  | zero => omega
  | succ i ih =>
    obtain ⟨up,b,fwd⟩ := v y
    simp only [find,Measured.bind,tick]
    by_cases g : get f y = y <;> simp only [g,↓reduceIte]
    · exact ⟨⟨⟨0,rfl⟩,b.mp g,fun _ u _ => u⟩,v,by simp [Measured.pure,Nat.add_comm]⟩
    · have strict : d (get f y) < d y := by
        obtain ⟨le,e⟩ := h.ancestor_depth up
        by_contra hn
        rw [Nat.sub_eq_zero_of_le (by omega),Function.iterate_zero_apply] at e
        exact g e.symm
      obtain ⟨z,v',c⟩ := ih (y:=get f y) (by omega)
      have fst : First p a k y (find i f (get f y)).value.1 :=
        ⟨up.trans z.1,z.2.1,fun w aw ew => z.2.2 w (fwd w aw ew) ew⟩
      exact ⟨fst,v'.compress fst (Nat.lt_of_not_ge (mt b.mpr g)),by omega⟩

theorem First.lowest (e : First p a k y z) (t : Tour p a)
    (u : a.enter x = k) (v : k ≤ a.enter y) : Lowest p x y z := by
  subst k
  exact ⟨t.between e.1 e.2.1 v,e.1,fun w xw yw => e.2.2 w yw (t.monotone xw)⟩

def ask : List (Fin n) → Links n → Measured Work (List (Fin n) × Links n)
  | [],f => .pure ([],f)
  | y::ys,f => (find n f y).bind fun v => (ask ys v.2).map fun z => (v.1::z.1,z.2)

def queries (p : Row n) (x : Fin n) (ys zs : List (Fin n)) :=
  List.Forall₂ (Lowest p x) ys zs

theorem ask_spec (h : Rooted p d r) (t : Tour p a) (v : Valid p a (a.enter x) f)
    (ys : List (Fin n)) (orient : ∀ y ∈ ys, a.enter x ≤ a.enter y) :
    let q := ask ys f
    queries p x ys q.value.1 ∧ Valid p a (a.enter x) q.value.2 ∧
      q.cost ≤ (ys.map fun y => 2*d y + 1).sum := by
  induction ys generalizing f with
  | nil => exact ⟨.nil,v,le_rfl⟩
  | cons y ys ih =>
    obtain ⟨fst,w,c⟩ := find_spec h v n (h.depth_lt y)
    obtain ⟨o,u,b⟩ := ih w (fun _ m => orient _ (List.mem_cons_of_mem _ m))
    simp only [ask,Measured.map,Measured.bind,List.map_cons,List.sum_cons]
    exact ⟨.cons (fst.lowest t rfl (orient y List.mem_cons_self)) o,u,by omega⟩

abbrev Buckets (n : ℕ) := Fin n → List (Fin n)
abbrev Report (n : ℕ) := List (Fin n × List (Fin n))

def run (p : Row n) (order : ℕ → Fin n) (q : Buckets n) :
    ℕ → Links n → Measured Work (Report n)
  | 0,f =>
    let x := order 0
    (ask (q x) f).map fun z => [(x,z.1)]
  | k+1,f =>
    let x := order (k+1)
    (ask (q x) f).bind fun z =>
    (tick Work (set z.2 x (p x))).bind fun u =>
    (run p order q k u).map fun out => (x,z.1)::out

def budget (d : Fin n → ℕ) (q : Buckets n) (x : Fin n) :=
  ((q x).map fun y => 2*d y + 1).sum

theorem run_spec (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ i < n, a.enter (order i) = i) (q : Buckets n)
    (orient : ∀ x, ∀ y ∈ q x, a.enter x ≤ a.enter y)
    (v : Valid p a k f) (kn : k < n) :
    let z := run p order q k f
    z.value.map Prod.fst = ((List.range (k+1)).reverse.map order) ∧
    (∀ x ys, (x,ys) ∈ z.value → queries p x (q x) ys) ∧
    z.cost ≤ k + (((List.range (k+1)).map order).map (budget d q)).sum := by
  have zero : a.enter r = 0 := by
    have := t.monotone (root_ancestor h (order 0))
    rw [inv _ (by omega)] at this
    omega
  induction k generalizing f with
  | zero =>
    have vf : Valid p a (a.enter (order 0)) f := by rw [inv _ kn]; exact v
    obtain ⟨o,_,b⟩ := ask_spec h t vf _ (orient (order 0))
    refine ⟨rfl,?_,?_⟩
    · intro x ys m
      simp only [run,Measured.map,List.mem_singleton,Prod.mk.injEq] at m
      obtain ⟨rfl,rfl⟩ := m
      exact o
    · simpa [run,Measured.map,budget] using b
  | succ k ih =>
    have vf : Valid p a (a.enter (order (k+1))) f := by rw [inv _ kn]; exact v
    obtain ⟨o,w,b⟩ := ask_spec h t vf _ (orient (order (k+1)))
    rw [inv _ kn] at w
    obtain ⟨eq,z,c⟩ := ih (w.link h t (inv _ kn) zero) (by omega)
    simp only [run,Measured.map,Measured.bind,tick,List.map_cons,eq,List.mem_cons,
      Prod.mk.injEq,List.range_succ (n:=k+1),List.reverse_append,List.reverse_singleton,
      List.cons_append,List.nil_append,List.map_append,List.sum_append,List.map_nil,
      List.sum_cons,List.sum_nil]
    refine ⟨trivial,?_,?_⟩
    · rintro x ys (⟨rfl,rfl⟩|m)
      · exact o
      · exact z _ _ m
    · unfold budget at *
      omega

def solve (p : Row n) (order : ℕ → Fin n) (q : Buckets n) :=
  run p order q (n-1) (Vector.ofFn id)

private theorem init (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ i < n, a.enter (order i) = i) :
    0 < n ∧ Valid p a (n-1) (Vector.ofFn id) ∧
    ((List.range n).map order).Perm (List.finRange n) := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by have := r.isLt; omega)
  have v : Valid p a (n-1) (Vector.ofFn id) := by
    intro y
    have := t.lt y
    simp only [get,Vector.getElem_ofFn,Fin.eta,id_eq]
    exact ⟨⟨0,rfl⟩,⟨fun _ => by omega,fun _ => trivial⟩,fun _ u _ => u⟩
  have perm : ((List.range n).map order).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.map_on ?_) (List.nodup_finRange _)).mpr
    · intro x
      refine iff_of_true ?_ (List.mem_finRange _)
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (t.lt x),t.inj h (inv _ (t.lt x))⟩
    · intro i hi j hj eq
      exact (inv i (List.mem_range.mp hi)).symm.trans
        ((congrArg _ eq).trans (inv j (List.mem_range.mp hj)))
  exact ⟨pos,v,perm⟩

theorem solve_spec (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ i < n, a.enter (order i) = i) (q : Buckets n)
    (orient : ∀ x, ∀ y ∈ q x, a.enter x ≤ a.enter y) :
    let z := solve p order q
    (z.value.map Prod.fst).Perm (List.finRange n) ∧
    (∀ x ys, (x,ys) ∈ z.value → queries p x (q x) ys) ∧
    z.cost ≤ n-1 + ((List.finRange n).map (budget d q)).sum := by
  obtain ⟨pos,v,perm⟩ := init h t order inv
  obtain ⟨eq,o,c⟩ := run_spec h t order inv q orient v (by omega)
  rw [Nat.sub_add_cancel pos,List.map_reverse] at eq
  rw [Nat.sub_add_cancel pos,(perm.map (budget d q)).sum_eq] at c
  unfold solve
  exact ⟨eq ▸ (List.reverse_perm _).trans perm,o,c⟩

/-- Each compressed link receives credit from the binary logarithm of
its length in the original tree. -/
def potential (d : Fin n → ℕ) (f : Links n) :=
  ∑ x, 2 * Nat.log 2 (d x - d (get f x))

open Finset Fenwick

private theorem potential_set (d : Fin n → ℕ) (f : Links n) (x y : Fin n) :
    potential d (set f x y) + 2 * Nat.log 2 (d x - d (get f x)) =
    potential d f + 2 * Nat.log 2 (d x - d y) := by
  unfold potential
  rw [← sum_erase_add univ _ (mem_univ x),← sum_erase_add univ
    (fun z => 2 * Nat.log 2 (d z - d (get f z))) (mem_univ x),get_set,ite_eq_left rfl]
  have eq : (∑ z ∈ univ.erase x, 2 * Nat.log 2 (d z - d (get (set f x y) z))) =
      (∑ z ∈ univ.erase x, 2 * Nat.log 2 (d z - d (get f z))) :=
    sum_congr rfl (fun z hz => by rw [get_set,ite_eq_right (mem_erase.mp hz).1.symm])
  rw [eq]
  omega

private theorem doubles {u v : ℕ} (hu : 0 < u) :
    Nat.log 2 u + bits v + 1 ≤ Nat.log 2 (u+v) + bits (u+v) := by
  by_cases hv : v = 0
  · subst v
    simp [bits,hu.ne']
  have pos : u+v ≠ 0 := by omega
  simp only [bits,ite_eq_right hv,ite_eq_right pos]
  rcases le_total u v with e|e
  · have a := Nat.log_mono_right (b:=2) e
    have b := Nat.log_mono_right (b:=2) (show u*2 ≤ u+v by omega)
    have c := Nat.log_mono_right (b:=2) (show v ≤ u+v by omega)
    rw [Nat.log_mul_base (by decide) hu.ne'] at b
    omega
  · have b := Nat.log_mono_right (b:=2) (show v*2 ≤ u+v by omega)
    have c := Nat.log_mono_right (b:=2) (show u ≤ u+v by omega)
    rw [Nat.log_mul_base (by decide) hv] at b
    omega

/-- At each hop either the compressed link doubles in length or the
remaining distance is at most half the current one. A find charges one
read at the representative and a read and a write for every link. -/
theorem find_amortized (h : Rooted p d r) (v : Valid p a k f) (fuel : ℕ)
    (enough : d y < fuel) :
    let q := find fuel f y
    (∀ t, d y < d t → get q.value.2 t = get f t) ∧
      q.cost + potential d f ≤ potential d q.value.2 + 2*bits (d y - d q.value.1) + 1 := by
  induction fuel generalizing y with
  | zero => omega
  | succ i ih =>
    simp only [find,Measured.bind,tick]
    by_cases g : get f y = y <;> simp only [g,↓reduceIte]
    · exact ⟨fun _ _ => rfl,by simp [Measured.pure,Nat.add_comm]⟩
    · have strict : d (get f y) < d y := by
        obtain ⟨le,e⟩ := h.ancestor_depth (v y).1
        by_contra hn
        rw [Nat.sub_eq_zero_of_le (by omega),Function.iterate_zero_apply] at e
        exact g e.symm
      obtain ⟨safe,step⟩ := ih (y:=get f y) (by omega)
      have up := (find_spec h v i (y:=get f y) (by omega)).1.1
      generalize find i f (get f y) = z at *
      refine ⟨fun t ht => ?_,?_⟩
      · rw [get_set,ite_eq_right (show y ≠ t by rintro rfl; omega),safe _ (by omega)]
      · have le := (h.ancestor_depth up).1
        have change := potential_set d z.value.2 y z.value.1
        rw [safe _ strict] at change
        have gain := doubles (v:=d (get f y)-d z.value.1)
          (show 0 < d y - d (get f y) by omega)
        rw [show d y - d (get f y) + (d (get f y) - d z.value.1) =
          d y - d z.value.1 by omega] at gain
        omega

private theorem ask_charge (h : Rooted p d r) (v : Valid p a (a.enter x) f)
    (ys : List (Fin n)) (orient : ∀ y ∈ ys, a.enter x ≤ a.enter y) :
    let q := ask ys f
    q.cost + potential d f ≤ potential d q.value.2 + ys.length * (2*bits n+1) := by
  induction ys generalizing f with
  | nil => simp [ask,Measured.pure]
  | cons y ys ih =>
    obtain ⟨_,w,_⟩ := find_spec h v n (h.depth_lt y)
    have c := (find_amortized h v n (h.depth_lt y)).2
    have b := ih w (fun _ v => orient _ (List.mem_cons_of_mem _ v))
    have le : bits (d y - d (find n f y).value.1) ≤ bits n := by
      have := Nat.log_mono_right (b:=2) ((Nat.sub_le (d y) (d (find n f y).value.1)).trans
        (h.depth_lt y).le)
      have := y.isLt
      unfold bits
      split_ifs <;> omega
    simp only [ask,Measured.map,Measured.bind,List.length_cons,Nat.succ_mul ys.length]
    omega

private theorem capacity (h : Rooted p d r) (f : Links n) :
    potential d f ≤ n * (2 * Nat.log 2 n) := by
  have b := sum_le_sum (s:=univ) (fun x _ => Nat.mul_le_mul_left 2
    (Nat.log_mono_right (b:=2) ((Nat.sub_le (d x) (d (get f x))).trans (h.depth_lt x).le)))
  simpa [potential,sum_const] using b

private theorem run_charge (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ i < n, a.enter (order i) = i) (q : Buckets n)
    (orient : ∀ x, ∀ y ∈ q x, a.enter x ≤ a.enter y)
    (v : Valid p a k f) (kn : k < n) :
    (run p order q k f).cost + potential d f ≤
      n * (2 * Nat.log 2 n) + k +
      (((List.range (k+1)).map order).map fun x => (q x).length).sum * (2*bits n+1) := by
  have zero : a.enter r = 0 := by
    have := t.monotone (root_ancestor h (order 0))
    rw [inv _ (by omega)] at this
    omega
  induction k generalizing f with
  | zero =>
    have vf : Valid p a (a.enter (order 0)) f := by rw [inv _ kn]; exact v
    have charge := ask_charge h vf _ (orient (order 0))
    have cap := capacity h (ask (q (order 0)) f).value.2
    simp only [run,Measured.map,List.range_succ,List.range_zero,List.nil_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  | succ k ih =>
    let x := order (k+1)
    have vf : Valid p a (a.enter x) f := by rw [show a.enter x = _ from inv _ kn]; exact v
    have charge := ask_charge h vf _ (orient x)
    obtain ⟨_,w,_⟩ := ask_spec h t vf _ (orient x)
    rw [show a.enter x = _ from inv _ kn] at w
    have b := ih (w.link h t (inv _ kn) zero) (by omega)
    have count := potential_set d (ask (q x) f).value.2 x (p x)
    have dist : d x - d (p x) = 1 := by
      have ne : x ≠ r := by
        have := show a.enter x = k+1 from inv _ kn
        rintro rfl; omega
      have := (h.zero x).not.mpr ne
      rw [h.step]; omega
    rw [dist,Nat.log_one_right,(w x).2.1.mpr (inv _ kn).le,Nat.sub_self, Nat.log_zero_right] at count
    simp only [run,Measured.map,Measured.bind,tick,List.range_succ (n:=k+1),
      List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,Nat.add_mul]
    dsimp [x] at *
    omega

theorem amortized (h : Rooted p d r) (t : Tour p a) (order : ℕ → Fin n)
    (inv : ∀ i < n, a.enter (order i) = i) (q : Buckets n)
    (orient : ∀ x, ∀ y ∈ q x, a.enter x ≤ a.enter y) :
    (solve p order q).cost ≤ n * (2 * Nat.log 2 n) + (n-1) +
      ((List.finRange n).map fun x => (q x).length).sum * (2*bits n+1) := by
  obtain ⟨pos,v,perm⟩ := init h t order inv
  have c := run_charge h t order inv q orient v (by omega)
  rw [Nat.sub_add_cancel pos,(perm.map (fun x => (q x).length)).sum_eq] at c
  exact (Nat.le_add_right _ _).trans c

end AlgorithmAnalysis.OfflineLCA
