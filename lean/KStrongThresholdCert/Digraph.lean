/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Core definitions for finite loopless digraphs, orientations, k-strong connectivity,
digon graphs, reversal duality, and elementary finite-counting primitives.
-/

namespace KStrongThresholdCert

/-- A finite loopless digraph on `n` vertices `Fin n`. -/
structure Digraph (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, arc v v = false

/-- A finite simple undirected graph on `n` vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Count of vertices `i : Fin n` satisfying a boolean predicate `p`. -/
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

/-- Sum of a `Nat`-valued function over `List α`. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

/-- Sum of an `Int`-valued function over `List α`. -/
def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumListInt xs f

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  sumList (List.finRange n) f

/-- Sum of an `Int`-valued function over `Fin n`. -/
def sumFinInt (n : Nat) (f : Fin n → Int) : Int :=
  sumListInt (List.finRange n) f

/-- Out-degree of vertex `v` in `D`. -/
def outDeg {n : Nat} (D : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => D.arc v w)

/-- In-degree of vertex `v` in `D`. -/
def inDeg {n : Nat} (D : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => D.arc w v)

/-- Minimum semi-degree condition `δ⁰(D) ≥ d`. -/
def HasMinSemiDeg {n : Nat} (D : Digraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, d ≤ outDeg D v ∧ d ≤ inDeg D v

/-- A digraph is oriented if it has no digons (pairs of opposite arcs). -/
def IsOriented {n : Nat} (T : Digraph n) : Prop :=
  ∀ u v : Fin n, ¬ (T.arc u v = true ∧ T.arc v u = true)

/-- `T` is an orientation of `D`: `T` is oriented, a spanning subdigraph of `D`,
    retains every single arc of `D`, and retains at least one arc of every digon of `D`. -/
def IsOrientation {n : Nat} (T D : Digraph n) : Prop :=
  IsOriented T ∧
  (∀ u v : Fin n, T.arc u v = true → D.arc u v = true) ∧
  (∀ u v : Fin n, D.arc u v = true → D.arc v u = false → T.arc u v = true) ∧
  (∀ u v : Fin n, D.arc u v = true → D.arc v u = true → T.arc u v = true ∨ T.arc v u = true)

/-- Directed reachability from `u` to `w` in `D - S`, where `S` is the deleted vertex set. -/
inductive ReachAvoiding {n : Nat} (D : Digraph n) (S : Fin n → Bool) : Fin n → Fin n → Prop
  | refl {u : Fin n} (hu : S u = false) : ReachAvoiding D S u u
  | step {u v w : Fin n} (hu : S u = false) (huv : D.arc u v = true)
      (hvw : ReachAvoiding D S v w) : ReachAvoiding D S u w

/-- A digraph on `n` vertices is `k`-strong if `n ≥ k + 1` and `D - S` is strongly connected
    for every deleted set `S` of size `< k`. -/
def IsKStrong {n : Nat} (D : Digraph n) (k : Nat) : Prop :=
  k + 1 ≤ n ∧
  ∀ (S : Fin n → Bool), countFin S < k →
    ∀ u v : Fin n, S u = false → S v = false → ReachAvoiding D S u v

/-- Reversed digraph `D^rev` obtained by flipping every arc. -/
def revDigraph {n : Nat} (D : Digraph n) : Digraph n where
  arc u v := D.arc v u
  loopless v := D.loopless v

/-- Undirected digon graph `G_D` of a digraph `D`. -/
def digonGraph {n : Nat} (D : Digraph n) : SimpleGraph n where
  adj u v := D.arc u v && D.arc v u
  loopless v := by simp [D.loopless v]
  symm u v := by simp [Bool.and_comm]

/-- Undirected degree of `v` in a simple graph `G`. -/
def gDeg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  countFin (fun w => G.adj v w)

/-- Number of directed arcs from `A` to `B` in `D`. -/
def arcsBetween {n : Nat} (D : Digraph n) (A B : Fin n → Bool) : Nat :=
  sumFin n (fun u => if A u then countFin (fun v => B v && D.arc u v) else 0)

/-- Number of ordered adjacent pairs `(u, v)` with `u ∈ A, v ∈ B` in simple graph `G`. -/
def edgesBetweenG {n : Nat} (G : SimpleGraph n) (A B : Fin n → Bool) : Nat :=
  sumFin n (fun u => if A u then countFin (fun v => B v && G.adj u v) else 0)

/-- Number of unordered edges inside `A` in simple graph `G` (i.e. `u < v` with `u, v ∈ A`, `adj u v`). -/
def internalEdgesG {n : Nat} (G : SimpleGraph n) (A : Fin n → Bool) : Nat :=
  sumFin n (fun u => if A u then countFin (fun v => decide (u.val < v.val) && A v && G.adj u v) else 0)

/-- Canonical list of unordered edges `(u, v)` with `u.val < v.val` in a simple graph `G`. -/
def edgeListG {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).filter
    fun e => decide (e.1.val < e.2.val) && G.adj e.1 e.2

/-! ### Elementary `sumList` / `sumFin` / `countFin` lemmas -/

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumList, ih]; omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    simp [sumList, ih, Nat.succ_mul]
    omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList, ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList, ih, Nat.add_mul]

theorem sumList_mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumList]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList l1 (fun a => sumList l2 (fun b => f a b)) =
    sumList l2 (fun b => sumList l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumList]
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 =>
      change 0 = 0 + sumList t2 (fun _ => 0)
      rw [← ih2]
  | cons a t1 ih1 =>
    simp only [sumList, ih1, sumList_add]

theorem sumList_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    sumList l (fun x => if p x then 1 else 0) = l.countP p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [sumList, hp, ih] <;> omega

theorem sumList_single {α : Type} [DecidableEq α] (l : List α) (a : α) (f : α → Nat)
    (hnd : l.Nodup) (hmem : a ∈ l) :
    sumList l (fun x => if x = a then f x else 0) = f a := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmt
    · have hzero : sumList t (fun x => if x = a then f x else 0) = 0 := by
        have := sumList_congr t (fun x => if x = a then f x else 0) (fun _ => 0) (by
          intro x hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
          simp [hne])
        rw [this, sumList_const]
        simp
      simp [sumList, hzero]
    · have hne : b ≠ a := fun h => hnd.1 (h ▸ hmt)
      simp [sumList, hne, ih hnd.2 hmt]

theorem sumList_le_of_mem {α : Type} (l : List α) (f : α → Nat) (a : α) (hmem : a ∈ l) :
    f a ≤ sumList l f := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rcases List.mem_cons.mp hmem with rfl | hmt
    · simp only [sumList]; omega
    · simp only [sumList]; have := ih hmt; omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun x => f x + g x) = sumFin n f + sumFin n g :=
  sumList_add _ f g

theorem sumFin_const (n c : Nat) :
    sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  rw [sumList_const, List.length_finRange]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun x => c * f x) = c * sumFin n f :=
  sumList_mul_left _ c f

theorem sumFin_mul_right {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun x => f x * c) = sumFin n f * c :=
  sumList_mul_right _ c f

theorem sumFin_mono {n : Nat} (f g : Fin n → Nat) (h : ∀ x, f x ≤ g x) :
    sumFin n f ≤ sumFin n g :=
  sumList_mono _ f g (fun x _ => h x)

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ x, f x = g x) :
    sumFin n f = sumFin n g :=
  sumList_congr _ f g (fun x _ => h x)

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin n (fun a => sumFin m (fun b => f a b)) =
    sumFin m (fun b => sumFin n (fun a => f a b)) :=
  sumList_comm _ _ f

theorem sumFin_eq_countFin {n : Nat} (p : Fin n → Bool) :
    sumFin n (fun x => if p x then 1 else 0) = countFin p :=
  sumList_eq_countP _ p

theorem sumFin_le_of_elem {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    f a ≤ sumFin n f :=
  sumList_le_of_mem _ f a (List.mem_finRange a)

theorem sumFin_single {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin n (fun x => if x = a then f x else 0) = f a :=
  sumList_single (List.finRange n) a f (List.nodup_finRange n) (List.mem_finRange a)

theorem sumFin_split_bool {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    sumFin n f = sumFin n (fun x => if p x then f x else 0) +
                 sumFin n (fun x => if !p x then f x else 0) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  cases p x <;> simp

theorem exists_lt_of_sumFin_lt {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) (c : Nat)
    (hlt : sumFin n (fun x => if p x then f x else 0) < countFin p * c) :
    ∃ x : Fin n, p x = true ∧ f x < c := by
  have hnot : ¬ (∀ x : Fin n, p x = true → c ≤ f x) := by
    intro hall
    have hge : sumFin n (fun x => if p x then c else 0) ≤
               sumFin n (fun x => if p x then f x else 0) := by
      apply sumFin_mono
      intro x
      cases hx : p x
      · simp
      · simp [hall x hx]
    have hval : sumFin n (fun x => if p x then c else 0) = countFin p * c := by
      have : sumFin n (fun x => if p x then c else 0) =
             sumFin n (fun x => (if p x then 1 else 0) * c) := by
        apply sumFin_congr; intro x; cases p x <;> simp
      rw [this, sumFin_mul_right, sumFin_eq_countFin]
    omega
  -- Classical extraction from negation of universal
  have hex : ∃ x : Fin n, ¬ (p x = true → c ≤ f x) := by
    exact Classical.byContradiction fun h => hnot (fun x hx =>
      Classical.byContradiction fun hlt' => h ⟨x, fun himp => hlt' (himp hx)⟩)
  obtain ⟨x, hx⟩ := hex
  have hpx : p x = true := Classical.byContradiction fun h => hx (fun hp => False.elim (h hp))
  have hfx : f x < c := by
    have : ¬ (c ≤ f x) := fun h => hx (fun _ => h)
    omega
  exact ⟨x, hpx, hfx⟩

theorem exists_mem_of_countFin_pos {n : Nat} (p : Fin n → Bool) (h : 0 < countFin p) :
    ∃ x : Fin n, p x = true := by
  unfold countFin at h
  rw [List.countP_pos_iff] at h
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, hx⟩

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumListInt, ih]; omega

theorem sumListInt_neg {α : Type} (l : List α) (f : α → Int) :
    sumListInt l (fun x => -f x) = -sumListInt l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumListInt, ih]; omega

theorem sumListInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x - g x) = sumListInt l f - sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumListInt, ih]; omega

theorem sumListInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumListInt]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumListInt_zero {α : Type} (l : List α) :
    sumListInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumListInt, ih]

theorem sumListInt_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumListInt l1 (fun a => sumListInt l2 (fun b => f a b)) =
    sumListInt l2 (fun b => sumListInt l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumListInt]
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 =>
      change (0 : Int) = 0 + sumListInt t2 (fun _ => 0)
      rw [← ih2]
      rfl
  | cons a t1 ih1 =>
    simp only [sumListInt, ih1, sumListInt_add]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun x => f x + g x) = sumFinInt n f + sumFinInt n g :=
  sumListInt_add _ f g

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun x => f x - g x) = sumFinInt n f - sumFinInt n g :=
  sumListInt_sub _ f g

theorem sumFinInt_neg {n : Nat} (f : Fin n → Int) :
    sumFinInt n (fun x => -f x) = -sumFinInt n f :=
  sumListInt_neg _ f

theorem sumFinInt_congr {n : Nat} (f g : Fin n → Int) (h : ∀ x, f x = g x) :
    sumFinInt n f = sumFinInt n g :=
  sumListInt_congr _ f g (fun x _ => h x)

theorem sumFinInt_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFinInt n (fun a => sumFinInt m (fun b => f a b)) =
    sumFinInt m (fun b => sumFinInt n (fun a => f a b)) :=
  sumListInt_comm _ _ f

theorem sumFinInt_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFinInt n (fun x => (f x : Int)) = (sumFin n f : Int) := by
  unfold sumFinInt sumFin
  induction (List.finRange n) with
  | nil => rfl
  | cons a t ih => simp [sumListInt, sumList, ih]

theorem countP_add_compl {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

theorem countFin_add_compl {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun x => !p x) = n := by
  unfold countFin
  rw [countP_add_compl, List.length_finRange]

theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  have := countFin_add_compl p; omega

theorem countP_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq : q a = true := h a List.mem_cons_self hp
      simp [hp, hq]
      omega

theorem countFin_mono {n : Nat} (p q : Fin n → Bool)
    (h : ∀ x : Fin n, p x = true → q x = true) :
    countFin p ≤ countFin q :=
  countP_mono _ p q (fun x _ => h x)

theorem countFin_congr {n : Nat} (p q : Fin n → Bool)
    (h : ∀ x : Fin n, p x = q x) :
    countFin p = countFin q :=
  List.countP_congr (fun x _ => by rw [h x])

theorem countP_disjoint_add {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    l.countP p + l.countP q = l.countP (fun x => p x || q x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · exfalso; exact hdisj a List.mem_cons_self ⟨hp, hq⟩

theorem countFin_disjoint_add {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ x : Fin n, ¬ (p x = true ∧ q x = true)) :
    countFin p + countFin q = countFin (fun x => p x || q x) :=
  countP_disjoint_add _ p q (fun x _ => hdisj x)

theorem countP_union_add_inter {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
    l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countFin_union_add_inter {n : Nat} (p q : Fin n → Bool) :
    countFin (fun x => p x || q x) + countFin (fun x => p x && q x) =
    countFin p + countFin q :=
  countP_union_add_inter _ p q

theorem countFin_and_add_and_not {n : Nat} (p q : Fin n → Bool) :
    countFin (fun x => p x && q x) + countFin (fun x => p x && !q x) = countFin p := by
  rw [countFin_disjoint_add]
  · apply countFin_congr; intro x; cases p x <;> cases q x <;> rfl
  · intro x h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1.2] at h; exact Bool.noConfusion h.2.2

theorem countP_erase_single {α : Type} [DecidableEq α] (l : List α) (p : α → Bool) (a : α)
    (hnd : l.Nodup) (hmem : a ∈ l) (hpa : p a = true) :
    l.countP (fun x => p x && decide (x ≠ a)) + 1 = l.countP p := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmemt
    · have hrest : t.countP (fun x => p x && decide (x ≠ a)) = t.countP p := by
        apply List.countP_congr
        intro x hxt
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        simp [hne]
      rw [List.countP_cons, List.countP_cons]
      simp [hpa]
      exact hrest
    · have hne : b ≠ a := fun h => hnd.1 (h ▸ hmemt)
      have iht := ih hnd.2 hmemt
      cases hpb : p b <;> simp [hpb, hne] <;> omega

theorem countFin_erase_single {n : Nat} (p : Fin n → Bool) (a : Fin n) (hpa : p a = true) :
    countFin (fun x => p x && decide (x ≠ a)) + 1 = countFin p :=
  countP_erase_single (List.finRange n) p a (List.nodup_finRange n) (List.mem_finRange a) hpa

theorem countFin_insert_single {n : Nat} (p : Fin n → Bool) (a : Fin n) (hpa : p a = false) :
    countFin (fun x => p x || decide (x = a)) = countFin p + 1 := by
  have h1 := countFin_erase_single (fun x => p x || decide (x = a)) a (by simp)
  have h2 : countFin (fun x => (p x || decide (x = a)) && decide (x ≠ a)) = countFin p := by
    apply countFin_congr
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hpa]
    · simp [hxa]
  omega

theorem countP_range_lt (k m : Nat) :
    (List.range k).countP (fun i => decide (i < m)) = min k m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    by_cases hkm : k < m <;> simp [hkm] <;> omega

theorem countFin_lt (n m : Nat) (hm : m ≤ n) :
    countFin (fun w : Fin n => decide (w.val < m)) = m := by
  unfold countFin
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hcp : (List.finRange n).countP (fun w : Fin n => decide (w.val < m)) =
      ((List.finRange n).map Fin.val).countP (fun i => decide (i < m)) := by
    rw [List.countP_map]; rfl
  rw [hcp, hmap, countP_range_lt]
  omega

theorem countFin_false (n : Nat) : countFin (fun _ : Fin n => false) = 0 := by
  unfold countFin
  simp

theorem countFin_true (n : Nat) : countFin (fun _ : Fin n => true) = n := by
  unfold countFin
  simp

theorem countFin_single {n : Nat} (a : Fin n) :
    countFin (fun x : Fin n => decide (x = a)) = 1 := by
  have h := countFin_insert_single (fun _ : Fin n => false) a rfl
  rw [countFin_false] at h
  have hcongr : countFin (fun x : Fin n => false || decide (x = a)) =
                countFin (fun x : Fin n => decide (x = a)) :=
    countFin_congr _ _ (fun _ => by simp)
  omega

theorem exists_ne_of_countFin_lt {n : Nat} (S : Fin n → Bool) (u : Fin n)
    (hu : S u = false) (h : countFin S + 2 ≤ n) :
    ∃ v : Fin n, v ≠ u ∧ S v = false := by
  have hadd := countFin_add_compl S
  have hcompl : 2 ≤ countFin (fun x => !S x) := by omega
  have herase := countFin_erase_single (fun x => !S x) u (by simp [hu])
  have hpos : 0 < countFin (fun x => !S x && decide (x ≠ u)) := by omega
  obtain ⟨v, hv⟩ := exists_mem_of_countFin_pos _ hpos
  simp at hv
  exact ⟨v, hv.2, hv.1⟩

theorem exists_third_of_countFin_lt {n : Nat} (S : Fin n → Bool) (u v : Fin n)
    (hu : S u = false) (hv : S v = false) (h : countFin S + 3 ≤ n) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ S w = false := by
  let S' : Fin n → Bool := fun x => S x || decide (x = u)
  have hS' : countFin S' = countFin S + 1 := countFin_insert_single S u hu
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hwu, hSw⟩ := exists_ne_of_countFin_lt S u hu (by omega)
    exact ⟨w, hwu, hwu, hSw⟩
  · have hS'v : S' v = false := by
      have : v ≠ u := Ne.symm huv
      simp [S', hv, this]
    obtain ⟨w, hwv, hS'w⟩ := exists_ne_of_countFin_lt S' v hS'v (by omega)
    simp [S'] at hS'w
    exact ⟨w, hS'w.2, hwv, hS'w.1⟩

/-! ### Reversal duality & Handshaking lemmas -/

theorem outDeg_rev {n : Nat} (D : Digraph n) (v : Fin n) :
    outDeg (revDigraph D) v = inDeg D v := rfl

theorem inDeg_rev {n : Nat} (D : Digraph n) (v : Fin n) :
    inDeg (revDigraph D) v = outDeg D v := rfl

theorem hasMinSemiDeg_rev {n d : Nat} {D : Digraph n} (h : HasMinSemiDeg D d) :
    HasMinSemiDeg (revDigraph D) d :=
  fun v => ⟨(h v).2, (h v).1⟩

theorem isOrientation_rev {n : Nat} {T D : Digraph n} (h : IsOrientation T D) :
    IsOrientation (revDigraph T) (revDigraph D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h1; exact h.1 v u h1
  · intro u v h1; exact h.2.1 v u h1
  · intro u v h1 h2; exact h.2.2.1 v u h1 h2
  · intro u v h1 h2; exact h.2.2.2 v u h1 h2

theorem reachAvoiding_rev {n : Nat} {D : Digraph n} {S : Fin n → Bool} {u v : Fin n}
    (hr : ReachAvoiding D S u v) : ReachAvoiding (revDigraph D) S v u := by
  induction hr with
  | refl hu => exact ReachAvoiding.refl hu
  | @step x y z hx hxy hyz ih =>
    -- Append step y → x in revDigraph to path z →* y
    have append_step : ∀ {a b c : Fin n},
        ReachAvoiding (revDigraph D) S a b → (revDigraph D).arc b c = true → S c = false →
        ReachAvoiding (revDigraph D) S a c := by
      intro a b c hab hbc hc
      induction hab with
      | refl ha => exact ReachAvoiding.step ha hbc (ReachAvoiding.refl hc)
      | step ha h1 _ ih1 => exact ReachAvoiding.step ha h1 (ih1 hbc)
    exact append_step ih hxy hx

theorem isKStrong_rev {n k : Nat} {D : Digraph n} (h : IsKStrong D k) :
    IsKStrong (revDigraph D) k :=
  ⟨h.1, fun S hS u v hu hv => reachAvoiding_rev (h.2 S hS v u hv hu)⟩

theorem arcsBetween_rev {n : Nat} (D : Digraph n) (A B : Fin n → Bool) :
    arcsBetween (revDigraph D) B A = arcsBetween D A B := by
  unfold arcsBetween
  have h1 : ∀ u, (if B u then countFin (fun v => A v && (revDigraph D).arc u v) else 0) =
      sumFin n (fun v => if B u && A v && D.arc v u then 1 else 0) := by
    intro u
    rw [← sumFin_eq_countFin]
    cases hbu : B u
    · simp; rw [sumFin_const]; simp
    · simp only [ite_true, revDigraph]
      apply sumFin_congr; intro v; cases A v <;> simp
  have h2 : ∀ u, (if A u then countFin (fun v => B v && D.arc u v) else 0) =
      sumFin n (fun v => if A u && B v && D.arc u v then 1 else 0) := by
    intro u
    rw [← sumFin_eq_countFin]
    cases hau : A u
    · simp; rw [sumFin_const]; simp
    · simp only [ite_true]
      apply sumFin_congr; intro v; cases B v <;> simp
  rw [sumFin_congr _ _ h1, sumFin_congr _ _ h2, sumFin_comm]
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  cases A u <;> cases B v <;> cases D.arc u v <;> rfl

theorem edgesBetweenG_symm {n : Nat} (G : SimpleGraph n) (A B : Fin n → Bool) :
    edgesBetweenG G A B = edgesBetweenG G B A := by
  unfold edgesBetweenG
  have h1 : ∀ (P Q : Fin n → Bool) (u : Fin n),
      (if P u then countFin (fun v => Q v && G.adj u v) else 0) =
      sumFin n (fun v => if P u && Q v && G.adj u v then 1 else 0) := by
    intro P Q u
    rw [← sumFin_eq_countFin]
    cases hpu : P u
    · simp; rw [sumFin_const]; simp
    · simp only [ite_true]
      apply sumFin_congr; intro v; cases Q v <;> simp
  rw [sumFin_congr _ _ (h1 A B), sumFin_congr _ _ (h1 B A), sumFin_comm]
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  rw [G.symm v u]
  cases A v <;> cases B u <;> cases G.adj u v <;> rfl

/-- Handshaking identity on an induced subgraph `G[A]`:
    `∑_{u ∈ A} d_{G[A]}(u) = 2 * internalEdgesG G A`. -/
theorem sum_internal_deg_eq_two_mul_internalEdgesG {n : Nat} (G : SimpleGraph n) (A : Fin n → Bool) :
    edgesBetweenG G A A = 2 * internalEdgesG G A := by
  unfold edgesBetweenG internalEdgesG
  have hlt : sumFin n (fun u => if A u then countFin (fun v => decide (u.val < v.val) && A v && G.adj u v) else 0) =
             sumFin n (fun u => if A u then countFin (fun v => decide (v.val < u.val) && A v && G.adj u v) else 0) := by
    have hrew : ∀ (cmp : Fin n → Fin n → Bool) (u : Fin n),
        (if A u then countFin (fun v => cmp u v && A v && G.adj u v) else 0) =
        sumFin n (fun v => if A u && cmp u v && A v && G.adj u v then 1 else 0) := by
      intro cmp u
      rw [← sumFin_eq_countFin]
      cases hau : A u
      · simp; rw [sumFin_const]; simp
      · simp only [ite_true]
        apply sumFin_congr; intro v; cases cmp u v <;> cases A v <;> simp
    rw [sumFin_congr _ _ (hrew (fun u v => decide (u.val < v.val))),
        sumFin_congr _ _ (hrew (fun u v => decide (v.val < u.val))),
        sumFin_comm]
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    rw [G.symm v u]
    cases A u <;> cases A v <;> cases decide (v.val < u.val) <;> cases G.adj u v <;> rfl
  rw [Nat.two_mul]
  conv => rhs; arg 2; rw [hlt]
  rw [← sumFin_add]
  apply sumFin_congr
  intro u
  cases hau : A u
  · simp
  · simp only [ite_true]
    rw [countFin_disjoint_add]
    · apply countFin_congr
      intro v
      by_cases huv : u = v
      · subst huv; simp [G.loopless u]
      · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        have htri : u.val < v.val ∨ v.val < u.val := Nat.lt_or_gt_of_ne hne
        rcases htri with h1 | h2
        · have h2' : ¬ (v.val < u.val) := by omega
          simp [h1, h2']
        · have h1' : ¬ (u.val < v.val) := by omega
          simp [h1', h2]
    · intro v h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega

/-- Handshaking identity splitting a subset `W ⊆ U`:
    `∑_{u ∈ W} d_{G[U]}(u) = 2 * internalEdgesG G W + edgesBetweenG G W (U \ W)`. -/
theorem sum_deg_sub_eq_two_internal_add_cut {n : Nat} (G : SimpleGraph n)
    (U W : Fin n → Bool) (hWU : ∀ v, W v = true → U v = true) :
    edgesBetweenG G W U = 2 * internalEdgesG G W + edgesBetweenG G W (fun v => U v && !W v) := by
  rw [← sum_internal_deg_eq_two_mul_internalEdgesG]
  unfold edgesBetweenG
  rw [← sumFin_add]
  apply sumFin_congr
  intro u
  cases hwu : W u
  · simp
  · simp only [ite_true]
    rw [countFin_disjoint_add]
    · apply countFin_congr
      intro v
      cases hwv : W v
      · simp
      · simp [hWU v hwv]
    · intro v h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [h.1.1] at h; exact Bool.noConfusion h.2.1.2

/-- Every `k`-strong digraph has `outDeg D u ≥ k` for all vertices `u`. -/
theorem kStrong_min_outDeg {n k : Nat} {D : Digraph n} (hks : IsKStrong D k) (u : Fin n) :
    k ≤ outDeg D u := by
  rcases Nat.lt_or_ge (outDeg D u) k with hlt | hge
  · exfalso
    let S : Fin n → Bool := fun w => D.arc u w
    have hSu : S u = false := D.loopless u
    have hScard : countFin S < k := hlt
    have hS2 : countFin S + 2 ≤ n := by have := hks.1; omega
    obtain ⟨v, hvu, hSv⟩ := exists_ne_of_countFin_lt S u hSu hS2
    have hreach := hks.2 S hScard u v hSu hSv
    cases hreach with
    | refl => exact hvu rfl
    | step _ huv hvw =>
      cases hvw with
      | refl hw =>
        change D.arc u _ = false at hw
        rw [huv] at hw; exact Bool.noConfusion hw
      | step hw _ _ =>
        change D.arc u _ = false at hw
        rw [huv] at hw; exact Bool.noConfusion hw
  · exact hge

/-- Every `k`-strong digraph has `inDeg D v ≥ k` for all vertices `v`. -/
theorem kStrong_min_inDeg {n k : Nat} {D : Digraph n} (hks : IsKStrong D k) (v : Fin n) :
    k ≤ inDeg D v := by
  exact kStrong_min_outDeg (isKStrong_rev hks) v

/-- Total out-degrees of an oriented digraph is at most `n * (n - 1) / 2` (in `2 * sum ≤ n * (n - 1)` form). -/
theorem two_mul_sum_outDeg_oriented {n : Nat} (T : Digraph n) (hO : IsOriented T) :
    2 * sumFin n (fun u => outDeg T u) ≤ n * (n - 1) := by
  have hsum : sumFin n (fun u => outDeg T u) + sumFin n (fun u => inDeg T u) ≤ n * (n - 1) := by
    rw [← sumFin_add]
    have hbound : ∀ u : Fin n, outDeg T u + inDeg T u ≤ n - 1 := by
      intro u
      unfold outDeg inDeg
      rw [countFin_disjoint_add _ _ (fun w => hO u w)]
      have hsub : countFin (fun w => T.arc u w || T.arc w u) ≤
                  countFin (fun w : Fin n => decide (w ≠ u)) := by
        apply countFin_mono
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [T.loopless w] at hw
        · simp [hwu]
      have hne : countFin (fun w : Fin n => decide (w ≠ u)) = n - 1 := by
        have h1 := countFin_erase_single (fun _ : Fin n => true) u rfl
        rw [countFin_true] at h1
        have h2 : countFin (fun w : Fin n => true && decide (w ≠ u)) =
                  countFin (fun w : Fin n => decide (w ≠ u)) :=
          countFin_congr _ _ (fun _ => by simp)
        omega
      omega
    calc sumFin n (fun u => outDeg T u + inDeg T u)
        ≤ sumFin n (fun _ => n - 1) := sumFin_mono _ _ hbound
      _ = n * (n - 1) := sumFin_const n (n - 1)
  have heq : sumFin n (fun u => outDeg T u) = sumFin n (fun u => inDeg T u) := by
    unfold outDeg inDeg
    rw [sumFin_congr _ _ (fun u => (sumFin_eq_countFin (fun w => T.arc u w)).symm),
        sumFin_congr _ _ (fun u => (sumFin_eq_countFin (fun w => T.arc w u)).symm)]
    rw [sumFin_comm]
  omega

/-- Decidable `t`-step reachability in `D - S` starting from `u`. -/
def reachSteps {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) : Nat → Fin n → Bool
  | 0 => fun x => decide (x = u) && !S u
  | t + 1 =>
    let prev := reachSteps D S u t
    fun x => prev x || (!S x && (List.finRange n).any (fun y => prev y && D.arc y x))

theorem reachSteps_sound {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ (t : Nat) (x : Fin n), reachSteps D S u t x = true → ReachAvoiding D S u x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp [reachSteps] at hx
    rcases hx with ⟨rfl, hSu⟩
    exact ReachAvoiding.refl hSu
  | succ t ih =>
    intro x hx
    simp only [reachSteps, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with hprev | ⟨hSx, hany⟩
    · exact ih x hprev
    · rw [List.any_eq_true] at hany
      obtain ⟨y, _, hy⟩ := hany
      simp only [Bool.and_eq_true] at hy
      have huy := ih y hy.1
      -- Append arc y → x to path u →* y
      have happend : ∀ {a b : Fin n}, ReachAvoiding D S a b → D.arc b x = true →
          ReachAvoiding D S a x := by
        intro a b hab hbx
        induction hab with
        | refl ha => exact ReachAvoiding.step ha hbx (ReachAvoiding.refl hSx)
        | step ha h1 _ ih1 => exact ReachAvoiding.step ha h1 (ih1 hbx)
      exact happend huy hy.2

theorem reachSteps_mono {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ (t : Nat) (x : Fin n), reachSteps D S u t x = true → reachSteps D S u (t + 1) x = true := by
  intro t x hx
  simp [reachSteps, hx]

theorem reachSteps_le_mono {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ {t1 t2 : Nat}, t1 ≤ t2 → ∀ x : Fin n, reachSteps D S u t1 x = true → reachSteps D S u t2 x = true := by
  intro t1 t2 hle
  induction hle with
  | refl => intro x hx; exact hx
  | step _ ih => intro x hx; exact reachSteps_mono D S u _ x (ih x hx)

theorem reachSteps_step_closed {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n)
    (t : Nat) (y x : Fin n)
    (hy : reachSteps D S u t y = true) (hyx : D.arc y x = true) (hSx : S x = false) :
    reachSteps D S u (t + 1) x = true := by
  simp only [reachSteps, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  right
  refine ⟨hSx, ?_⟩
  rw [List.any_eq_true]
  exact ⟨y, List.mem_finRange y, by simp [hy, hyx]⟩

theorem reachSteps_stabilize {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n)
    (t : Nat) (hstab : ∀ x, reachSteps D S u (t + 1) x = reachSteps D S u t x) :
    ∀ k x, reachSteps D S u (t + k) x = reachSteps D S u t x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    have hprev : reachSteps D S u (t + k) = reachSteps D S u t := funext ih
    change reachSteps D S u ((t + k) + 1) x = reachSteps D S u t x
    simp only [reachSteps, hprev]
    exact hstab x

theorem reachSteps_stabilizes_by_n {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ x : Fin n, reachSteps D S u (n + 1) x = reachSteps D S u n x := by
  -- If not stabilized by step n, counts strictly increase n+1 times from >=0 to >n, contradicting countFin <= n.
  have hex : ∃ t ≤ n, ∀ x, reachSteps D S u (t + 1) x = reachSteps D S u t x := by
    apply Classical.byContradiction
    intro hnone
    have hstrict : ∀ t ≤ n, countFin (reachSteps D S u t) < countFin (reachSteps D S u (t + 1)) := by
      intro t ht
      have hne : ¬ (∀ x, reachSteps D S u (t + 1) x = reachSteps D S u t x) :=
        fun h => hnone ⟨t, ht, h⟩
      have hex_diff : ∃ x, reachSteps D S u (t + 1) x ≠ reachSteps D S u t x :=
        Classical.byContradiction fun h => hne (fun x => Classical.byContradiction fun hd => h ⟨x, hd⟩)
      obtain ⟨x0, hx0⟩ := hex_diff
      have hfalse : reachSteps D S u t x0 = false := by
        cases h : reachSteps D S u t x0
        · rfl
        · exfalso; exact hx0 (by rw [reachSteps_mono D S u t x0 h, h])
      have htrue : reachSteps D S u (t + 1) x0 = true := by
        cases h : reachSteps D S u (t + 1) x0
        · exfalso; exact hx0 (by rw [h, hfalse])
        · rfl
      have herase := countFin_erase_single (reachSteps D S u (t + 1)) x0 htrue
      have hmono : countFin (reachSteps D S u t) ≤
          countFin (fun x => reachSteps D S u (t + 1) x && decide (x ≠ x0)) := by
        apply countFin_mono
        intro x hx
        have hne_x : x ≠ x0 := fun h => by subst h; rw [hfalse] at hx; exact Bool.noConfusion hx
        simp [reachSteps_mono D S u t x hx, hne_x]
      omega
    have hge : ∀ t ≤ n + 1, t ≤ countFin (reachSteps D S u t) := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
    have hbig := hge (n + 1) (Nat.le_refl _)
    have hle := countFin_le (reachSteps D S u (n + 1))
    omega
  obtain ⟨t, ht, hstab⟩ := hex
  intro x
  have h1 := reachSteps_stabilize D S u t hstab (n + 1 - t) x
  have h2 := reachSteps_stabilize D S u t hstab (n - t) x
  have he1 : t + (n + 1 - t) = n + 1 := by omega
  have he2 : t + (n - t) = n := by omega
  rw [he1] at h1
  rw [he2] at h2
  rw [h1, h2]

theorem reachSteps_complete {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ x : Fin n, ReachAvoiding D S u x → reachSteps D S u n x = true := by
  intro x hr
  have hreach_some : ∀ {a b : Fin n}, ReachAvoiding D S a b →
      ∀ t, reachSteps D S u t a = true → ∃ t', reachSteps D S u t' b = true := by
    intro a b hab
    induction hab with
    | refl _ => intro t ht; exact ⟨t, ht⟩
    | @step a b c ha hab' hbc ih =>
      intro t ht
      have hSb : S b = false := by
        cases hbc with
        | refl hb => exact hb
        | step hb _ _ => exact hb
      exact ih (t + 1) (reachSteps_step_closed D S u t a b ht hab' hSb)
  have hSu : S u = false := by
    cases hr with
    | refl hu => exact hu
    | step hu _ _ => exact hu
  have h0 : reachSteps D S u 0 u = true := by simp [reachSteps, hSu]
  obtain ⟨t, ht⟩ := hreach_some hr 0 h0
  rcases Nat.lt_or_ge n t with hgt | hle
  · have hstab := reachSteps_stabilize D S u n (reachSteps_stabilizes_by_n D S u) (t - n) x
    have heq : n + (t - n) = t := by omega
    rw [heq] at hstab
    rw [← hstab, ht]
  · exact reachSteps_le_mono D S u hle x ht

theorem reachSteps_iff_reachAvoiding {n : Nat} (D : Digraph n) (S : Fin n → Bool) (u x : Fin n) :
    reachSteps D S u n x = true ↔ ReachAvoiding D S u x :=
  ⟨reachSteps_sound D S u n x, reachSteps_complete D S u x⟩

end KStrongThresholdCert
