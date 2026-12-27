/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Canonical indexing of the unordered edges `edgeListG G` of a simple graph `G`
by `Fin (edgeListG G).length`, with exact bijections for:
  - vertex degrees and signed sums over incident edges,
  - cut edge counts between disjoint vertex subsets A, B,
  - pairwise-disjoint edge pairs {(u,w), (v,w)} over common neighbors w of u != v.
-/
import KStrongThresholdCert.ProbCounting

namespace KStrongThresholdCert

/-- Every element of `edgeListG G` has `e.1.val < e.2.val` and `G.adj e.1 e.2 = true`. -/
theorem mem_edgeListG_iff {n : Nat} (G : SimpleGraph n) (e : Fin n × Fin n) :
    e ∈ edgeListG G ↔ e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := by
  unfold edgeListG
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨e.1, e.2, rfl⟩, h⟩

/-- Filtering preserves `Nodup`. -/
theorem nodup_filter {α : Type} {l : List α} (p : α → Bool) (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false]; exact ih h.2
    · simp only [ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, ih h.2⟩

/-- `Nodup` implies injectivity of `getElem`. -/
theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
        omega

/-- The canonical list `edgeListG G` has no duplicates. -/
theorem edgeListG_nodup {n : Nat} (G : SimpleGraph n) : (edgeListG G).Nodup := by
  unfold edgeListG
  apply nodup_filter
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap fun u => (List.finRange n).map fun v => (u, v)).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · exact (List.nodup_finRange n).map (f := fun v => (a, v)) (fun x y h hne => h (Prod.mk.inj hne).2)
      · intro x hx y hy hxy
        subst hxy
        simp only [List.mem_map, List.mem_finRange, true_and, List.mem_flatMap] at hx hy
        obtain ⟨v1, rfl⟩ := hx
        obtain ⟨u2, hu2, v2, hv2⟩ := hy
        have hau : a = u2 := (Prod.mk.inj hv2).1.symm
        exact hnd.1 (hau ▸ hu2)
  exact haux (List.finRange n) (List.nodup_finRange n)

/-- Canonical endpoint pair ordered with smaller vertex index first. -/
def canonPair {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.val < v.val then (u, v) else (v, u)

theorem canonPair_symm {n : Nat} (u v : Fin n) : canonPair u v = canonPair v u := by
  unfold canonPair
  by_cases h1 : u.val < v.val
  · have h2 : ¬ (v.val < u.val) := by omega
    simp [h1, h2]
  · by_cases h2 : v.val < u.val
    · simp [h1, h2]
    · have heq : u = v := Fin.ext (by omega)
      subst heq; simp

theorem canonPair_mem_edgeListG {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = true) :
    canonPair u v ∈ edgeListG G := by
  have hne : u ≠ v := fun heq => by subst heq; rw [G.loopless u] at h; exact Bool.noConfusion h
  have hval : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
  rw [mem_edgeListG_iff]
  unfold canonPair
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · simp [hlt, h]
  · have hnot : ¬ (u.val < v.val) := by omega
    simp [hnot, hgt, G.symm v u, h]

/-- Canonical edge at index `i : Fin (edgeListG G).length`. -/
def edgeAt {n : Nat} (G : SimpleGraph n) (i : Fin (edgeListG G).length) : Fin n × Fin n :=
  (edgeListG G)[i.val]'i.isLt

theorem edgeAt_spec {n : Nat} (G : SimpleGraph n) (i : Fin (edgeListG G).length) :
    (edgeAt G i).1.val < (edgeAt G i).2.val ∧ G.adj (edgeAt G i).1 (edgeAt G i).2 = true :=
  (mem_edgeListG_iff G (edgeAt G i)).mp (List.getElem_mem i.isLt)

theorem edgeAt_injective {n : Nat} (G : SimpleGraph n) {i j : Fin (edgeListG G).length}
    (h : edgeAt G i = edgeAt G j) : i = j :=
  Fin.ext (nodup_getElem_inj (edgeListG_nodup G) i.isLt j.isLt h)

/-- Lookup the index in `Fin (edgeListG G).length` of an undirected edge `{u, v}`. -/
def findEdgeIdx {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Option (Fin (edgeListG G).length) :=
  let target := canonPair u v
  let idx := (edgeListG G).findIdx (fun e => decide (e = target))
  if h : idx < (edgeListG G).length then some ⟨idx, h⟩ else none

theorem findEdgeIdx_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    findEdgeIdx G u v = findEdgeIdx G v u := by
  unfold findEdgeIdx
  rw [canonPair_symm u v]

theorem findEdgeIdx_some_of_adj {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = true) :
    ∃ idx : Fin (edgeListG G).length,
      findEdgeIdx G u v = some idx ∧ edgeAt G idx = canonPair u v := by
  have hmem := canonPair_mem_edgeListG G h
  have hlt : (edgeListG G).findIdx (fun e => decide (e = canonPair u v)) < (edgeListG G).length := by
    rw [List.findIdx_lt_length]
    exact ⟨canonPair u v, hmem, by simp⟩
  refine ⟨⟨_, hlt⟩, ?_, ?_⟩
  · unfold findEdgeIdx; simp [hlt]
  · unfold edgeAt
    have hsat := List.findIdx_getElem (xs := edgeListG G) (p := fun e => decide (e = canonPair u v)) (w := hlt)
    simp at hsat
    exact hsat

theorem findEdgeIdx_none_of_not_adj {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = false) :
    findEdgeIdx G u v = none := by
  unfold findEdgeIdx; dsimp only
  split
  · rename_i hlt
    exfalso
    have hsat := List.findIdx_getElem (xs := edgeListG G) (p := fun e => decide (e = canonPair u v)) (w := hlt)
    simp only [decide_eq_true_eq] at hsat
    have hmem : canonPair u v ∈ edgeListG G := hsat ▸ List.getElem_mem hlt
    have hadj := ((mem_edgeListG_iff G _).mp hmem).2
    unfold canonPair at hadj
    by_cases hlt' : u.val < v.val
    · simp [hlt'] at hadj; rw [h] at hadj; exact Bool.noConfusion hadj
    · simp [hlt'] at hadj; rw [G.symm v u, h] at hadj; exact Bool.noConfusion hadj
  · rfl

theorem findEdgeIdx_edgeAt {n : Nat} (G : SimpleGraph n) (idx : Fin (edgeListG G).length) :
    findEdgeIdx G (edgeAt G idx).1 (edgeAt G idx).2 = some idx := by
  have hspec := edgeAt_spec G idx
  obtain ⟨j, hj, hj_eq⟩ := findEdgeIdx_some_of_adj G hspec.2
  have hc : canonPair (edgeAt G idx).1 (edgeAt G idx).2 = edgeAt G idx := by
    unfold canonPair; simp [hspec.1]
  rw [hc] at hj_eq
  have hij : j = idx := edgeAt_injective G hj_eq
  rw [hij] at hj
  exact hj

/-- Bijection sum lemma: for any `f : Fin (edgeListG G).length → Nat`, summing over `Fin M`
    equals summing over ordered pairs `(u, v)` with `u < v` and `G.adj u v`! -/
theorem sumFin_edgeListG_eq_sumPairs {n : Nat} (G : SimpleGraph n) (F : Fin n → Fin n → Nat) :
    sumFin (edgeListG G).length (fun i => F (edgeAt G i).1 (edgeAt G i).2) =
    sumFin n (fun u => sumFin n (fun v => if decide (u.val < v.val) && G.adj u v then F u v else 0)) := by
  -- Use List-level bijection: sumFin M (fun i => F (l[i])) = sumList l (fun e => F e.1 e.2)!
  have hlist : ∀ (l : List (Fin n × Fin n)),
      sumFin l.length (fun i => F (l[i.val]'i.isLt).1 (l[i.val]'i.isLt).2) =
      sumList l (fun e => F e.1 e.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      unfold sumFin
      change sumList (List.finRange (t.length + 1)) (fun i => F ((a :: t)[i.val]'i.isLt).1 ((a :: t)[i.val]'i.isLt).2) = _
      rw [List.finRange_succ]
      simp only [sumList]
      congr 1
      have hmap : ∀ (xs : List (Fin t.length)),
          sumList (xs.map Fin.succ) (fun i => F ((a :: t)[i.val]'i.isLt).1 ((a :: t)[i.val]'i.isLt).2) =
          sumList xs (fun i => F (t[i.val]'i.isLt).1 (t[i.val]'i.isLt).2) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ihr => simp [sumList, ihr]
      rw [hmap]
      exact ih
  unfold edgeAt
  rw [hlist (edgeListG G)]
  -- Now expand sumList (filter p (flatMap ...)) = sumList (flatMap ...) (if p then F else 0)
  have hfilter : ∀ {α : Type} (l : List α) (p : α → Bool) (g : α → Nat),
      sumList (l.filter p) g = sumList l (fun x => if p x then g x else 0) := by
    intro α l p g
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> simp [sumList, ih, hp]
  have hflat : ∀ (l1 : List (Fin n)) (g : Fin n → Fin n → Nat),
      sumList (l1.flatMap fun u => (List.finRange n).map fun v => (u, v)) (fun e => g e.1 e.2) =
      sumList l1 (fun u => sumFin n (fun v => g u v)) := by
    intro l1 g
    induction l1 with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons, sumList_append, ih]
      simp only [sumList]
      congr 1
      have hmap : ∀ (l2 : List (Fin n)),
          sumList (l2.map fun v => (a, v)) (fun e => g e.1 e.2) = sumList l2 (fun v => g a v) := by
        intro l2; induction l2 with
        | nil => rfl
        | cons b rest ihr => simp [sumList, ihr]
      exact hmap (List.finRange n)
  unfold edgeListG
  rw [hfilter, hflat (List.finRange n) (fun u v => if decide (u.val < v.val) && G.adj u v then F u v else 0)]
  rfl

/-- Int version of `sumFin_edgeListG_eq_sumPairs`. -/
theorem sumFinInt_edgeListG_eq_sumPairs {n : Nat} (G : SimpleGraph n) (F : Fin n → Fin n → Int) :
    sumFinInt (edgeListG G).length (fun i => F (edgeAt G i).1 (edgeAt G i).2) =
    sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) && G.adj u v then F u v else 0)) := by
  have hlist : ∀ (l : List (Fin n × Fin n)),
      sumFinInt l.length (fun i => F (l[i.val]'i.isLt).1 (l[i.val]'i.isLt).2) =
      sumListInt l (fun e => F e.1 e.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      unfold sumFinInt
      change sumListInt (List.finRange (t.length + 1)) (fun i => F ((a :: t)[i.val]'i.isLt).1 ((a :: t)[i.val]'i.isLt).2) = _
      rw [List.finRange_succ]
      simp only [sumListInt]
      congr 1
      have hmap : ∀ (xs : List (Fin t.length)),
          sumListInt (xs.map Fin.succ) (fun i => F ((a :: t)[i.val]'i.isLt).1 ((a :: t)[i.val]'i.isLt).2) =
          sumListInt xs (fun i => F (t[i.val]'i.isLt).1 (t[i.val]'i.isLt).2) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ihr => simp [sumListInt, ihr]
      rw [hmap]
      exact ih
  unfold edgeAt
  rw [hlist (edgeListG G)]
  have hfilter : ∀ {α : Type} (l : List α) (p : α → Bool) (g : α → Int),
      sumListInt (l.filter p) g = sumListInt l (fun x => if p x then g x else 0) := by
    intro α l p g
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> simp [sumListInt, ih, hp]
  have hflat : ∀ (l1 : List (Fin n)) (g : Fin n → Fin n → Int),
      sumListInt (l1.flatMap fun u => (List.finRange n).map fun v => (u, v)) (fun e => g e.1 e.2) =
      sumListInt l1 (fun u => sumFinInt n (fun v => g u v)) := by
    intro l1 g
    induction l1 with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons]
      have happ : ∀ (a1 a2 : List (Fin n × Fin n)) (h : Fin n × Fin n → Int),
          sumListInt (a1 ++ a2) h = sumListInt a1 h + sumListInt a2 h := by
        intro a1 a2 h; induction a1 with
        | nil => simp [sumListInt]
        | cons x xs ihx => simp [sumListInt, ihx]; omega
      rw [happ, ih]
      simp only [sumListInt]
      congr 1
      have hmap : ∀ (l2 : List (Fin n)),
          sumListInt (l2.map fun v => (a, v)) (fun e => g e.1 e.2) = sumListInt l2 (fun v => g a v) := by
        intro l2; induction l2 with
        | nil => rfl
        | cons b rest ihr => simp [sumListInt, ihr]
      exact hmap (List.finRange n)
  unfold edgeListG
  rw [hfilter, hflat (List.finRange n) (fun u v => if decide (u.val < v.val) && G.adj u v then F u v else 0)]
  rfl

/-- Number of edges in `edgeListG G` incident to vertex `v` equals `gDeg G v`. -/
theorem countFin_edges_incident_eq_gDeg {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    countFin (fun i : Fin (edgeListG G).length =>
      decide ((edgeAt G i).1 = v) || decide ((edgeAt G i).2 = v)) = gDeg G v := by
  rw [← sumFin_eq_countFin]
  rw [sumFin_edgeListG_eq_sumPairs G (fun a b => if decide (a = v) || decide (b = v) then 1 else 0)]
  -- Split into a = v (b > v) and b = v (a < v):
  have h1 : sumFin n (fun a => sumFin n (fun b =>
      if decide (a.val < b.val) && G.adj a b then (if decide (a = v) || decide (b = v) then 1 else 0) else 0)) =
      countFin (fun b => decide (v.val < b.val) && G.adj v b) +
      countFin (fun a => decide (a.val < v.val) && G.adj v a) := by
    have hsplit : ∀ a : Fin n,
        sumFin n (fun b => if decide (a.val < b.val) && G.adj a b then
            (if decide (a = v) || decide (b = v) then 1 else 0) else 0) =
        (if a = v then countFin (fun b => decide (v.val < b.val) && G.adj v b) else 0) +
        (if decide (a.val < v.val) && G.adj v a then 1 else 0) := by
      intro a
      by_cases hav : a = v
      · subst hav
        simp only [ite_true, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [← sumFin_eq_countFin]
        apply sumFin_congr; intro b; simp
      · have hrew : sumFin n (fun b => if decide (a.val < b.val) && G.adj a b then
            (if decide (a = v) || decide (b = v) then 1 else 0) else 0) =
            sumFin n (fun b => if b = v then (if decide (a.val < b.val) && G.adj a b then 1 else 0) else 0) := by
          apply sumFin_congr; intro b
          by_cases hbv : b = v
          · subst hbv; simp [hav]
          · simp [hav, hbv]
        rw [hrew, sumFin_single v, G.symm a v]
        simp [hav]
    rw [sumFin_congr _ _ hsplit, sumFin_add, sumFin_single v, sumFin_eq_countFin]
  rw [h1]
  unfold gDeg
  rw [countFin_disjoint_add]
  · apply countFin_congr; intro w
    by_cases hwv : w = v
    · subst hwv; simp [G.loopless w]
    · have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ (v.val < w.val) := by omega
        simp [hlt, hnot]
      · have hnot : ¬ (w.val < v.val) := by omega
        simp [hgt, hnot]
  · intro w ⟨a, b⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a b; omega

/-- Number of edges in `edgeListG G` crossing between disjoint sets `A, B` equals `edgesBetweenG G A B`. -/
theorem countFin_edges_between_eq {n : Nat} (G : SimpleGraph n) (A B : Fin n → Bool)
    (hdisj : ∀ v, ¬ (A v = true ∧ B v = true)) :
    countFin (fun i : Fin (edgeListG G).length =>
      (A (edgeAt G i).1 && B (edgeAt G i).2) || (B (edgeAt G i).1 && A (edgeAt G i).2)) =
    edgesBetweenG G A B := by
  rw [← sumFin_eq_countFin]
  rw [sumFin_edgeListG_eq_sumPairs G (fun a b => if (A a && B b) || (B a && A b) then 1 else 0)]
  -- Split into (a < b, A a, B b) + (a < b, B a, A b) and swap the second sum!
  have hsplit : sumFin n (fun a => sumFin n (fun b =>
      if decide (a.val < b.val) && G.adj a b then (if (A a && B b) || (B a && A b) then 1 else 0) else 0)) =
      sumFin n (fun a => sumFin n (fun b => if decide (a.val < b.val) && A a && B b && G.adj a b then 1 else 0)) +
      sumFin n (fun a => sumFin n (fun b => if decide (a.val < b.val) && B a && A b && G.adj a b then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro a
    rw [← sumFin_add]
    apply sumFin_congr; intro b
    cases ha : A a <;> cases hb : B b <;> cases hba : B a <;> cases hab : A b
    all_goals
      try (exfalso; exact hdisj a ⟨ha, hba⟩)
      try (exfalso; exact hdisj b ⟨hab, hb⟩)
      try (cases decide (a.val < b.val) <;> cases G.adj a b <;> rfl)
  rw [hsplit]
  -- Swap second double sum:
  have hswap : sumFin n (fun a => sumFin n (fun b => if decide (a.val < b.val) && B a && A b && G.adj a b then 1 else 0)) =
      sumFin n (fun a => sumFin n (fun b => if decide (b.val < a.val) && A a && B b && G.adj a b then 1 else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    rw [G.symm b a]
    cases decide (b.val < a.val) <;> cases A a <;> cases B b <;> cases G.adj a b <;> rfl
  rw [hswap, ← sumFin_add]
  unfold edgesBetweenG
  apply sumFin_congr; intro a
  rw [← sumFin_add]
  cases ha : A a
  · simp only [Bool.false_eq_true, ite_false]
    have hz : sumFin n (fun b =>
        (if decide (a.val < b.val) && false && B b && G.adj a b then 1 else 0) +
        (if decide (b.val < a.val) && false && B b && G.adj a b then 1 else 0)) = 0 := by
      rw [sumFin_congr _ (fun _ => 0) (fun b => by simp), sumFin_const]; simp
    exact hz
  · simp only [ite_true]
    rw [← sumFin_eq_countFin]
    apply sumFin_congr; intro b
    by_cases hab : a = b
    · subst hab; simp [G.loopless a]
    · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have h2' : ¬ (b.val < a.val) := by omega
        cases B b <;> cases G.adj a b <;> simp [h1, h2']
      · have h1' : ¬ (a.val < b.val) := by omega
        cases B b <;> cases G.adj a b <;> simp [h1', h2]

/-- Total edge count: `(edgeListG G).length ≤ n * n` (for clean polynomial bounds). -/
theorem edgeListG_length_le {n : Nat} (G : SimpleGraph n) :
    (edgeListG G).length ≤ n * n := by
  have h1 : (edgeListG G).length = sumFin (edgeListG G).length (fun _ => 1) := by
    rw [sumFin_const, Nat.mul_one]
  rw [h1, sumFin_edgeListG_eq_sumPairs G (fun _ _ => 1)]
  calc sumFin n (fun u => sumFin n (fun v => if decide (u.val < v.val) && G.adj u v then 1 else 0))
      ≤ sumFin n (fun _ => sumFin n (fun _ => 1)) :=
        sumFin_mono _ _ (fun u => sumFin_mono _ _ (fun v => by split <;> omega))
    _ = n * n := by simp only [sumFin_const, Nat.mul_one]

/-- Pairwise-disjoint edge-pair list for two distinct vertices `u ≠ v` over their common neighbors `N_G(u) ∩ N_G(v)`. -/
def commonNeighborPairs {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    List (Fin (edgeListG G).length × Fin (edgeListG G).length) :=
  ((List.finRange n).filter (fun w => G.adj u w && G.adj v w)).filterMap fun w =>
    match findEdgeIdx G u w, findEdgeIdx G v w with
    | some i1, some i2 => some (i1, i2)
    | _, _ => none

theorem commonNeighborPairs_length {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (commonNeighborPairs G u v).length = countFin (fun w => G.adj u w && G.adj v w) := by
  unfold commonNeighborPairs countFin
  rw [List.countP_eq_length_filter]
  -- Every w in the filtered list yields `some (i1, i2)`!
  have hlen : ∀ (l : List (Fin n)),
      (∀ w ∈ l, G.adj u w = true ∧ G.adj v w = true) →
      (l.filterMap fun w =>
        match findEdgeIdx G u w, findEdgeIdx G v w with
        | some i1, some i2 => some (i1, i2)
        | _, _ => none).length = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hall
      have ha := hall a List.mem_cons_self
      obtain ⟨i1, hi1, _⟩ := findEdgeIdx_some_of_adj G ha.1
      obtain ⟨i2, hi2, _⟩ := findEdgeIdx_some_of_adj G ha.2
      simp only [List.filterMap_cons, hi1, hi2, List.length_cons]
      rw [ih (fun w hw => hall w (List.mem_cons_of_mem a hw))]
  apply hlen
  intro w hw
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hw
  exact hw

/-- Flattened endpoints of `commonNeighborPairs G u v` are ALL DISTINCT whenever `u ≠ v`! -/
theorem commonNeighborPairs_flat_nodup {n : Nat} (G : SimpleGraph n) {u v : Fin n} (huv : u ≠ v) :
    ((commonNeighborPairs G u v).flatMap fun p => [p.1, p.2]).Nodup := by
  -- Prove for any nodup list `l` of common neighbors of `u ≠ v`:
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (∀ w ∈ l, G.adj u w = true ∧ G.adj v w = true) →
      ((l.filterMap fun w =>
        match findEdgeIdx G u w, findEdgeIdx G v w with
        | some i1, some i2 => some (i1, i2)
        | _, _ => none).flatMap fun p => [p.1, p.2]).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons w ws ih =>
      intro hnd hall
      rw [List.nodup_cons] at hnd
      have hw := hall w List.mem_cons_self
      have hwu : w ≠ u := fun h => by subst h; rw [G.loopless w] at hw; exact Bool.noConfusion hw.1
      have hwv : w ≠ v := fun h => by subst h; rw [G.loopless w] at hw; exact Bool.noConfusion hw.2
      obtain ⟨i1, hi1, hi1_eq⟩ := findEdgeIdx_some_of_adj G hw.1
      obtain ⟨i2, hi2, hi2_eq⟩ := findEdgeIdx_some_of_adj G hw.2
      simp only [List.filterMap_cons, hi1, hi2, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons]
      -- Helper: canonPair a b = canonPair c d => {a, b} = {c, d}!
      have hcp_eq : ∀ a b c d : Fin n, canonPair a b = canonPair c d →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        intro a b c d h
        unfold canonPair at h
        by_cases h1 : a.val < b.val <;> by_cases h2 : c.val < d.val <;> simp [h1, h2] at h
        · left; exact h
        · right; exact h
        · right; exact ⟨h.2, h.1⟩
        · left; exact ⟨h.2, h.1⟩
      -- Helper: if idx is in tail flatMap, then edgeAt G idx = canonPair u w' or canonPair v w' for some w' ∈ ws!
      have hmem_tail : ∀ idx, idx ∈ ((ws.filterMap fun w' =>
          match findEdgeIdx G u w', findEdgeIdx G v w' with
          | some j1, some j2 => some (j1, j2)
          | _, _ => none).flatMap fun p => [p.1, p.2]) →
          ∃ w' ∈ ws, edgeAt G idx = canonPair u w' ∨ edgeAt G idx = canonPair v w' := by
        intro idx hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨p, hp, hidx_p⟩ := hmem
        rw [List.mem_filterMap] at hp
        obtain ⟨w', hw', hmatch⟩ := hp
        have hw'_adj := hall w' (List.mem_cons_of_mem w hw')
        obtain ⟨j1, hj1, hj1_eq⟩ := findEdgeIdx_some_of_adj G hw'_adj.1
        obtain ⟨j2, hj2, hj2_eq⟩ := findEdgeIdx_some_of_adj G hw'_adj.2
        simp only [hj1, hj2, Option.some.injEq] at hmatch
        subst hmatch
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx_p
        rcases hidx_p with rfl | rfl
        · exact ⟨w', hw', Or.inl hj1_eq⟩
        · exact ⟨w', hw', Or.inr hj2_eq⟩
      refine ⟨?_, ?_, ih hnd.2 (fun w' hw' => hall w' (List.mem_cons_of_mem w hw'))⟩
      · intro hor
        rcases hor with heq | htail
        · have hpair := congrArg (edgeAt G) heq
          rw [hi1_eq, hi2_eq] at hpair
          rcases hcp_eq u w v w hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact huv h1
          · exact hwu h1.symm
        · obtain ⟨w', hw', hcase⟩ := hmem_tail i1 htail
          have hne_ww' : w ≠ w' := fun h => hnd.1 (h ▸ hw')
          have hw'u : w' ≠ u := fun h => by
            have := (hall w' (List.mem_cons_of_mem w hw')).1
            rw [h, G.loopless u] at this; exact Bool.noConfusion this
          rw [hi1_eq] at hcase
          rcases hcase with hcase | hcase
          · rcases hcp_eq u w u w' hcase with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hne_ww' h2
            · exact hw'u h1.symm
          · rcases hcp_eq u w v w' hcase with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huv h1
            · exact hwv h2
      · intro htail
        obtain ⟨w', hw', hcase⟩ := hmem_tail i2 htail
        have hne_ww' : w ≠ w' := fun h => hnd.1 (h ▸ hw')
        have hw'v : w' ≠ v := fun h => by
          have := (hall w' (List.mem_cons_of_mem w hw')).2
          rw [h, G.loopless v] at this; exact Bool.noConfusion this
        rw [hi2_eq] at hcase
        rcases hcase with hcase | hcase
        · rcases hcp_eq v w u w' hcase with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv h1.symm
          · exact hwu h2
        · rcases hcp_eq v w v w' hcase with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hne_ww' h2
          · exact hw'v h1.symm
  unfold commonNeighborPairs
  apply haux
  · exact nodup_filter _ (List.nodup_finRange n)
  · intro w hw
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hw
    exact hw

end KStrongThresholdCert
