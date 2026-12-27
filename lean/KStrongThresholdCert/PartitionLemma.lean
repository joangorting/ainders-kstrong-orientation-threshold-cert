/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Dense 3-Cluster Expansion Partition Lemma (Lemma P, K = 3000):
  Every n-vertex simple graph G (n >= 15,000,000) with minimum degree >= 0.32 n
  admits a partition V(G) = U_0 ⊔ ... ⊔ U_{r-1} (1 <= r <= 3) such that:
    1. |U_i| >= 0.30 n for all i < r, and |E_cross| <= (r - 1) K n <= 2 K n;
    2. d_{G[U_i]}(v) >= 0.10 n for every i < r and v in U_i;
    3. For every i < r and W ⊂ U_i with 1 <= |W| <= |U_i|/2:
       - if |W| < 0.07 n: e_{G[U_i]}(W, U_i \ W) >= 0.03 n |W|;
       - if |W| >= 0.07 n: e_{G[U_i]}(W, U_i \ W) >= K n.
  Proved via strong induction on the strict nonnegative potential (3 - r) K n + |E_cross|.
-/
import KStrongThresholdCert.Digraph

namespace KStrongThresholdCert

/-- Partition expansion constant `K = 3000`. -/
def K_part : Nat := 3000

/-- A vertex partition of `Fin n` into `r ∈ {1, 2, 3}` parts labeled `0, ..., r - 1`. -/
structure ClusterPartition (n : Nat) where
  r : Nat
  part : Fin n → Fin 3
  hr1 : 1 ≤ r
  hr3 : r ≤ 3
  hvalid : ∀ v : Fin n, (part v).val < r

/-- Indicator function of cluster `i : Fin 3`. -/
def partSet {n : Nat} (P : ClusterPartition n) (i : Fin 3) : Fin n → Bool :=
  fun v => decide (P.part v = i)

/-- Number of unordered cross-cluster edges `{u, v}` (`u < v`, `part u ≠ part v`) in `G`. -/
def crossEdgesG {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) : Nat :=
  sumFin n (fun u => countFin (fun v => decide (u.val < v.val) && decide (P.part u ≠ P.part v) && G.adj u v))

/-- Ordered cross-cluster pairs `(u, v)` (`part u ≠ part v`, `G.adj u v`). -/
def orderedCrossG {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) : Nat :=
  sumFin n (fun u => countFin (fun v => decide (P.part u ≠ P.part v) && G.adj u v))

/-- Handshaking for cross edges: `orderedCrossG G P = 2 * crossEdgesG G P`. -/
theorem orderedCrossG_eq_two_mul_crossEdgesG {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) :
    orderedCrossG G P = 2 * crossEdgesG G P := by
  unfold orderedCrossG crossEdgesG
  have hlt : sumFin n (fun u => countFin (fun v => decide (u.val < v.val) && decide (P.part u ≠ P.part v) && G.adj u v)) =
             sumFin n (fun u => countFin (fun v => decide (v.val < u.val) && decide (P.part u ≠ P.part v) && G.adj u v)) := by
    have hrew : ∀ (cmp : Fin n → Fin n → Bool) (u : Fin n),
        countFin (fun v => cmp u v && decide (P.part u ≠ P.part v) && G.adj u v) =
        sumFin n (fun v => if cmp u v && decide (P.part u ≠ P.part v) && G.adj u v then 1 else 0) :=
      fun cmp u => (sumFin_eq_countFin _).symm
    rw [sumFin_congr _ _ (hrew (fun u v => decide (u.val < v.val))),
        sumFin_congr _ _ (hrew (fun u v => decide (v.val < u.val))),
        sumFin_comm]
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    rw [G.symm v u]
    have hne_sym : decide (P.part v ≠ P.part u) = decide (P.part u ≠ P.part v) := by
      by_cases h : P.part u = P.part v
      · simp [h]
      · have h' : P.part v ≠ P.part u := Ne.symm h
        simp [h, h']
    rw [hne_sym]
  rw [Nat.two_mul]
  conv => rhs; arg 2; rw [hlt]
  rw [← sumFin_add]
  apply sumFin_congr
  intro u
  rw [countFin_disjoint_add]
  · apply countFin_congr
    intro v
    by_cases huv : u = v
    · subst huv; simp [G.loopless u]
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have h2' : ¬ (v.val < u.val) := by omega
        simp [h1, h2']
      · have h1' : ¬ (u.val < v.val) := by omega
        simp [h1', h2]
  · intro v h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- Every edge leaving a single cluster `partSet P i` corresponds uniquely to an unordered cross edge,
    so `edgesBetweenG G (partSet P i) (!partSet P i) ≤ crossEdgesG G P`. -/
theorem part_boundary_le_crossEdgesG {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) (i : Fin 3) :
    edgesBetweenG G (partSet P i) (fun v => !partSet P i v) ≤ crossEdgesG G P := by
  -- Every ordered pair (u, v) with u ∈ U_i, v ∉ U_i corresponds uniquely to unordered pair {u, v} with u' < v':
  -- split into u < v and v < u!
  have hsplit : edgesBetweenG G (partSet P i) (fun v => !partSet P i v) =
      sumFin n (fun u => if partSet P i u then
        countFin (fun v => decide (u.val < v.val) && !partSet P i v && G.adj u v) else 0) +
      sumFin n (fun u => if partSet P i u then
        countFin (fun v => decide (v.val < u.val) && !partSet P i v && G.adj u v) else 0) := by
    unfold edgesBetweenG
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    cases hu : partSet P i u
    · simp
    · simp only [ite_true]
      rw [countFin_disjoint_add]
      · apply countFin_congr; intro v
        by_cases huv : u = v
        · subst huv; simp [G.loopless u]
        · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne with h1 | h2
          · have h2' : ¬ (v.val < u.val) := by omega
            simp [h1, h2']
          · have h1' : ¬ (u.val < v.val) := by omega
            simp [h1', h2]
      · intro v h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  -- Swap the second sum so u' < v' with u' ∉ U_i, v' ∈ U_i:
  have hswap : sumFin n (fun u => if partSet P i u then
        countFin (fun v => decide (v.val < u.val) && !partSet P i v && G.adj u v) else 0) =
      sumFin n (fun u => if !partSet P i u then
        countFin (fun v => decide (u.val < v.val) && partSet P i v && G.adj u v) else 0) := by
    have h1 : ∀ u, (if partSet P i u then
        countFin (fun v => decide (v.val < u.val) && !partSet P i v && G.adj u v) else 0) =
        sumFin n (fun v => if partSet P i u && decide (v.val < u.val) && !partSet P i v && G.adj u v then 1 else 0) := by
      intro u; rw [← sumFin_eq_countFin]
      cases hu : partSet P i u
      · simp; rw [sumFin_const]; simp
      · simp only [ite_true]; apply sumFin_congr; intro v; cases decide (v.val < u.val) <;> cases partSet P i v <;> simp
    have h2 : ∀ u, (if !partSet P i u then
        countFin (fun v => decide (u.val < v.val) && partSet P i v && G.adj u v) else 0) =
        sumFin n (fun v => if !partSet P i u && decide (u.val < v.val) && partSet P i v && G.adj u v then 1 else 0) := by
      intro u; rw [← sumFin_eq_countFin]
      cases hu : partSet P i u
      · simp only [Bool.not_false, ite_true]; apply sumFin_congr; intro v; cases decide (u.val < v.val) <;> cases partSet P i v <;> simp
      · simp; rw [sumFin_const]; simp
    rw [sumFin_congr _ _ h1, sumFin_congr _ _ h2, sumFin_comm]
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    rw [G.symm v u]
    cases partSet P i u <;> cases partSet P i v <;> cases decide (u.val < v.val) <;> cases G.adj u v <;> rfl
  rw [hsplit, hswap, ← sumFin_add]
  unfold crossEdgesG
  apply sumFin_mono
  intro u
  cases hu : partSet P i u
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
    apply countFin_mono; intro v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
    intro heq
    have hv' : P.part v = i := by simp [partSet] at hv; exact hv.1.2
    have hu' : P.part u = i := heq.trans hv'
    simp [partSet, hu'] at hu
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
    apply countFin_mono; intro v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv ⊢
    refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
    intro heq
    have hu' : P.part u = i := by simp [partSet] at hu; exact hu
    have hv' : P.part v = i := heq.symm.trans hu'
    simp [partSet, hv'] at hv

/-- Core density lower bound for any subset `X` with bounded outgoing edges:
    if `δ(G) ≥ 0.32 n` and `edgesBetweenG G X (!X) ≤ B`, then
    `32 * n * |X| ≤ 100 * (|X| * (|X| - 1) + B)`. -/
theorem subset_size_quadratic_bound {n B : Nat} (G : SimpleGraph n)
    (hmin : ∀ v : Fin n, 32 * n ≤ 100 * gDeg G v)
    (X : Fin n → Bool) (hB : edgesBetweenG G X (fun v => !X v) ≤ B) :
    32 * n * countFin X ≤ 100 * (countFin X * (countFin X - 1) + B) := by
  have hsum_deg : 32 * n * countFin X ≤ 100 * sumFin n (fun u => if X u then gDeg G u else 0) := by
    have h1 : 32 * n * countFin X = sumFin n (fun u => if X u then 32 * n else 0) := by
      have e : sumFin n (fun u => if X u then 32 * n else 0) =
               sumFin n (fun u => (if X u then 1 else 0) * (32 * n)) :=
        sumFin_congr _ _ (fun u => by cases X u <;> simp)
      rw [e, sumFin_mul_right, sumFin_eq_countFin, Nat.mul_comm]
    rw [h1, ← sumFin_mul_left]
    apply sumFin_mono
    intro u
    cases hu : X u
    · simp
    · simp [hmin u]
  have hsplit : sumFin n (fun u => if X u then gDeg G u else 0) =
      edgesBetweenG G X X + edgesBetweenG G X (fun v => !X v) := by
    unfold edgesBetweenG
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    cases hu : X u
    · simp
    · simp only [ite_true]
      unfold gDeg
      rw [countFin_disjoint_add]
      · apply countFin_congr; intro v; cases X v <;> cases G.adj u v <;> rfl
      · intro v h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; rw [h.1.1] at h; exact Bool.noConfusion h.2.1
  have hint_le : edgesBetweenG G X X ≤ countFin X * (countFin X - 1) := by
    unfold edgesBetweenG
    calc sumFin n (fun u => if X u then countFin (fun v => X v && G.adj u v) else 0)
        ≤ sumFin n (fun u => if X u then countFin X - 1 else 0) := by
          apply sumFin_mono; intro u
          cases hu : X u
          · simp
          · simp only [ite_true]
            have he := countFin_erase_single X u hu
            have hm : countFin (fun v => X v && G.adj u v) ≤ countFin (fun v => X v && decide (v ≠ u)) := by
              apply countFin_mono; intro v hv; simp at hv
              have hne : v ≠ u := fun h => by subst h; rw [G.loopless v] at hv; exact Bool.noConfusion hv.2
              simp [hv.1, hne]
            omega
      _ = countFin X * (countFin X - 1) := by
          have e : sumFin n (fun u => if X u then countFin X - 1 else 0) =
                   sumFin n (fun u => (if X u then 1 else 0) * (countFin X - 1)) :=
            sumFin_congr _ _ (fun u => by cases X u <;> simp)
          rw [e, sumFin_mul_right, sumFin_eq_countFin]
  omega

/-- Consequence: for `n ≥ 15,000,000`, any subset `X` with `|X| ≥ 0.07 n` and `edgesBetweenG G X (!X) ≤ 3 K n`
    must automatically satisfy `|X| > 0.31 n` (in `Nat`: `31 * n < 100 * |X|`). -/
theorem subset_size_boost {n : Nat} (G : SimpleGraph n) (hn : 15000000 ≤ n)
    (hmin : ∀ v : Fin n, 32 * n ≤ 100 * gDeg G v)
    (X : Fin n → Bool) (h07 : 7 * n ≤ 100 * countFin X)
    (hB : edgesBetweenG G X (fun v => !X v) ≤ 3 * K_part * n) :
    31 * n < 100 * countFin X := by
  have hq := subset_size_quadratic_bound G hmin X hB
  -- Suppose for contradiction 100 * |X| ≤ 31 * n.
  rcases Nat.lt_or_ge (31 * n) (100 * countFin X) with hgt | hle
  · exact hgt
  · exfalso
    -- 100 * x * (x - 1) ≤ 100 * x * x = (100 * x) * x ≤ 31 * n * x
    have hmul : 100 * (countFin X * (countFin X - 1)) ≤ 31 * n * countFin X := by
      have h1 : countFin X * (countFin X - 1) ≤ countFin X * countFin X :=
        Nat.mul_le_mul_left (countFin X) (Nat.sub_le _ _)
      have h2 : 100 * (countFin X * countFin X) = (100 * countFin X) * countFin X :=
        (Nat.mul_assoc 100 (countFin X) (countFin X)).symm
      have h3 : (100 * countFin X) * countFin X ≤ (31 * n) * countFin X :=
        Nat.mul_le_mul_right (countFin X) hle
      have h4 : 100 * (countFin X * (countFin X - 1)) ≤ 100 * (countFin X * countFin X) :=
        Nat.mul_le_mul_left 100 h1
      omega
    -- Hence n * countFin X ≤ 100 * 3 * K_part * n = 900000 * n, so countFin X ≤ 900000!
    have hnx : n * countFin X ≤ (100 * (3 * K_part)) * n := by
      have hmul_eq : 100 * (3 * K_part * n) = (100 * (3 * K_part)) * n :=
        (Nat.mul_assoc 100 (3 * K_part) n).symm
      have hdiff : 32 * n * countFin X = 31 * n * countFin X + n * countFin X := by
        have e1 : 32 * n * countFin X = (31 + 1) * (n * countFin X) := by
          rw [Nat.mul_assoc]
        rw [e1, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
      omega
    have hx_le : countFin X ≤ 100 * (3 * K_part) := by
      have hpos : 0 < n := by omega
      have hcomm : countFin X * n ≤ (100 * (3 * K_part)) * n := by
        rw [Nat.mul_comm]; exact hnx
      exact Nat.le_of_mul_le_mul_right hcomm hpos
    unfold K_part at hx_le
    omega

/-- Invariant maintained during potential minimization in Lemma P. -/
def PartitionInvariant {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) : Prop :=
  crossEdgesG G P ≤ (P.r - 1) * K_part * n ∧
  ∀ i : Fin 3, i.val < P.r → 3 * n ≤ 10 * countFin (partSet P i)

/-- Strict nonnegative potential `(3 - r) * K_part * n + crossEdgesG G P`. -/
def partitionPotential {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) : Nat :=
  (3 - P.r) * K_part * n + crossEdgesG G P

/-- Reassigning a single vertex `v` from `i = P.part v` to `j` strictly decreases `crossEdgesG`
    whenever `d_{U_i}(v) < d_{U_j}(v)`. -/
def reassignPartition {n : Nat} (P : ClusterPartition n) (v : Fin n) (j : Fin 3) (hj : j.val < P.r) :
    ClusterPartition n where
  r := P.r
  part x := if x = v then j else P.part x
  hr1 := P.hr1
  hr3 := P.hr3
  hvalid x := by
    by_cases hxv : x = v
    · simp [hxv, hj]
    · simp [hxv, P.hvalid x]

theorem orderedCrossG_reassign {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n)
    (v : Fin n) (j : Fin 3) (hj : j.val < P.r) :
    orderedCrossG G (reassignPartition P v j hj) +
      2 * countFin (fun w => decide (P.part w = j) && G.adj v w) =
    orderedCrossG G P +
      2 * countFin (fun w => decide (P.part w = P.part v) && G.adj v w) := by
  let P' := reassignPartition P v j hj
  -- Expand `orderedCrossG` as a double sum over `(u, w)` and isolate pairs incident to `v`.
  have hdouble : ∀ (Q : ClusterPartition n),
      orderedCrossG G Q =
      sumFin n (fun u => sumFin n (fun w => if decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0)) := by
    intro Q; unfold orderedCrossG
    exact sumFin_congr _ _ (fun u => (sumFin_eq_countFin _).symm)
  -- For any u, w: only pairs with u = v or w = v (exclusively, since G.loopless v) change!
  have hsplit_Q : ∀ (Q : ClusterPartition n),
      orderedCrossG G Q =
      sumFin n (fun u => if decide (u ≠ v) then
        sumFin n (fun w => if decide (w ≠ v) && decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) +
      2 * countFin (fun w => decide (Q.part v ≠ Q.part w) && G.adj v w) := by
    intro Q
    rw [hdouble Q]
    -- Split outer sum at u = v:
    have hout : ∀ f : Fin n → Nat, sumFin n f = f v + sumFin n (fun u => if decide (u ≠ v) then f u else 0) := by
      intro f
      have h1 := sumFin_split_bool (fun u => decide (u = v)) f
      have h2 : sumFin n (fun u => if decide (u = v) then f u else 0) = f v := by
        have e : sumFin n (fun u => if decide (u = v) then f u else 0) =
                 sumFin n (fun u => if u = v then f u else 0) :=
          sumFin_congr _ _ (fun u => by by_cases h : u = v <;> simp [h])
        rw [e, sumFin_single v f]
      have h3 : sumFin n (fun u => if !decide (u = v) then f u else 0) =
                sumFin n (fun u => if decide (u ≠ v) then f u else 0) :=
        sumFin_congr _ _ (fun u => by by_cases h : u = v <;> simp [h])
      omega
    rw [hout]
    have hfv : sumFin n (fun w => if decide (Q.part v ≠ Q.part w) && G.adj v w then 1 else 0) =
        countFin (fun w => decide (Q.part v ≠ Q.part w) && G.adj v w) :=
      sumFin_eq_countFin _
    rw [hfv]
    -- Split inner sum for u ≠ v at w = v:
    have hin : sumFin n (fun u => if decide (u ≠ v) then
        sumFin n (fun w => if decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) =
      sumFin n (fun u => if decide (u ≠ v) then
        sumFin n (fun w => if decide (w ≠ v) && decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) +
      countFin (fun u => decide (Q.part v ≠ Q.part u) && G.adj v u) := by
      have hstep : ∀ u : Fin n,
          (if decide (u ≠ v) then sumFin n (fun w => if decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) =
          (if decide (u ≠ v) then sumFin n (fun w => if decide (w ≠ v) && decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) +
          (if decide (Q.part v ≠ Q.part u) && G.adj v u then 1 else 0) := by
        intro u
        by_cases huv : u = v
        · subst huv; simp [G.loopless u]
        · simp only [decide_eq_true huv, ite_true]
          rw [hout]
          have h1 : (if decide (Q.part u ≠ Q.part v) && G.adj u v then 1 else 0) =
                    (if decide (Q.part v ≠ Q.part u) && G.adj v u then 1 else 0) := by
            rw [G.symm u v]
            by_cases hq : Q.part u = Q.part v
            · simp [hq]
            · have hq' : Q.part v ≠ Q.part u := Ne.symm hq
              simp [hq, hq']
          have h2 : sumFin n (fun w => if decide (w ≠ v) then
                (if decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) else 0) =
              sumFin n (fun w => if decide (w ≠ v) && decide (Q.part u ≠ Q.part w) && G.adj u w then 1 else 0) :=
            sumFin_congr _ _ (fun w => by by_cases hw : w = v <;> simp [hw])
          rw [h1, h2, Nat.add_comm]
      rw [sumFin_congr _ _ hstep, sumFin_add, sumFin_eq_countFin]
    rw [hin]
    omega
  rw [hsplit_Q P', hsplit_Q P]
  have hsame : sumFin n (fun u => if decide (u ≠ v) then
      sumFin n (fun w => if decide (w ≠ v) && decide (P'.part u ≠ P'.part w) && G.adj u w then 1 else 0) else 0) =
    sumFin n (fun u => if decide (u ≠ v) then
      sumFin n (fun w => if decide (w ≠ v) && decide (P.part u ≠ P.part w) && G.adj u w then 1 else 0) else 0) := by
    apply sumFin_congr; intro u
    by_cases huv : u = v
    · simp [huv]
    · simp only [decide_eq_true huv, ite_true]
      apply sumFin_congr; intro w
      by_cases hwv : w = v
      · simp [hwv]
      · simp [P', reassignPartition, huv, hwv]
  -- For any cluster label c, countFin (part w ≠ c && adj v w) + countFin (part w = c && adj v w) = gDeg G v
  have hdeg_split : ∀ (Q : ClusterPartition n) (c : Fin 3),
      countFin (fun w => decide (c ≠ Q.part w) && G.adj v w) +
      countFin (fun w => decide (Q.part w = c) && G.adj v w) = gDeg G v := by
    intro Q c
    unfold gDeg
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w
      by_cases h : Q.part w = c
      · simp [h]
      · have h' : c ≠ Q.part w := Ne.symm h
        simp [h, h']
    · intro w ⟨h1, h2⟩
      simp at h1 h2
      exact h1.1 h2.1.symm
  have hP'v : P'.part v = j := by simp [P', reassignPartition]
  have hP'eq : countFin (fun w => decide (P'.part w = j) && G.adj v w) =
      countFin (fun w => decide (P.part w = j) && G.adj v w) := by
    apply countFin_congr; intro w
    by_cases hwv : w = v
    · subst hwv; simp [G.loopless w]
    · simp [P', reassignPartition, hwv]
  have hs1 := hdeg_split P' j
  rw [hP'eq] at hs1
  have hs2 := hdeg_split P (P.part v)
  rw [hP'v, hsame]
  omega

theorem crossEdgesG_reassign_lt {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n)
    (v : Fin n) (j : Fin 3) (hj : j.val < P.r)
    (himp : countFin (fun w => decide (P.part w = P.part v) && G.adj v w) <
            countFin (fun w => decide (P.part w = j) && G.adj v w)) :
    crossEdgesG G (reassignPartition P v j hj) < crossEdgesG G P := by
  have h1 := orderedCrossG_reassign G P v j hj
  have h2 := orderedCrossG_eq_two_mul_crossEdgesG G P
  have h3 := orderedCrossG_eq_two_mul_crossEdgesG G (reassignPartition P v j hj)
  omega

/-- Splitting cluster `i` along a cut `W ⊂ U_i` when `P.r ≤ 2`:
    creates a new cluster at index `P.r` (which is `< 3`). -/
def splitPartition {n : Nat} (P : ClusterPartition n) (hr2 : P.r ≤ 2)
    (i : Fin 3) (W : Fin n → Bool) : ClusterPartition n where
  r := P.r + 1
  part x := if P.part x = i ∧ W x = true then ⟨P.r, by omega⟩ else P.part x
  hr1 := by omega
  hr3 := by omega
  hvalid x := by
    by_cases h : P.part x = i ∧ W x = true
    · simp [h]
    · simp only [h, ite_false]; have := P.hvalid x; omega

theorem crossEdgesG_split {n : Nat} (G : SimpleGraph n) (P : ClusterPartition n) (hr2 : P.r ≤ 2)
    (i : Fin 3) (W : Fin n → Bool) (hWU : ∀ v, W v = true → P.part v = i) :
    crossEdgesG G (splitPartition P hr2 i W) =
    crossEdgesG G P + edgesBetweenG G W (fun v => partSet P i v && !W v) := by
  -- Prove via orderedCrossG = 2 * crossEdgesG:
  have hord : orderedCrossG G (splitPartition P hr2 i W) =
      orderedCrossG G P + 2 * edgesBetweenG G W (fun v => partSet P i v && !W v) := by
    let P' := splitPartition P hr2 i W
    have hnew_ne : ∀ x : Fin n, P.part x ≠ ⟨P.r, by omega⟩ := by
      intro x h
      have h1 := P.hvalid x
      have h2 : (P.part x).val = P.r := congrArg Fin.val h
      omega
    have hpart_W : ∀ x : Fin n, P'.part x = if W x then ⟨P.r, by omega⟩ else P.part x := by
      intro x
      change (if P.part x = i ∧ W x = true then ⟨P.r, by omega⟩ else P.part x) = _
      cases hw : W x
      · simp
      · simp [hWU x hw]
    -- Two vertices u, v have P'.part u ≠ P'.part v iff
    --   (P.part u ≠ P.part v) OR (u ∈ W ∧ v ∈ U_i \ W) OR (v ∈ W ∧ u ∈ U_i \ W) (all pairwise disjoint!).
    have hper : ∀ u : Fin n,
        countFin (fun v => decide (P'.part u ≠ P'.part v) && G.adj u v) =
        countFin (fun v => decide (P.part u ≠ P.part v) && G.adj u v) +
        (if W u then countFin (fun v => (partSet P i v && !W v) && G.adj u v) else 0) +
        (if partSet P i u && !W u then countFin (fun v => W v && G.adj u v) else 0) := by
      intro u
      have h1 : countFin (fun v => decide (P.part u ≠ P.part v) && G.adj u v) +
          (if W u then countFin (fun v => (partSet P i v && !W v) && G.adj u v) else 0) =
          countFin (fun v => (decide (P.part u ≠ P.part v) || (W u && partSet P i v && !W v)) && G.adj u v) := by
        cases hwu : W u
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Bool.false_and, Bool.or_false]
        · simp only [ite_true]
          rw [countFin_disjoint_add]
          · apply countFin_congr; intro v; cases decide (P.part u ≠ P.part v) <;> cases partSet P i v <;> cases W v <;> cases G.adj u v <;> rfl
          · intro v ⟨a, b⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at a b
            have hu_i := hWU u hwu
            have hv_i : P.part v = i := by simp [partSet] at b; exact b.1.1
            exact a.1 (hu_i.trans hv_i.symm)
      have h2 : countFin (fun v => (decide (P.part u ≠ P.part v) || (W u && partSet P i v && !W v)) && G.adj u v) +
          (if partSet P i u && !W u then countFin (fun v => W v && G.adj u v) else 0) =
          countFin (fun v => decide (P'.part u ≠ P'.part v) && G.adj u v) := by
        cases hiu : partSet P i u && !W u
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          apply countFin_congr; intro v
          rw [hpart_W u, hpart_W v]
          cases hwu : W u
          · cases hwv : W v
            · simp
            · have hv_i : P.part v = i := hWU v hwv
              have hu_ne_i : P.part u ≠ i := by
                intro heq; simp [partSet, heq, hwu] at hiu
              have hne1 : P.part u ≠ P.part v := by rw [hv_i]; exact hu_ne_i
              have hne2 : P.part u ≠ ⟨P.r, by omega⟩ := hnew_ne u
              simp [hne1, hne2]
          · cases hwv : W v
            · simp only [ite_true, Bool.false_eq_true, ite_false, Bool.true_and, Bool.not_false, Bool.and_true]
              have hu_i := hWU u hwu
              have hne_new : (⟨P.r, by omega⟩ : Fin 3) ≠ P.part v := Ne.symm (hnew_ne v)
              by_cases hv_i : P.part v = i
              · rw [hv_i] at hne_new
                simp [hne_new, partSet, hv_i]
              · have hne_old : P.part u ≠ P.part v := by rw [hu_i]; exact Ne.symm hv_i
                simp [hne_new, hne_old]
            · simp only [ite_true, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
              have hu_i := hWU u hwu
              have hv_i := hWU v hwv
              simp [hu_i, hv_i]
        · simp only [ite_true]
          rw [countFin_disjoint_add]
          · apply countFin_congr; intro v
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hiu
            have hu_i : P.part u = i := by simp [partSet] at hiu; exact hiu.1
            have hwu : W u = false := hiu.2
            rw [hpart_W u, hpart_W v, hwu]
            cases hwv : W v
            · simp
            · have hv_i := hWU v hwv
              have hne_new : i ≠ ⟨P.r, by omega⟩ := by rw [← hu_i]; exact hnew_ne u
              simp [hu_i, hv_i, hne_new]
          · intro v ⟨a, b⟩
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at a b hiu
            have hu_i : P.part u = i := by simp [partSet] at hiu; exact hiu.1
            have hv_i := hWU v b.1
            rcases a.1 with hne | hW
            · exact hne (hu_i.trans hv_i.symm)
            · rw [hiu.2] at hW; simp at hW
      omega
    unfold orderedCrossG
    rw [sumFin_congr _ _ hper, sumFin_add, sumFin_add]
    have hE1 : (sumFin n fun u => if W u = true then countFin fun v => (partSet P i v && !W v) && G.adj u v else 0) =
               edgesBetweenG G W (fun v => partSet P i v && !W v) := rfl
    have hE2 : (sumFin n fun u => if (partSet P i u && !W u) = true then countFin fun v => W v && G.adj u v else 0) =
               edgesBetweenG G (fun v => partSet P i v && !W v) W := rfl
    rw [hE1, hE2, edgesBetweenG_symm G (fun v => partSet P i v && !W v) W]
    omega
  have h1 := orderedCrossG_eq_two_mul_crossEdgesG G P
  have h2 := orderedCrossG_eq_two_mul_crossEdgesG G (splitPartition P hr2 i W)
  omega

/-- Auxiliary: if `r = 3` and some part `U_i` has a split `W` with `|W|, |U_i \ W| ≥ 0.07 n` and
    `e_{G[U_i]}(W, U_i \ W) < K n`, then we get 4 disjoint subsets each `> 0.31 n`, contradiction! -/
theorem no_split_when_r_eq_3 {n : Nat} (G : SimpleGraph n) (hn : 15000000 ≤ n)
    (hmin : ∀ v : Fin n, 32 * n ≤ 100 * gDeg G v)
    (P : ClusterPartition n) (hinv : PartitionInvariant G P) (hr3 : P.r = 3)
    (i : Fin 3) (W : Fin n → Bool) (hWU : ∀ v, W v = true → P.part v = i)
    (hW1 : 7 * n ≤ 100 * countFin W)
    (hW2 : 7 * n ≤ 100 * countFin (fun v => partSet P i v && !W v))
    (hcut : edgesBetweenG G W (fun v => partSet P i v && !W v) < K_part * n) : False := by
  -- Boundary of W in G is <= boundary of U_i in G + e_{G[U_i]}(W, U_i \ W) <= 2*K*n + K*n = 3*K*n!
  have hbound_sub : ∀ (X : Fin n → Bool), (∀ v, X v = true → P.part v = i) →
      edgesBetweenG G X (fun v => !X v) ≤
      edgesBetweenG G (partSet P i) (fun v => !partSet P i v) +
      edgesBetweenG G X (fun v => partSet P i v && !X v) := by
    intro X hXU
    unfold edgesBetweenG
    rw [← sumFin_add]
    apply sumFin_mono; intro u
    cases hxu : X u
    · simp
    · have hui : partSet P i u = true := by simp [partSet, hXU u hxu]
      simp only [hui, ite_true]
      rw [countFin_disjoint_add]
      · apply countFin_mono; intro v hv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
        cases hvi : partSet P i v
        · simp [hv.2]
        · simp [hv.1, hv.2]
      · intro v ⟨a, b⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at a b
        rw [b.1.1] at a; exact Bool.noConfusion a.1
  have hUi_cross : edgesBetweenG G (partSet P i) (fun v => !partSet P i v) ≤ 2 * K_part * n := by
    have h1 := part_boundary_le_crossEdgesG G P i
    have h2 := hinv.1
    rw [hr3] at h2
    unfold K_part at h2 ⊢
    omega
  have hW_big : 31 * n < 100 * countFin W := by
    apply subset_size_boost G hn hmin W hW1
    have := hbound_sub W hWU
    unfold K_part at hUi_cross hcut ⊢
    omega
  let Wc : Fin n → Bool := fun v => partSet P i v && !W v
  have hWc_sub : ∀ v, Wc v = true → P.part v = i := by
    intro v hv; simp [Wc, partSet] at hv; exact hv.1
  have hWc_cut : edgesBetweenG G Wc (fun v => partSet P i v && !Wc v) =
      edgesBetweenG G W (fun v => partSet P i v && !W v) := by
    have heq : (fun v => partSet P i v && !Wc v) = W := by
      funext v
      unfold Wc
      cases hw : W v
      · cases partSet P i v <;> rfl
      · simp [partSet, hWU v hw]
    rw [heq, edgesBetweenG_symm]
  have hWc_big : 31 * n < 100 * countFin Wc := by
    apply subset_size_boost G hn hmin Wc hW2
    have := hbound_sub Wc hWc_sub
    rw [hWc_cut] at this
    unfold K_part at hUi_cross hcut ⊢
    omega
  -- Sum of sizes of U_0, U_1, U_2 equals n, and |U_i| = |W| + |Wc| > 0.62 n,
  -- while the other two parts each have size >= 0.30 n (total >= 0.60 n), so total > 1.22 n > n!
  have hUi_eq : countFin (partSet P i) = countFin W + countFin Wc := by
    have h1 := countFin_and_add_and_not (partSet P i) W
    have h2 : countFin (fun v => partSet P i v && W v) = countFin W :=
      countFin_congr _ _ (fun v => by
        cases hw : W v
        · simp
        · simp [partSet, hWU v hw])
    change countFin (fun v => partSet P i v && W v) + countFin Wc = countFin (partSet P i) at h1
    omega
  have hsum3 : countFin (partSet P ⟨0, by omega⟩) + countFin (partSet P ⟨1, by omega⟩) +
               countFin (partSet P ⟨2, by omega⟩) = n := by
    have h01 : countFin (partSet P ⟨0, by omega⟩) + countFin (partSet P ⟨1, by omega⟩) =
        countFin (fun v => partSet P ⟨0, by omega⟩ v || partSet P ⟨1, by omega⟩ v) :=
      countFin_disjoint_add _ _ (fun v ⟨a, b⟩ => by
        simp [partSet] at a b; rw [a] at b; exact absurd (congrArg Fin.val b) (by decide))
    have h012 : countFin (fun v => partSet P ⟨0, by omega⟩ v || partSet P ⟨1, by omega⟩ v) +
        countFin (partSet P ⟨2, by omega⟩) =
        countFin (fun v => (partSet P ⟨0, by omega⟩ v || partSet P ⟨1, by omega⟩ v) || partSet P ⟨2, by omega⟩ v) :=
      countFin_disjoint_add _ _ (fun v ⟨a, b⟩ => by
        simp [partSet] at a b
        rcases a with h | h <;> (rw [h] at b; exact absurd (congrArg Fin.val b) (by decide)))
    have hall : countFin (fun v => (partSet P ⟨0, by omega⟩ v || partSet P ⟨1, by omega⟩ v) || partSet P ⟨2, by omega⟩ v) = n := by
      calc _ = countFin (fun _ : Fin n => true) := by
            apply countFin_congr; intro v
            have hv := (P.part v).isLt
            match hp : P.part v with
            | ⟨0, _⟩ => simp [partSet, hp]
            | ⟨1, _⟩ => simp [partSet, hp]
            | ⟨2, _⟩ => simp [partSet, hp]
        _ = n := countFin_true n
    omega
  have h0 := hinv.2 ⟨0, by omega⟩ (by omega)
  have h1 := hinv.2 ⟨1, by omega⟩ (by omega)
  have h2 := hinv.2 ⟨2, by omega⟩ (by omega)
  have hi_cases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
    have := i.isLt
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi_cases with h | h | h <;> (rw [h] at hUi_eq; omega)

/-- **Lemma P (Dense 3-Cluster Expansion Partition Lemma):**
    Proved by strong induction on `partitionPotential G P = (3 - P.r) * K_part * n + crossEdgesG G P`. -/
theorem partition_lemma {n : Nat} (G : SimpleGraph n) (hn : 15000000 ≤ n)
    (hmin : ∀ v : Fin n, 32 * n ≤ 100 * gDeg G v) :
    ∃ P : ClusterPartition n,
      PartitionInvariant G P ∧
      (∀ (i : Fin 3), i.val < P.r → ∀ v : Fin n, P.part v = i →
        n ≤ 10 * countFin (fun w => decide (P.part w = i) && G.adj v w)) ∧
      (∀ (i : Fin 3), i.val < P.r → ∀ W : Fin n → Bool,
        (∀ v, W v = true → P.part v = i) →
        1 ≤ countFin W → 2 * countFin W ≤ countFin (partSet P i) →
        (100 * countFin W < 7 * n →
          3 * n * countFin W ≤ 100 * edgesBetweenG G W (fun v => partSet P i v && !W v)) ∧
        (7 * n ≤ 100 * countFin W →
          K_part * n ≤ edgesBetweenG G W (fun v => partSet P i v && !W v))) := by
  -- Strong induction on the exact potential `Φ = partitionPotential G P`:
  suffices hind : ∀ Φ : Nat, ∀ P : ClusterPartition n,
      PartitionInvariant G P → partitionPotential G P = Φ →
      ∃ Q : ClusterPartition n,
        PartitionInvariant G Q ∧
        (∀ (i : Fin 3), i.val < Q.r → ∀ v : Fin n, Q.part v = i →
          n ≤ 10 * countFin (fun w => decide (Q.part w = i) && G.adj v w)) ∧
        (∀ (i : Fin 3), i.val < Q.r → ∀ W : Fin n → Bool,
          (∀ v, W v = true → Q.part v = i) →
          1 ≤ countFin W → 2 * countFin W ≤ countFin (partSet Q i) →
          (100 * countFin W < 7 * n →
            3 * n * countFin W ≤ 100 * edgesBetweenG G W (fun v => partSet Q i v && !W v)) ∧
          (7 * n ≤ 100 * countFin W →
            K_part * n ≤ edgesBetweenG G W (fun v => partSet Q i v && !W v))) by
    -- Initial trivial 1-cluster partition P0:
    let P0 : ClusterPartition n := {
      r := 1
      part := fun _ => ⟨0, by omega⟩
      hr1 := Nat.le_refl 1
      hr3 := by omega
      hvalid := fun _ => Nat.zero_lt_one
    }
    have hinv0 : PartitionInvariant G P0 := by
      refine ⟨?_, ?_⟩
      · have h0 : crossEdgesG G P0 = 0 := by
          unfold crossEdgesG
          have : ∀ u : Fin n, countFin (fun v => decide (u.val < v.val) && decide (P0.part u ≠ P0.part v) && G.adj u v) = 0 := by
            intro u; rw [← countFin_false n]; apply countFin_congr; intro v; simp [P0]
          rw [sumFin_congr _ (fun _ => 0) this, sumFin_const]; simp
        omega
      · intro i hi
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.val = 0; change i.val < 1 at hi; omega)
        rw [hi0]
        have hall : countFin (partSet P0 ⟨0, by omega⟩) = n := by
          calc _ = countFin (fun _ : Fin n => true) := countFin_congr _ _ (fun _ => by simp [partSet, P0])
            _ = n := countFin_true n
        omega
    exact hind (partitionPotential G P0) P0 hinv0 rfl
  intro Φ
  refine Nat.strongRecOn Φ ?_
  intro Φ ih P hinv hΦ
  -- Case 1: Check if Op 2 (Reassign) applies:
  by_cases hOp2 : ∃ (v : Fin n) (j : Fin 3), j.val < P.r ∧
      10 * countFin (fun w => decide (P.part w = P.part v) && G.adj v w) < n ∧
      countFin (fun w => decide (P.part w = P.part v) && G.adj v w) <
      countFin (fun w => decide (P.part w = j) && G.adj v w)
  · obtain ⟨v, j, hj, _, himp⟩ := hOp2
    let P' := reassignPartition P v j hj
    have hcross_lt : crossEdgesG G P' < crossEdgesG G P := crossEdgesG_reassign_lt G P v j hj himp
    have hpot_lt : partitionPotential G P' < Φ := by
      unfold partitionPotential at hΦ ⊢
      have hr_eq : P'.r = P.r := rfl
      rw [hr_eq]
      omega
    have hinv' : PartitionInvariant G P' := by
      refine ⟨by have := hinv.1; change crossEdgesG G P' ≤ (P.r - 1) * K_part * n; omega, ?_⟩
      intro k hk
      have hk_old : 3 * n ≤ 10 * countFin (partSet P k) := hinv.2 k hk
      -- |U'_k| ≥ |U_k| - 1 (at most vertex v left U_k)
      have hcard_ge : countFin (partSet P k) - 1 ≤ countFin (partSet P' k) := by
        have h1 : countFin (fun x => partSet P k x && decide (x ≠ v)) ≤ countFin (partSet P' k) := by
          apply countFin_mono; intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq, partSet] at hx ⊢
          simp [P', reassignPartition, hx.2, hx.1]
        by_cases hvk : partSet P k v = true
        · have he := countFin_erase_single (partSet P k) v hvk; omega
        · have heq : countFin (fun x => partSet P k x && decide (x ≠ v)) = countFin (partSet P k) := by
            apply countFin_congr; intro x
            by_cases hxv : x = v
            · subst hxv; cases h : partSet P k x
              · simp
              · exact False.elim (hvk h)
            · simp [hxv]
          omega
      have h07 : 7 * n ≤ 100 * countFin (partSet P' k) := by omega
      have hB : edgesBetweenG G (partSet P' k) (fun x => !partSet P' k x) ≤ 3 * K_part * n := by
        have h1 := part_boundary_le_crossEdgesG G P' k
        have h2 := hinv.1
        have h3 := P.hr3
        have h4 : (P.r - 1) * K_part * n ≤ 2 * K_part * n := by
          have : P.r - 1 ≤ 2 := by omega
          exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right K_part this)
        unfold K_part at h2 h4 ⊢
        omega
      have hboost := subset_size_boost G hn hmin (partSet P' k) h07 hB
      omega
    exact ih (partitionPotential G P') hpot_lt P' hinv' rfl
  · -- Op 2 does not apply: first deduce min internal degree >= 0.10 n for every vertex!
    have hdeg_in : ∀ (i : Fin 3), i.val < P.r → ∀ v : Fin n, P.part v = i →
        n ≤ 10 * countFin (fun w => decide (P.part w = i) && G.adj v w) := by
      intro i hi v hvi
      rcases Nat.lt_or_ge (10 * countFin (fun w => decide (P.part w = i) && G.adj v w)) n with hlt | hge
      · exfalso
        -- Sum of degrees of v into parts 0, 1, 2 equals gDeg G v >= 0.32 n
        have hsum_deg :
            countFin (fun w => decide (P.part w = ⟨0, by omega⟩) && G.adj v w) +
            countFin (fun w => decide (P.part w = ⟨1, by omega⟩) && G.adj v w) +
            countFin (fun w => decide (P.part w = ⟨2, by omega⟩) && G.adj v w) = gDeg G v := by
          have h01 := countFin_disjoint_add
            (fun w => decide (P.part w = ⟨0, by omega⟩) && G.adj v w)
            (fun w => decide (P.part w = ⟨1, by omega⟩) && G.adj v w)
            (fun w ⟨a, b⟩ => by simp at a b; rw [a.1] at b; exact absurd (congrArg Fin.val b.1) (by decide))
          have h012 := countFin_disjoint_add
            (fun w => (decide (P.part w = ⟨0, by omega⟩) && G.adj v w) || (decide (P.part w = ⟨1, by omega⟩) && G.adj v w))
            (fun w => decide (P.part w = ⟨2, by omega⟩) && G.adj v w)
            (fun w ⟨a, b⟩ => by
              simp at a b
              rcases a with a | a <;> (rw [a.1] at b; exact absurd (congrArg Fin.val b.1) (by decide)))
          have hall : countFin (fun w =>
              ((decide (P.part w = ⟨0, by omega⟩) && G.adj v w) || (decide (P.part w = ⟨1, by omega⟩) && G.adj v w)) ||
              (decide (P.part w = ⟨2, by omega⟩) && G.adj v w)) = gDeg G v := by
            unfold gDeg; apply countFin_congr; intro w
            match hp : P.part w with
            | ⟨0, _⟩ => cases G.adj v w <;> simp
            | ⟨1, _⟩ => cases G.adj v w <;> simp
            | ⟨2, _⟩ => cases G.adj v w <;> simp
          omega
        -- Any cluster j with j.val >= P.r has 0 neighbors of v
        have hzero_ge : ∀ j : Fin 3, P.r ≤ j.val →
            countFin (fun w => decide (P.part w = j) && G.adj v w) = 0 := by
          intro j hj
          rw [← countFin_false n]
          apply countFin_congr; intro w
          have hne : P.part w ≠ j := by
            intro h; have := P.hvalid w; have : (P.part w).val = j.val := congrArg Fin.val h; omega
          simp [hne]
        -- Therefore some j < P.r has 10 * d_j(v) >= n > 10 * d_i(v), triggering Op 2!
        have hdv := hmin v
        have hnot_j : ∀ j : Fin 3, j.val < P.r →
            countFin (fun w => decide (P.part w = j) && G.adj v w) ≤
            countFin (fun w => decide (P.part w = i) && G.adj v w) := by
          intro j hj
          rcases Nat.lt_or_ge
            (countFin (fun w => decide (P.part w = i) && G.adj v w))
            (countFin (fun w => decide (P.part w = j) && G.adj v w)) with hgt | hle
          · exfalso; apply hOp2; exact ⟨v, j, hj, by rw [hvi]; exact hlt, by rw [hvi]; exact hgt⟩
          · exact hle
        have hb0 : countFin (fun w => decide (P.part w = ⟨0, by omega⟩) && G.adj v w) ≤
            countFin (fun w => decide (P.part w = i) && G.adj v w) :=
          hnot_j ⟨0, by omega⟩ (by change 0 < P.r; have := P.hr1; omega)
        have hb1 : countFin (fun w => decide (P.part w = ⟨1, by omega⟩) && G.adj v w) ≤
            countFin (fun w => decide (P.part w = i) && G.adj v w) := by
          by_cases h1 : 1 < P.r
          · exact hnot_j ⟨1, by omega⟩ h1
          · rw [hzero_ge ⟨1, by omega⟩ (by change P.r ≤ 1; omega)]; exact Nat.zero_le _
        have hb2 : countFin (fun w => decide (P.part w = ⟨2, by omega⟩) && G.adj v w) ≤
            countFin (fun w => decide (P.part w = i) && G.adj v w) := by
          by_cases h2 : 2 < P.r
          · exact hnot_j ⟨2, by omega⟩ h2
          · rw [hzero_ge ⟨2, by omega⟩ (by change P.r ≤ 2; omega)]; exact Nat.zero_le _
        omega
      · exact hge
    -- Case 2: Check if Op 1 (Split) applies:
    by_cases hOp1 : ∃ (i : Fin 3) (W : Fin n → Bool), i.val < P.r ∧
        (∀ v, W v = true → P.part v = i) ∧
        7 * n ≤ 100 * countFin W ∧
        7 * n ≤ 100 * countFin (fun v => partSet P i v && !W v) ∧
        edgesBetweenG G W (fun v => partSet P i v && !W v) < K_part * n
    · obtain ⟨i, W, hi, hWU, hW1, hW2, hcut⟩ := hOp1
      have hr2 : P.r ≤ 2 := by
        rcases Nat.lt_or_ge P.r 3 with hlt | hge
        · omega
        · have hr3 : P.r = 3 := by have := P.hr3; omega
          exact False.elim (no_split_when_r_eq_3 G hn hmin P hinv hr3 i W hWU hW1 hW2 hcut)
      let P' := splitPartition P hr2 i W
      have hcross' : crossEdgesG G P' = crossEdgesG G P + edgesBetweenG G W (fun v => partSet P i v && !W v) :=
        crossEdgesG_split G P hr2 i W hWU
      have hpot_lt : partitionPotential G P' < Φ := by
        unfold partitionPotential at hΦ ⊢
        have hr_eq : P'.r = P.r + 1 := rfl
        rw [hr_eq]
        have h3eq : (3 - P.r) * K_part * n = (3 - (P.r + 1)) * K_part * n + K_part * n := by
          have : 3 - P.r = (3 - (P.r + 1)) + 1 := by omega
          conv => lhs; arg 1; arg 1; rw [this]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        omega
      have hinv' : PartitionInvariant G P' := by
        have hcross_le : crossEdgesG G P' ≤ (P'.r - 1) * K_part * n := by
          have h1 := hinv.1
          have hr_eq : P'.r = P.r + 1 := rfl
          have hmul : (P'.r - 1) * K_part * n = (P.r - 1) * K_part * n + K_part * n := by
            have : P'.r - 1 = (P.r - 1) + 1 := by have := P.hr1; omega
            conv => lhs; arg 1; arg 1; rw [this]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          omega
        refine ⟨hcross_le, ?_⟩
        intro k hk
        -- Every part k < P'.r has size >= 0.07 n (either W, U_i \ W, or unchanged U_k >= 0.30 n):
        have h07 : 7 * n ≤ 100 * countFin (partSet P' k) := by
          by_cases hk_new : k.val = P.r
          · have heq : countFin (partSet P' k) = countFin W := by
              apply countFin_congr; intro x
              unfold partSet P' splitPartition
              cases hw : W x
              · have hne : P.part x ≠ k := fun h => by
                  have := P.hvalid x; have : (P.part x).val = k.val := congrArg Fin.val h; omega
                simp [hw, hne]
              · have hk' : (⟨P.r, by omega⟩ : Fin 3) = k := Fin.ext (by change P.r = k.val; omega)
                simp [hw, hWU x hw, hk']
            omega
          · by_cases hk_i : k = i
            · subst hk_i
              have heq : countFin (partSet P' k) = countFin (fun x => partSet P k x && !W x) := by
                apply countFin_congr; intro x
                unfold partSet P' splitPartition
                cases hw : W x
                · simp [hw]
                · have hne : (⟨P.r, by omega⟩ : Fin 3) ≠ k := fun h => by
                    have : P.r = k.val := congrArg Fin.val h; omega
                  simp [hw, hWU x hw, hne]
              omega
            · have heq : countFin (partSet P' k) = countFin (partSet P k) := by
                apply countFin_congr; intro x
                unfold partSet P' splitPartition
                by_cases hxi : P.part x = i ∧ W x = true
                · have hne1 : (⟨P.r, by omega⟩ : Fin 3) ≠ k := fun h => by
                    have : P.r = k.val := congrArg Fin.val h; omega
                  have hne2 : i ≠ k := Ne.symm hk_i
                  simp [hxi, hne1, hne2]
                · simp [hxi]
              have hold := hinv.2 k (by have : P'.r = P.r + 1 := rfl; omega)
              omega
        have hB : edgesBetweenG G (partSet P' k) (fun x => !partSet P' k x) ≤ 3 * K_part * n := by
          have h1 := part_boundary_le_crossEdgesG G P' k
          have h2 : (P'.r - 1) * K_part * n ≤ 2 * K_part * n := by
            have : P'.r - 1 ≤ 2 := by have := P'.hr3; omega
            exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right K_part this)
          unfold K_part at hcross_le h2 ⊢
          omega
        have hboost := subset_size_boost G hn hmin (partSet P' k) h07 hB
        omega
      exact ih (partitionPotential G P') hpot_lt P' hinv' rfl
    · -- Neither Op 1 nor Op 2 applies: P satisfies all 3 conclusions of Lemma P!
      refine ⟨P, hinv, hdeg_in, ?_⟩
      intro i hi W hWU hWpos hWhalf
      refine ⟨?_, ?_⟩
      · -- Small W: 100 * |W| < 7 * n ==> every u ∈ W has >= 0.03 n neighbors in U_i \ W
        intro hWsmall
        have hper : ∀ u : Fin n,
            (if W u then 3 * n else 0) ≤
            (if W u then 100 * countFin (fun v => (partSet P i v && !W v) && G.adj u v) else 0) := by
          intro u
          cases hwu : W u
          · simp
          · simp only [ite_true]
            have hdu := hdeg_in i hi u (hWU u hwu)
            -- Split neighbors of u in U_i into W and U_i \ W
            have hsplit : countFin (fun v => decide (P.part v = i) && G.adj u v) =
                countFin (fun v => W v && G.adj u v) +
                countFin (fun v => (partSet P i v && !W v) && G.adj u v) := by
              rw [countFin_disjoint_add]
              · apply countFin_congr; intro v
                unfold partSet
                cases hwv : W v
                · simp
                · simp [hWU v hwv]
              · intro v ⟨a, b⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at a b
                rw [a.1] at b; exact Bool.noConfusion b.1.2
            have hWin : countFin (fun v => W v && G.adj u v) ≤ countFin W :=
              countFin_mono _ _ (fun v hv => by simp at hv; exact hv.1)
            omega
        have hsum := sumFin_mono _ _ hper
        have hL : sumFin n (fun u => if W u then 3 * n else 0) = 3 * n * countFin W := by
          have e : sumFin n (fun u => if W u then 3 * n else 0) =
                   sumFin n (fun u => (if W u then 1 else 0) * (3 * n)) :=
            sumFin_congr _ _ (fun u => by cases W u <;> simp)
          rw [e, sumFin_mul_right, sumFin_eq_countFin, Nat.mul_comm]
        have hR : sumFin n (fun u => if W u then 100 * countFin (fun v => (partSet P i v && !W v) && G.adj u v) else 0) =
            100 * edgesBetweenG G W (fun v => partSet P i v && !W v) := by
          unfold edgesBetweenG
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro u; cases W u <;> simp
        rw [hL, hR] at hsum
        exact hsum
      · -- Large W: 7 * n <= 100 * |W| and 2 * |W| <= |U_i| ==> |U_i \ W| >= 0.15 n >= 0.07 n ==> cut >= K n!
        intro hWlarge
        have hUi := hinv.2 i hi
        have hUi_split : countFin (partSet P i) = countFin W + countFin (fun v => partSet P i v && !W v) := by
          have h1 := countFin_and_add_and_not (partSet P i) W
          have h2 : countFin (fun v => partSet P i v && W v) = countFin W :=
            countFin_congr _ _ (fun v => by
              cases hw : W v
              · simp
              · simp [partSet, hWU v hw])
          omega
        have hW2 : 7 * n ≤ 100 * countFin (fun v => partSet P i v && !W v) := by omega
        rcases Nat.lt_or_ge (edgesBetweenG G W (fun v => partSet P i v && !W v)) (K_part * n) with hlt | hge
        · exact False.elim (hOp1 ⟨i, W, hi, hWU, hWlarge, hW2, hlt⟩)
        · exact hge

end KStrongThresholdCert
