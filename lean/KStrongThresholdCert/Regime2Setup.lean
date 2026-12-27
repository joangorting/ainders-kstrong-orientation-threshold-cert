/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Regime 2 Construction & Single-Event Tail Lemmas:
  1. Frozen partial orientation `frozenReg2`, reservoir subgraph `reservoirG`,
     and completed orientation `completeOrient` from cluster Hakimi orientations.
  2. Exact Event H cross-pool predicates and exact cluster cross-sum identity
     (paired with `eventH_count_lower` in `Regime2.lean` to derive `8^M ≤ n^6 * #H`).
  3. Individual tail lemmas on `Fin M → Fin 8`:
       - `reg2_frozen_cut_bound` (rate 5/8)
       - `reg2_pair_disagree_bound` (threshold 48, rate 55/64)
       - `reg2_hakimi_set_tails` (reservoir + Δ_1 + Δ_cross for both small and large W).
-/
import KStrongThresholdCert.Hakimi
import KStrongThresholdCert.Regime1

namespace KStrongThresholdCert

/-- Regime 2 cut-size parameter `C_reg2 = 13`. -/
def C_reg2 : Nat := 13

/-- Regime 2 low-cut density parameter `Λ_reg2 = 4`. -/
def Lambda_reg2 : Nat := 4

/-- Regime 2 Hard Lemma B radius `R_reg2 = (13 - 1) + 8 * 4 = 44`. -/
def R_reg2 : Nat := 44

/-- Regime 2 frozen disagreement threshold `T_disagree = 48` (strictly above `3 * (13 - 2) = 33`). -/
def T_disagree : Nat := 48

/-- Frozen partial orientation in Regime 2:
    - Single arcs of `D` are always retained.
    - Cross digons (`P.part u ≠ P.part v`): oriented `low→high` if `x < 4`, else `high→low`.
    - Internal digons (`P.part u = P.part v`): reservoir if `x < 2`, `low→high` if `2 ≤ x < 5`,
      `high→low` if `5 ≤ x`. -/
def frozenReg2 {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Digraph n where
  arc u v :=
    if D.arc u v && !D.arc v u then true
    else if D.arc u v && D.arc v u then
      match findEdgeIdx (digonGraph D) u v with
      | some idx =>
        let x := (ω idx).val
        if P.part u ≠ P.part v then
          if u.val < v.val then decide (x < 4) else decide (4 ≤ x)
        else
          if u.val < v.val then decide (2 ≤ x ∧ x < 5) else decide (5 ≤ x)
      | none => false
    else false
  loopless v := by simp [D.loopless v]

/-- Reservoir simple graph `G_2` on internal digons receiving label `< 2`. -/
def reservoirG {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : SimpleGraph n where
  adj u v :=
    if (digonGraph D).adj u v && decide (P.part u = P.part v) then
      match findEdgeIdx (digonGraph D) u v with
      | some idx => decide ((ω idx).val < 2)
      | none => false
    else false
  loopless v := by simp [(digonGraph D).loopless v]
  symm u v := by
    rw [(digonGraph D).symm u v, findEdgeIdx_symm]
    by_cases h : P.part u = P.part v
    · simp [h]
    · have h' : P.part v ≠ P.part u := Ne.symm h
      simp [h, h']

/-- Restriction of the reservoir graph `G_2` to a single cluster `U_i`. -/
def reservoirClusterG {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (i : Fin 3) : SimpleGraph n where
  adj u v := partSet P i u && partSet P i v && (reservoirG D P ω).adj u v
  loopless v := by simp [(reservoirG D P ω).loopless v]
  symm u v := by
    rw [(reservoirG D P ω).symm u v]
    cases partSet P i u <;> cases partSet P i v <;> rfl

/-- Completed orientation combining `frozenReg2` with cluster reservoir orientations `O : Fin 3 → Digraph n`. -/
def completeOrient {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n) : Digraph n where
  arc u v := (frozenReg2 D P ω).arc u v || (O (P.part u)).arc u v
  loopless v := by simp [(frozenReg2 D P ω).loopless v, (O (P.part v)).loopless v]

theorem frozenReg2_isOriented {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) :
    IsOriented (frozenReg2 D P ω) := by
  intro u v ⟨h1, h2⟩
  unfold frozenReg2 at h1 h2; dsimp only at h1 h2
  cases huv : D.arc u v <;> cases hvu : D.arc v u <;> simp [huv, hvu] at h1 h2
  have hadj : (digonGraph D).adj u v = true := by simp [digonGraph, huv, hvu]
  obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hadj
  have hidx' : findEdgeIdx (digonGraph D) v u = some idx := by rw [findEdgeIdx_symm]; exact hidx
  rw [hidx] at h1; rw [hidx'] at h2
  have hne : u ≠ v := fun h => by subst h; rw [D.loopless u] at huv; exact Bool.noConfusion huv
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  by_cases hpart : P.part u = P.part v
  · simp [hpart] at h1 h2
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have hnot : ¬ (v.val < u.val) := by omega
      simp [hlt, hnot] at h1 h2; omega
    · have hnot : ¬ (u.val < v.val) := by omega
      simp [hgt, hnot] at h1 h2; omega
  · have hpart' : P.part v ≠ P.part u := Ne.symm hpart
    simp [hpart, hpart'] at h1 h2
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have hnot : ¬ (v.val < u.val) := by omega
      simp [hlt, hnot] at h1 h2; omega
    · have hnot : ¬ (u.val < v.val) := by omega
      simp [hgt, hnot] at h1 h2; omega

theorem completeOrient_isOrientation {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n)
    (hO : ∀ i : Fin 3, IsGraphOrientation (O i) (reservoirClusterG D P ω i)) :
    IsOrientation (completeOrient D P ω O) D := by
  -- Helper: reservoir edge is disjoint from frozenReg2 arcs!
  have hdisj_res : ∀ u v : Fin n, (reservoirG D P ω).adj u v = true →
      (frozenReg2 D P ω).arc u v = false := by
    intro u v hres
    unfold reservoirG at hres; dsimp only at hres
    split at hres
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hc.1
      rw [hidx] at hres
      simp only [decide_eq_true_eq] at hres
      have hD1 : D.arc u v = true := by simp [digonGraph] at hc; exact hc.1.1
      have hD2 : D.arc v u = true := by simp [digonGraph] at hc; exact hc.1.2
      unfold frozenReg2; dsimp only
      simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        Bool.and_self, ite_true, hidx, hc.2, ne_eq, not_true_eq_false]
      split <;> simp <;> omega
    · exact Bool.noConfusion hres
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsOriented
    intro u v ⟨h1, h2⟩
    unfold completeOrient at h1 h2; dsimp only at h1 h2
    simp only [Bool.or_eq_true] at h1 h2
    rcases h1 with hf1 | ho1 <;> rcases h2 with hf2 | ho2
    · exact frozenReg2_isOriented D P ω u v ⟨hf1, hf2⟩
    · have hr := (hO (P.part v)).2.1 v u ho2
      unfold reservoirClusterG at hr; dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      have hff := hdisj_res u v ((reservoirG D P ω).symm v u ▸ hr.2)
      rw [hff] at hf1; exact Bool.noConfusion hf1
    · have hr := (hO (P.part u)).2.1 u v ho1
      unfold reservoirClusterG at hr; dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      have hff := hdisj_res v u ((reservoirG D P ω).symm u v ▸ hr.2)
      rw [hff] at hf2; exact Bool.noConfusion hf2
    · have hr1 := (hO (P.part u)).2.1 u v ho1
      unfold reservoirClusterG at hr1; dsimp only at hr1
      simp only [Bool.and_eq_true, partSet, decide_eq_true_eq] at hr1
      have hpeq : P.part v = P.part u := hr1.1.2
      rw [hpeq] at ho2
      exact (hO (P.part u)).1 u v ⟨ho1, ho2⟩
  · -- Subdigraph of D
    intro u v h
    unfold completeOrient at h; dsimp only at h
    simp only [Bool.or_eq_true] at h
    rcases h with hf | ho
    · unfold frozenReg2 at hf; dsimp only at hf
      cases huv : D.arc u v <;> simp [huv] at hf
      rfl
    · have hr := (hO (P.part u)).2.1 u v ho
      unfold reservoirClusterG reservoirG at hr; dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      have hres := hr.2
      split at hres
      · rename_i hc; simp [digonGraph] at hc; exact hc.1.1
      · exact Bool.noConfusion hres
  · -- Retains single arcs
    intro u v huv hvu
    unfold completeOrient frozenReg2; dsimp only
    simp [huv, hvu]
  · -- Retains at least one direction of every digon
    intro u v huv hvu
    have hadj : (digonGraph D).adj u v = true := by simp [digonGraph, huv, hvu]
    obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hadj
    have hidx' : findEdgeIdx (digonGraph D) v u = some idx := by rw [findEdgeIdx_symm]; exact hidx
    have hne : u ≠ v := fun h => by subst h; rw [D.loopless u] at huv; exact Bool.noConfusion huv
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    by_cases hpart : P.part u = P.part v
    · by_cases hx2 : (ω idx).val < 2
      · -- In reservoir cluster (P.part u)!
        have hrc : (reservoirClusterG D P ω (P.part u)).adj u v = true := by
          unfold reservoirClusterG reservoirG; dsimp only
          simp [partSet, hpart, hadj, hidx, hx2]
        rcases (hO (P.part u)).2.2 u v hrc with ho1 | ho2
        · left; unfold completeOrient; dsimp only; simp [ho1]
        · right; unfold completeOrient; dsimp only; rw [← hpart]; simp [ho2]
      · -- Frozen internal edge (x >= 2):
        unfold completeOrient frozenReg2; dsimp only
        simp only [huv, hvu, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          Bool.and_self, ite_true, hidx, hidx', hpart, ne_eq, not_true_eq_false, Bool.or_eq_true]
        rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
        · have hnot : ¬ (v.val < u.val) := by omega
          simp only [hlt, hnot, ite_true, ite_false, decide_eq_true_eq]
          by_cases hx5 : (ω idx).val < 5
          · left; left; omega
          · right; left; omega
        · have hnot : ¬ (u.val < v.val) := by omega
          simp only [hgt, hnot, ite_true, ite_false, decide_eq_true_eq]
          by_cases hx5 : (ω idx).val < 5
          · right; left; omega
          · left; left; omega
    · -- Frozen cross edge:
      have hpart_ne : P.part u ≠ P.part v := hpart
      have hpart' : P.part v ≠ P.part u := Ne.symm hpart
      unfold completeOrient frozenReg2; dsimp only
      simp only [huv, hvu, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        Bool.and_self, ite_true, hidx, hidx', hpart_ne, hpart', ne_eq, not_false_eq_true, Bool.or_eq_true]
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have hnot : ¬ (v.val < u.val) := by omega
        simp only [hlt, hnot, ite_true, ite_false]
        by_cases hx4 : (ω idx).val < 4
        · left; left; simp [hx4]
        · right; left; simp only [decide_eq_true_eq]; omega
      · have hnot : ¬ (u.val < v.val) := by omega
        simp only [hgt, hnot, ite_true, ite_false]
        by_cases hx4 : (ω idx).val < 4
        · right; left; simp [hx4]
        · left; left; simp only [decide_eq_true_eq]; omega

theorem completeOrient_preserves_frozen {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n)
    {u v : Fin n} (h : (frozenReg2 D P ω).arc u v = true) :
    (completeOrient D P ω O).arc u v = true := by
  unfold completeOrient; dsimp only; simp [h]

theorem completeOrient_arcsBetween_ge_frozen {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n)
    (A B : Fin n → Bool) :
    arcsBetween (frozenReg2 D P ω) A B ≤ arcsBetween (completeOrient D P ω O) A B := by
  unfold arcsBetween
  apply sumFin_mono; intro u
  cases A u
  · simp
  · simp only [ite_true]
    apply countFin_mono; intro v hv
    simp only [Bool.and_eq_true] at hv ⊢
    exact ⟨hv.1, completeOrient_preserves_frozen D P ω O hv.2⟩

/-! ### Edge-level signs for `Δ_1`, `Δ_cross`, and Event `H` -/

/-- Cluster-pool indicator: unordered digon `i` connects cluster `a` and cluster `b` (`a ≠ b`). -/
def poolEdge {n : Nat} (D : Digraph n) (P : ClusterPartition n) (a b : Fin 3)
    (i : Fin (edgeListG (digonGraph D)).length) : Bool :=
  let e := edgeAt (digonGraph D) i
  (decide (P.part e.1 = a) && decide (P.part e.2 = b)) ||
  (decide (P.part e.1 = b) && decide (P.part e.2 = a))

/-- Canonical forward sign (`U_low → U_high`) of a cross digon `i` given label `x : Fin 8`. -/
def crossFwdBool {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (i : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Bool :=
  let e := edgeAt (digonGraph D) i
  if (P.part e.1).val < (P.part e.2).val then decide (x.val < 4) else decide (4 ≤ x.val)

theorem crossFwdBool_fair {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (i : Fin (edgeListG (digonGraph D)).length) :
    sumFin 8 (fun x => if crossFwdBool D P i x then 1 else 0) = 4 := by
  unfold crossFwdBool; dsimp only
  split <;> decide

/-- Signed contribution of digon `i` to `Δ_1(v) + Δ_cross(v)` (i.e. `d_frozen^+(v) - d_frozen^-(v)`):
    `+1` if frozen arc leaves `v`, `-1` if frozen arc enters `v`, `0` if in reservoir or non-incident. -/
def frozenEdgeSign {n : Nat} (D : Digraph n) (P : ClusterPartition n) (v : Fin n)
    (i : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Int :=
  let e := edgeAt (digonGraph D) i
  if e.1 = v then
    if P.part e.1 ≠ P.part e.2 then (if x.val < 4 then 1 else -1)
    else (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
  else if e.2 = v then
    if P.part e.1 ≠ P.part e.2 then (if x.val < 4 then -1 else 1)
    else (if 2 ≤ x.val ∧ x.val < 5 then -1 else if 5 ≤ x.val then 1 else 0)
  else 0

/-- Net frozen digon imbalance `Δ_frozen(v) = d_frozen^+(v) - d_frozen^-(v)` (over digons only). -/
def frozenDigonImb {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (v : Fin n) : Int :=
  (digonOutDeg D (frozenReg2 D P ω) v : Int) - (digonInDeg D (frozenReg2 D P ω) v : Int)

/-- Internal frozen digon imbalance `Δ_1(v)` (over internal digons inside `P.part v`). -/
def delta1Vert {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (v : Fin n) : Int :=
  (countFin (fun w => (digonGraph D).adj v w && decide (P.part v = P.part w) && (frozenReg2 D P ω).arc v w) : Int) -
  (countFin (fun w => (digonGraph D).adj v w && decide (P.part v = P.part w) && (frozenReg2 D P ω).arc w v) : Int)

/-- Cross digon imbalance `Δ_cross(v)` (over cross digons between `P.part v` and other clusters). -/
def deltaCrossVert {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (v : Fin n) : Int :=
  (countFin (fun w => (digonGraph D).adj v w && decide (P.part v ≠ P.part w) && (frozenReg2 D P ω).arc v w) : Int) -
  (countFin (fun w => (digonGraph D).adj v w && decide (P.part v ≠ P.part w) && (frozenReg2 D P ω).arc w v) : Int)

theorem frozenDigonImb_eq_add {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (v : Fin n) :
    frozenDigonImb D P ω v = delta1Vert D P ω v + deltaCrossVert D P ω v := by
  unfold frozenDigonImb delta1Vert deltaCrossVert digonOutDeg digonInDeg
  have hout : countFin (fun w => (digonGraph D).adj v w && (frozenReg2 D P ω).arc v w) =
      countFin (fun w => (digonGraph D).adj v w && decide (P.part v = P.part w) && (frozenReg2 D P ω).arc v w) +
      countFin (fun w => (digonGraph D).adj v w && decide (P.part v ≠ P.part w) && (frozenReg2 D P ω).arc v w) := by
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w; by_cases h : P.part v = P.part w <;> simp [h]
    · intro w ⟨a, b⟩; simp at a b; exact b.1.2 a.1.2
  have hin : countFin (fun w => (digonGraph D).adj v w && (frozenReg2 D P ω).arc w v) =
      countFin (fun w => (digonGraph D).adj v w && decide (P.part v = P.part w) && (frozenReg2 D P ω).arc w v) +
      countFin (fun w => (digonGraph D).adj v w && decide (P.part v ≠ P.part w) && (frozenReg2 D P ω).arc w v) := by
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w; by_cases h : P.part v = P.part w <;> simp [h]
    · intro w ⟨a, b⟩; simp at a b; exact b.1.2 a.1.2
  omega

/-- Parity of `d_{H2}(v) - (Δ_frozen(v) - τ(v))` is ALWAYS even whenever `τ(v) ≡ d_G(v) (mod 2)`! -/
theorem frozen_reservoir_parity {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (i : Fin 3) (v : Fin n) (hv : P.part v = i)
    (τv : Int) (hpar : ((gDeg (digonGraph D) v : Nat) : Int) % 2 = (if τv = 0 then 0 else 1))
    (hτ : τv = -1 ∨ τv = 0 ∨ τv = 1) :
    ((gDeg (reservoirClusterG D P ω i) v : Int) - (frozenDigonImb D P ω v - τv)) % 2 = 0 := by
  -- Every digon incident to v is in EXACTLY ONE of: frozenOut, frozenIn, or reservoirClusterG i!
  have hpart_deg : gDeg (reservoirClusterG D P ω i) v +
      digonOutDeg D (frozenReg2 D P ω) v + digonInDeg D (frozenReg2 D P ω) v =
      gDeg (digonGraph D) v := by
    unfold gDeg digonOutDeg digonInDeg
    have hdisj1 : ∀ w : Fin n, ¬ ((reservoirClusterG D P ω i).adj v w = true ∧
        ((digonGraph D).adj v w && (frozenReg2 D P ω).arc v w) = true) := by
      intro w ⟨h1, h2⟩
      unfold reservoirClusterG reservoirG at h1; dsimp only at h1
      simp only [Bool.and_eq_true] at h1 h2
      have hr := h1.2
      split at hr
      · rename_i hc; simp only [decide_eq_true_eq] at hc
        obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hc.1
        rw [hidx] at hr; simp only [decide_eq_true_eq] at hr
        have hD1 : D.arc v w = true := by simp [digonGraph] at hc; exact hc.1.1
        have hD2 : D.arc w v = true := by simp [digonGraph] at hc; exact hc.1.2
        have hf := h2.2
        unfold frozenReg2 at hf; dsimp only at hf
        simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          Bool.and_self, ite_true, hidx, hc.2, ne_eq, not_true_eq_false] at hf
        split at hf <;> simp at hf <;> omega
      · exact Bool.noConfusion hr
    have hsum1 := countFin_disjoint_add _ _ hdisj1
    have hdisj2 : ∀ w : Fin n, ¬ (((reservoirClusterG D P ω i).adj v w ||
        ((digonGraph D).adj v w && (frozenReg2 D P ω).arc v w)) = true ∧
        ((digonGraph D).adj v w && (frozenReg2 D P ω).arc w v) = true) := by
      intro w ⟨h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 h2
      rcases h1 with hr | ⟨_, hf⟩
      · unfold reservoirClusterG reservoirG at hr; dsimp only at hr
        simp only [Bool.and_eq_true] at hr
        have hr' := hr.2
        split at hr'
        · rename_i hc; simp only [decide_eq_true_eq] at hc
          obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hc.1
          have hidx' : findEdgeIdx (digonGraph D) w v = some idx := by rw [findEdgeIdx_symm]; exact hidx
          rw [hidx] at hr'; simp only [decide_eq_true_eq] at hr'
          have hD1 : D.arc v w = true := by simp [digonGraph] at hc; exact hc.1.1
          have hD2 : D.arc w v = true := by simp [digonGraph] at hc; exact hc.1.2
          have hf := h2.2
          unfold frozenReg2 at hf; dsimp only at hf
          simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
            Bool.and_self, ite_true, hidx', hc.2.symm, ne_eq, not_true_eq_false] at hf
          split at hf <;> simp at hf <;> omega
        · exact Bool.noConfusion hr'
      · exact frozenReg2_isOriented D P ω v w ⟨hf, h2.2⟩
    have hsum2 := countFin_disjoint_add _ _ hdisj2
    have hall : countFin (fun w =>
        ((reservoirClusterG D P ω i).adj v w || ((digonGraph D).adj v w && (frozenReg2 D P ω).arc v w)) ||
        ((digonGraph D).adj v w && (frozenReg2 D P ω).arc w v)) =
        countFin (fun w => (digonGraph D).adj v w) := by
      apply countFin_congr; intro w
      cases hadj : (digonGraph D).adj v w
      · simp [reservoirClusterG, reservoirG, hadj]
      · simp only [Bool.true_and]
        have hD1 : D.arc v w = true := by simp [digonGraph] at hadj; exact hadj.1
        have hD2 : D.arc w v = true := by simp [digonGraph] at hadj; exact hadj.2
        have hne : v ≠ w := fun h => by subst h; rw [D.loopless v] at hD1; exact Bool.noConfusion hD1
        have hval : v.val ≠ w.val := fun h => hne (Fin.ext h)
        obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hadj
        have hidx' : findEdgeIdx (digonGraph D) w v = some idx := by rw [findEdgeIdx_symm]; exact hidx
        by_cases hp : P.part v = P.part w
        · by_cases hx2 : (ω idx).val < 2
          · have hrc : (reservoirClusterG D P ω i).adj v w = true := by
              unfold reservoirClusterG reservoirG; dsimp only
              simp [partSet, hv, ← hp, hadj, hidx, hx2]
            simp [hrc]
          · unfold frozenReg2; dsimp only
            simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
              Bool.and_self, ite_true, hidx, hidx', hp, ne_eq, not_true_eq_false]
            rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
            · have hnot : ¬ (w.val < v.val) := by omega
              simp only [hlt, hnot, ite_true, ite_false]
              by_cases hx5 : (ω idx).val < 5
              · have h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5 := by omega
                simp [h25]
              · have h5 : 5 ≤ (ω idx).val := by omega
                simp [h5]
            · have hnot : ¬ (v.val < w.val) := by omega
              simp only [hgt, hnot, ite_true, ite_false]
              by_cases hx5 : (ω idx).val < 5
              · have h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5 := by omega
                simp [h25]
              · have h5 : 5 ≤ (ω idx).val := by omega
                simp [h5]
        · have hp_ne : P.part v ≠ P.part w := hp
          have hp' : P.part w ≠ P.part v := Ne.symm hp
          unfold frozenReg2; dsimp only
          simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
            Bool.and_self, ite_true, hidx, hidx', hp_ne, hp', ne_eq, not_false_eq_true]
          rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
          · have hnot : ¬ (w.val < v.val) := by omega
            simp only [hlt, hnot, ite_true, ite_false]
            by_cases hx4 : (ω idx).val < 4
            · simp [hx4]
            · have h4 : 4 ≤ (ω idx).val := by omega
              simp [h4]
          · have hnot : ¬ (v.val < w.val) := by omega
            simp only [hgt, hnot, ite_true, ite_false]
            by_cases hx4 : (ω idx).val < 4
            · simp [hx4]
            · have h4 : 4 ≤ (ω idx).val := by omega
              simp [h4]
    rw [hsum1, hsum2, hall]
  unfold frozenDigonImb
  rcases hτ with rfl | rfl | rfl <;> simp at hpar <;> omega

/-- Balance of `completeOrient`: if each `O i` satisfies `2 * outDeg (O i) v = d_{H2_i}(v) - (Δ_frozen(v) - τ(v))`
    on `U_i` with `τ(v) ∈ {-1, 0, +1}`, then `completeOrient D P ω O` is a balanced orientation of `D`! -/
theorem completeOrient_isBalanced {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n)
    (hO : ∀ i : Fin 3, IsGraphOrientation (O i) (reservoirClusterG D P ω i))
    (τ : Fin n → Int) (hτ : ∀ v, τ v = -1 ∨ τ v = 0 ∨ τ v = 1)
    (hrepair : ∀ (i : Fin 3) (v : Fin n), P.part v = i →
      2 * (outDeg (O i) v : Int) = (gDeg (reservoirClusterG D P ω i) v : Int) - (frozenDigonImb D P ω v - τ v)) :
    IsBalancedOrientation (completeOrient D P ω O) D := by
  have hOri := completeOrient_isOrientation D P ω O hO
  refine ⟨hOri, fun v => ?_⟩
  let i := P.part v
  -- Show digonOutDeg D (completeOrient) v = digonOutDeg D (frozenReg2) v + outDeg (O i) v
  -- and digonInDeg D (completeOrient) v = digonInDeg D (frozenReg2) v + inDeg (O i) v!
  have hOut : digonOutDeg D (completeOrient D P ω O) v =
      digonOutDeg D (frozenReg2 D P ω) v + outDeg (O i) v := by
    unfold digonOutDeg outDeg
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w
      unfold completeOrient; dsimp only
      have hO_digon : (O i).arc v w = true → (digonGraph D).adj v w = true := by
        intro ho
        have hr := (hO i).2.1 v w ho
        unfold reservoirClusterG reservoirG at hr; dsimp only at hr
        simp only [Bool.and_eq_true] at hr
        have hres := hr.2
        split at hres
        · rename_i hc; exact hc.1
        · exact Bool.noConfusion hres
      cases hadj : (digonGraph D).adj v w
      · have hoF : (O i).arc v w = false := by
          cases h : (O i).arc v w; rfl; exact False.elim (by have := hO_digon h; rw [hadj] at this; exact Bool.noConfusion this)
        simp [hoF]
      · simp only [Bool.true_and]; rfl
    · intro w ⟨h1, h2⟩
      simp only [Bool.and_eq_true] at h1
      have hr := (hO i).2.1 v w h2
      unfold reservoirClusterG reservoirG at hr; dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      have hres := hr.2
      split at hres
      · rename_i hc; simp only [decide_eq_true_eq] at hc
        obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hc.1
        rw [hidx] at hres; simp only [decide_eq_true_eq] at hres
        have hD1 : D.arc v w = true := by simp [digonGraph] at hc; exact hc.1.1
        have hD2 : D.arc w v = true := by simp [digonGraph] at hc; exact hc.1.2
        have hf := h1.2
        unfold frozenReg2 at hf; dsimp only at hf
        simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          Bool.and_self, ite_true, hidx, hc.2, ne_eq, not_true_eq_false] at hf
        split at hf <;> simp at hf <;> omega
      · exact Bool.noConfusion hres
  have hIn : digonInDeg D (completeOrient D P ω O) v =
      digonInDeg D (frozenReg2 D P ω) v + inDeg (O i) v := by
    unfold digonInDeg inDeg
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w
      unfold completeOrient; dsimp only
      have hO_digon : (O i).arc w v = true → (digonGraph D).adj v w = true := by
        intro ho
        have hr := (hO i).2.1 w v ho
        unfold reservoirClusterG reservoirG at hr; dsimp only at hr
        simp only [Bool.and_eq_true] at hr
        have hres := hr.2
        split at hres
        · rename_i hc; rw [(digonGraph D).symm v w]; exact hc.1
        · exact Bool.noConfusion hres
      cases hadj : (digonGraph D).adj v w
      · have hoF : (O i).arc w v = false := by
          cases h : (O i).arc w v; rfl; exact False.elim (by have := hO_digon h; rw [hadj] at this; exact Bool.noConfusion this)
        simp [hoF]
      · simp only [Bool.true_and]
        by_cases hpw : P.part w = i
        · rw [hpw]
        · have ho1 : (O (P.part w)).arc w v = false := by
            cases h : (O (P.part w)).arc w v; rfl
            exfalso
            have hr := (hO (P.part w)).2.1 w v h
            unfold reservoirClusterG at hr; dsimp only at hr
            simp [partSet] at hr
            exact hpw hr.1.symm
          have ho2 : (O i).arc w v = false := by
            cases h : (O i).arc w v; rfl
            exfalso
            have hr := (hO i).2.1 w v h
            unfold reservoirClusterG at hr; dsimp only at hr
            simp [partSet] at hr
            exact hpw hr.1.1
          simp [ho1, ho2]
    · intro w ⟨h1, h2⟩
      simp only [Bool.and_eq_true] at h1
      have hr := (hO i).2.1 w v h2
      unfold reservoirClusterG reservoirG at hr; dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      have hres := hr.2
      split at hres
      · rename_i hc; simp only [decide_eq_true_eq] at hc
        obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hc.1
        rw [hidx] at hres; simp only [decide_eq_true_eq] at hres
        have hD1 : D.arc w v = true := by simp [digonGraph] at hc; exact hc.1.1
        have hD2 : D.arc v w = true := by simp [digonGraph] at hc; exact hc.1.2
        have hf := h1.2
        unfold frozenReg2 at hf; dsimp only at hf
        simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          Bool.and_self, ite_true, hidx, hc.2, ne_eq, not_true_eq_false] at hf
        split at hf <;> simp at hf <;> omega
      · exact Bool.noConfusion hres
  have hres_deg : outDeg (O i) v + inDeg (O i) v = gDeg (reservoirClusterG D P ω i) v := by
    unfold outDeg inDeg gDeg
    rw [countFin_disjoint_add _ _ (fun w => (hO i).1 v w)]
    apply countFin_congr; intro w
    cases hadj : (reservoirClusterG D P ω i).adj v w
    · have h1 : (O i).arc v w = false := by
        cases h : (O i).arc v w; rfl; exfalso; have := (hO i).2.1 v w h; rw [hadj] at this; exact Bool.noConfusion this
      have h2 : (O i).arc w v = false := by
        cases h : (O i).arc w v; rfl; exfalso; have := (hO i).2.1 w v h
        rw [(reservoirClusterG D P ω i).symm w v, hadj] at this; exact Bool.noConfusion this
      simp [h1, h2]
    · rcases (hO i).2.2 v w hadj with h1 | h2
      · simp [h1]
      · simp [h2]
  have hrep := hrepair i v rfl
  unfold frozenDigonImb at hrep
  rcases hτ v with hτv | hτv | hτv <;> omega

/-! ### Sum of `Δ_1` and `Δ_cross` over a subset `W ⊆ U_i` as sums over `Fin M` -/

/-- Exact cancellation of internal edges of `W`:
    for any `W ⊆ U_i`, `∑_{v ∈ W} Δ_1(v)` equals the sum over edges in `E(G[U_i])` between `W` and `U_i \ W`
    of their ±1/0 frozen signs leaving `W`! -/
def delta1CutSign {n : Nat} (D : Digraph n) (W : Fin n → Bool)
    (i : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Int :=
  let e := edgeAt (digonGraph D) i
  let s : Int := if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0
  if W e.1 && !W e.2 then s else if !W e.1 && W e.2 then -s else 0

/-- Cross-edge sign leaving `W` for `i : Fin M`. -/
def deltaCrossCutSign {n : Nat} (D : Digraph n) (W : Fin n → Bool)
    (i : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Int :=
  let e := edgeAt (digonGraph D) i
  let s : Int := if x.val < 4 then 1 else -1
  if W e.1 && !W e.2 then s else if !W e.1 && W e.2 then -s else 0

/-- Internal cut-edge indicator for `W ⊆ U_i` in `Fin M`. -/
def internalCutEdge {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3) (W : Fin n → Bool)
    (i : Fin (edgeListG (digonGraph D)).length) : Bool :=
  let e := edgeAt (digonGraph D) i
  partSet P c e.1 && partSet P c e.2 && ((W e.1 && !W e.2) || (!W e.1 && W e.2))

/-- Cross edge incident to `W ⊆ U_c` in `Fin M`. -/
def crossIncidentEdge {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3) (W : Fin n → Bool)
    (i : Fin (edgeListG (digonGraph D)).length) : Bool :=
  let e := edgeAt (digonGraph D) i
  decide (P.part e.1 ≠ P.part e.2) && ((W e.1 && !partSet P c e.2) || (!partSet P c e.1 && W e.2))

/-- Exact cancellation identity:
    `∑_{v ∈ W} Δ_1(v) = ∑_{i ∈ internalCutEdge} delta1CutSign D W i (ω i)`. -/
theorem sum_delta1_eq_cut_edges {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3)
    (W : Fin n → Bool) (hWU : ∀ v, W v = true → P.part v = c)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) :
    sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) =
    sumFinInt (edgeListG (digonGraph D)).length (fun i =>
      if internalCutEdge D P c W i then delta1CutSign D W i (ω i) else 0) := by
  -- Express LHS as double sum over (u, v) of antisymmetric kernel K(u, v) = (if frozen u→v then 1 else 0) - (if frozen v→u then 1 else 0),
  -- then fold into unordered pairs u < v (internal pairs W×W cancel identically: K(u,v) + K(v,u) = 0!).
  let K : Fin n → Fin n → Int := fun u v =>
    if (digonGraph D).adj u v && decide (P.part u = P.part v) then
      (if (frozenReg2 D P ω).arc u v then (1 : Int) else 0) -
      (if (frozenReg2 D P ω).arc v u then (1 : Int) else 0)
    else 0
  have hK_anti : ∀ u v, K v u = -K u v := by
    intro u v; unfold K
    rw [(digonGraph D).symm v u]
    by_cases hp : P.part u = P.part v
    · rw [hp]; cases (digonGraph D).adj u v <;> simp; omega
    · have hp' : P.part v ≠ P.part u := Ne.symm hp
      simp [hp, hp']
  have hLHS : sumFinInt n (fun u => if W u then delta1Vert D P ω u else 0) =
      sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) := by
    apply sumFinInt_congr; intro u
    cases hu : W u
    · simp only [Bool.false_eq_true, ite_false]; exact (sumListInt_zero _).symm
    · simp only [ite_true]
      unfold delta1Vert
      have hc : ∀ p : Fin n → Bool, (countFin p : Int) = sumFinInt n (fun v => if p v then (1 : Int) else 0) := by
        intro p; rw [← sumFin_eq_countFin p, ← sumFinInt_ofNat]
        apply sumFinInt_congr; intro v; cases p v <;> rfl
      rw [hc, hc, ← sumFinInt_sub]
      apply sumFinInt_congr; intro v
      unfold K
      cases (digonGraph D).adj u v <;> cases decide (P.part u = P.part v) <;> simp
  -- Split double sum into u < v and v < u (u = v gives 0 since K u u = 0):
  have hsplit : sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) =
      sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then
        (if W u then K u v else 0) + (if W v then K v u else 0) else 0)) := by
    have h1 : sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) =
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then (if W u then K u v else 0) else 0)) +
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (v.val < u.val) then (if W u then K u v else 0) else 0)) := by
      rw [← sumFinInt_add]
      apply sumFinInt_congr; intro u
      rw [← sumFinInt_add]
      apply sumFinInt_congr; intro v
      by_cases huv : u = v
      · subst huv; simp [K, (digonGraph D).loopless u]
      · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ (v.val < u.val) := by omega
          simp [hlt, hnot]
        · have hnot : ¬ (u.val < v.val) := by omega
          simp [hgt, hnot]
    rw [h1]
    have hswap : sumFinInt n (fun u => sumFinInt n (fun v => if decide (v.val < u.val) then (if W u then K u v else 0) else 0)) =
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then (if W v then K v u else 0) else 0)) := by
      rw [sumFinInt_comm]
    rw [hswap, ← sumFinInt_add]
    apply sumFinInt_congr; intro u
    rw [← sumFinInt_add]
    apply sumFinInt_congr; intro v
    by_cases hlt : u.val < v.val <;> simp [hlt]
  rw [hLHS, hsplit]
  -- Now compare with sumFinInt_edgeListG_eq_sumPairs!
  have hRHS : sumFinInt (edgeListG (digonGraph D)).length (fun i =>
      if internalCutEdge D P c W i then delta1CutSign D W i (ω i) else 0) =
      sumFinInt (edgeListG (digonGraph D)).length (fun i =>
        let e := edgeAt (digonGraph D) i
        (if W e.1 then K e.1 e.2 else 0) + (if W e.2 then K e.2 e.1 else 0)) := by
    apply sumFinInt_congr; intro i
    have hsp := edgeAt_spec (digonGraph D) i
    let u := (edgeAt (digonGraph D) i).1
    let v := (edgeAt (digonGraph D) i).2
    have hD1 : D.arc u v = true := by simp [digonGraph] at hsp; exact hsp.2.1
    have hD2 : D.arc v u = true := by simp [digonGraph] at hsp; exact hsp.2.2
    have hidx : findEdgeIdx (digonGraph D) u v = some i := findEdgeIdx_edgeAt (digonGraph D) i
    have hidx' : findEdgeIdx (digonGraph D) v u = some i := by rw [findEdgeIdx_symm]; exact hidx
    have hlt : u.val < v.val := hsp.1
    have hnot : ¬ (v.val < u.val) := by omega
    change (if internalCutEdge D P c W i = true then delta1CutSign D W i (ω i) else 0) =
      (if W u = true then K u v else 0) + (if W v = true then K v u else 0)
    rw [hK_anti u v]
    cases hwu : W u <;> cases hwv : W v
    · simp [internalCutEdge, u, v, hwu, hwv]
    · have hvc : P.part v = c := hWU v hwv
      by_cases huc : P.part u = c
      · have hp : P.part u = P.part v := huc.trans hvc.symm
        have hKuv : K u v = if 2 ≤ (ω i).val ∧ (ω i).val < 5 then 1 else if 5 ≤ (ω i).val then -1 else 0 := by
          unfold K frozenReg2; dsimp only
          have hadj : (digonGraph D).adj u v = true := hsp.2
          simp only [hadj, hp, decide_true, Bool.and_self, ite_true, hD1, hD2, Bool.not_true,
            Bool.and_false, Bool.false_eq_true, ite_false, hidx, hidx', ne_eq, not_true_eq_false, hlt, hnot]
          by_cases h25 : 2 ≤ (ω i).val ∧ (ω i).val < 5
          · have h5 : ¬ (5 ≤ (ω i).val) := by omega
            simp [h25, h5]
          · by_cases h5 : 5 ≤ (ω i).val
            · simp [h25, h5]
            · simp [h25, h5]
        have hW : (if internalCutEdge D P c W i = true then delta1CutSign D W i (ω i) else 0) = -K u v := by
          unfold internalCutEdge delta1CutSign partSet; dsimp only
          change (if (decide (P.part u = c) && decide (P.part v = c) &&
              ((W u && !W v) || (!W u && W v))) = true then
              (let s : Int := if 2 ≤ (ω i).val ∧ (ω i).val < 5 then 1 else if 5 ≤ (ω i).val then -1 else 0
               if W u && !W v then s else if !W u && W v then -s else 0) else 0) = -K u v
          rw [hKuv]; simp [hwu, hwv, huc, hvc]
        rw [hW]; simp
      · have hp : P.part u ≠ P.part v := fun h => huc (h.trans hvc)
        simp [internalCutEdge, partSet, u, v, hwu, hwv, huc, K, hp]
    · have huc : P.part u = c := hWU u hwu
      by_cases hvc : P.part v = c
      · have hp : P.part u = P.part v := huc.trans hvc.symm
        have hKuv : K u v = if 2 ≤ (ω i).val ∧ (ω i).val < 5 then 1 else if 5 ≤ (ω i).val then -1 else 0 := by
          unfold K frozenReg2; dsimp only
          have hadj : (digonGraph D).adj u v = true := hsp.2
          simp only [hadj, hp, decide_true, Bool.and_self, ite_true, hD1, hD2, Bool.not_true,
            Bool.and_false, Bool.false_eq_true, ite_false, hidx, hidx', ne_eq, not_true_eq_false, hlt, hnot]
          by_cases h25 : 2 ≤ (ω i).val ∧ (ω i).val < 5
          · have h5 : ¬ (5 ≤ (ω i).val) := by omega
            simp [h25, h5]
          · by_cases h5 : 5 ≤ (ω i).val
            · simp [h25, h5]
            · simp [h25, h5]
        have hW : (if internalCutEdge D P c W i = true then delta1CutSign D W i (ω i) else 0) = K u v := by
          unfold internalCutEdge delta1CutSign partSet; dsimp only
          change (if (decide (P.part u = c) && decide (P.part v = c) &&
              ((W u && !W v) || (!W u && W v))) = true then
              (let s : Int := if 2 ≤ (ω i).val ∧ (ω i).val < 5 then 1 else if 5 ≤ (ω i).val then -1 else 0
               if W u && !W v then s else if !W u && W v then -s else 0) else 0) = K u v
          rw [hKuv]; simp [hwu, hwv, huc, hvc]
        rw [hW]; simp
      · have hp : P.part u ≠ P.part v := fun h => hvc (h.symm.trans huc)
        simp [internalCutEdge, partSet, u, v, hwu, hwv, hvc, K, hp]
    · simp only [internalCutEdge, u, v, hwu, hwv, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.or_self, Bool.false_eq_true, ite_false, ite_true]
      omega
  rw [hRHS, sumFinInt_edgeListG_eq_sumPairs (digonGraph D) (fun u v => (if W u then K u v else 0) + (if W v then K v u else 0))]
  apply sumFinInt_congr; intro u
  apply sumFinInt_congr; intro v
  by_cases hlt : u.val < v.val
  · cases hadj : (digonGraph D).adj u v
    · have hK1 : K u v = 0 := by simp [K, hadj]
      have hK2 : K v u = 0 := by rw [hK_anti, hK1]; rfl
      simp [hlt, hK1, hK2]
    · simp [hlt]
  · simp [hlt]

/-- Exact cross-edge sum identity for `W ⊆ U_c`:
    `∑_{v ∈ W} Δ_cross(v) = ∑_{i ∈ crossIncidentEdge} deltaCrossCutSign D W i (ω i)`. -/
theorem sum_deltaCross_eq_cut_edges {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3)
    (W : Fin n → Bool) (hWU : ∀ v, W v = true → P.part v = c)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) :
    sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) =
    sumFinInt (edgeListG (digonGraph D)).length (fun i =>
      if crossIncidentEdge D P c W i then deltaCrossCutSign D W i (ω i) else 0) := by
  let K : Fin n → Fin n → Int := fun u v =>
    if (digonGraph D).adj u v && decide (P.part u ≠ P.part v) then
      (if (frozenReg2 D P ω).arc u v then (1 : Int) else 0) -
      (if (frozenReg2 D P ω).arc v u then (1 : Int) else 0)
    else 0
  have hK_anti : ∀ u v, K v u = -K u v := by
    intro u v; unfold K
    rw [(digonGraph D).symm v u]
    by_cases hp : P.part u = P.part v
    · rw [hp]; simp
    · have hp_ne : P.part u ≠ P.part v := hp
      have hp' : P.part v ≠ P.part u := Ne.symm hp
      cases (digonGraph D).adj u v <;> simp [hp_ne, hp', ne_eq]; omega
  have hLHS : sumFinInt n (fun u => if W u then deltaCrossVert D P ω u else 0) =
      sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) := by
    apply sumFinInt_congr; intro u
    cases hu : W u
    · simp only [Bool.false_eq_true, ite_false]; exact (sumListInt_zero _).symm
    · simp only [ite_true]
      unfold deltaCrossVert
      have hc : ∀ p : Fin n → Bool, (countFin p : Int) = sumFinInt n (fun v => if p v then (1 : Int) else 0) := by
        intro p; rw [← sumFin_eq_countFin p, ← sumFinInt_ofNat]
        apply sumFinInt_congr; intro v; cases p v <;> rfl
      rw [hc, hc, ← sumFinInt_sub]
      apply sumFinInt_congr; intro v
      unfold K
      cases (digonGraph D).adj u v <;> cases decide (P.part u ≠ P.part v) <;> simp
  have hsplit : sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) =
      sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then
        (if W u then K u v else 0) + (if W v then K v u else 0) else 0)) := by
    have h1 : sumFinInt n (fun u => sumFinInt n (fun v => if W u then K u v else 0)) =
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then (if W u then K u v else 0) else 0)) +
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (v.val < u.val) then (if W u then K u v else 0) else 0)) := by
      rw [← sumFinInt_add]
      apply sumFinInt_congr; intro u
      rw [← sumFinInt_add]
      apply sumFinInt_congr; intro v
      by_cases huv : u = v
      · subst huv; simp [K, (digonGraph D).loopless u]
      · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ (v.val < u.val) := by omega
          simp [hlt, hnot]
        · have hnot : ¬ (u.val < v.val) := by omega
          simp [hgt, hnot]
    rw [h1]
    have hswap : sumFinInt n (fun u => sumFinInt n (fun v => if decide (v.val < u.val) then (if W u then K u v else 0) else 0)) =
        sumFinInt n (fun u => sumFinInt n (fun v => if decide (u.val < v.val) then (if W v then K v u else 0) else 0)) := by
      rw [sumFinInt_comm]
    rw [hswap, ← sumFinInt_add]
    apply sumFinInt_congr; intro u
    rw [← sumFinInt_add]
    apply sumFinInt_congr; intro v
    by_cases hlt : u.val < v.val <;> simp [hlt]
  rw [hLHS, hsplit]
  have hRHS : sumFinInt (edgeListG (digonGraph D)).length (fun i =>
      if crossIncidentEdge D P c W i then deltaCrossCutSign D W i (ω i) else 0) =
      sumFinInt (edgeListG (digonGraph D)).length (fun i =>
        let e := edgeAt (digonGraph D) i
        (if W e.1 then K e.1 e.2 else 0) + (if W e.2 then K e.2 e.1 else 0)) := by
    apply sumFinInt_congr; intro i
    have hsp := edgeAt_spec (digonGraph D) i
    let u := (edgeAt (digonGraph D) i).1
    let v := (edgeAt (digonGraph D) i).2
    have hD1 : D.arc u v = true := by simp [digonGraph] at hsp; exact hsp.2.1
    have hD2 : D.arc v u = true := by simp [digonGraph] at hsp; exact hsp.2.2
    have hidx : findEdgeIdx (digonGraph D) u v = some i := findEdgeIdx_edgeAt (digonGraph D) i
    have hidx' : findEdgeIdx (digonGraph D) v u = some i := by rw [findEdgeIdx_symm]; exact hidx
    have hlt : u.val < v.val := hsp.1
    have hnot : ¬ (v.val < u.val) := by omega
    change (if crossIncidentEdge D P c W i = true then deltaCrossCutSign D W i (ω i) else 0) =
      (if W u = true then K u v else 0) + (if W v = true then K v u else 0)
    rw [hK_anti u v]
    cases hwu : W u <;> cases hwv : W v
    · simp [crossIncidentEdge, u, v, hwu, hwv]
    · have hvc : P.part v = c := hWU v hwv
      by_cases huc : P.part u = c
      · have hp : P.part u = P.part v := huc.trans hvc.symm
        simp [crossIncidentEdge, u, v, hp, K]
      · have hp : P.part u ≠ P.part v := fun h => huc (h.trans hvc)
        have hp' : P.part v ≠ P.part u := Ne.symm hp
        have hKuv : K u v = if (ω i).val < 4 then 1 else -1 := by
          unfold K frozenReg2; dsimp only
          have hadj : (digonGraph D).adj u v = true := hsp.2
          simp only [hadj, hp, hp', ne_eq, not_false_eq_true, decide_true, Bool.and_self, ite_true,
            hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hidx, hidx', hlt, hnot]
          by_cases hx4 : (ω i).val < 4
          · have h4 : ¬ (4 ≤ (ω i).val) := by omega
            simp [hx4, h4]
          · have h4 : 4 ≤ (ω i).val := by omega
            simp [hx4, h4]
        have hW : (if crossIncidentEdge D P c W i = true then deltaCrossCutSign D W i (ω i) else 0) = -K u v := by
          unfold crossIncidentEdge deltaCrossCutSign partSet; dsimp only
          change (if (decide (P.part u ≠ P.part v) &&
              ((W u && !decide (P.part v = c)) || (!decide (P.part u = c) && W v))) = true then
              (let s : Int := if (ω i).val < 4 then 1 else -1
               if W u && !W v then s else if !W u && W v then -s else 0) else 0) = -K u v
          rw [hKuv]; simp [hwu, hwv, huc, hp]
        rw [hW]; simp
    · have huc : P.part u = c := hWU u hwu
      by_cases hvc : P.part v = c
      · have hp : P.part u = P.part v := huc.trans hvc.symm
        simp [crossIncidentEdge, u, v, hp, K]
      · have hp : P.part u ≠ P.part v := fun h => hvc (h.symm.trans huc)
        have hp' : P.part v ≠ P.part u := Ne.symm hp
        have hKuv : K u v = if (ω i).val < 4 then 1 else -1 := by
          unfold K frozenReg2; dsimp only
          have hadj : (digonGraph D).adj u v = true := hsp.2
          simp only [hadj, hp, hp', ne_eq, not_false_eq_true, decide_true, Bool.and_self, ite_true,
            hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hidx, hidx', hlt, hnot]
          by_cases hx4 : (ω i).val < 4
          · have h4 : ¬ (4 ≤ (ω i).val) := by omega
            simp [hx4, h4]
          · have h4 : 4 ≤ (ω i).val := by omega
            simp [hx4, h4]
        have hW : (if crossIncidentEdge D P c W i = true then deltaCrossCutSign D W i (ω i) else 0) = K u v := by
          unfold crossIncidentEdge deltaCrossCutSign partSet; dsimp only
          change (if (decide (P.part u ≠ P.part v) &&
              ((W u && !decide (P.part v = c)) || (!decide (P.part u = c) && W v))) = true then
              (let s : Int := if (ω i).val < 4 then 1 else -1
               if W u && !W v then s else if !W u && W v then -s else 0) else 0) = K u v
          rw [hKuv]; simp [hwu, hwv, hvc, hp]
        rw [hW]; simp
    · have huc := hWU u hwu
      have hvc := hWU v hwv
      have hp : P.part u = P.part v := huc.trans hvc.symm
      simp [crossIncidentEdge, u, v, hp, K]
  rw [hRHS, sumFinInt_edgeListG_eq_sumPairs (digonGraph D) (fun u v => (if W u then K u v else 0) + (if W v then K v u else 0))]
  apply sumFinInt_congr; intro u
  apply sumFinInt_congr; intro v
  by_cases hlt : u.val < v.val
  · cases hadj : (digonGraph D).adj u v
    · have hK1 : K u v = 0 := by simp [K, hadj]
      have hK2 : K v u = 0 := by rw [hK_anti, hK1]; rfl
      simp [hlt, hK1, hK2]
    · simp [hlt]
  · simp [hlt]

/-- Total internal imbalance of a full cluster `U_c` is identically `0`! -/
theorem sum_delta1_cluster_zero {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) :
    sumFinInt n (fun v => if partSet P c v then delta1Vert D P ω v else 0) = 0 := by
  rw [sum_delta1_eq_cut_edges D P c (partSet P c) (fun v hv => by simp [partSet] at hv; exact hv) ω]
  have hfalse : ∀ a b : Bool, (a && b && ((a && !b) || (!a && b))) = false := by decide
  rw [sumFinInt_congr _ (fun _ => 0) (fun i => by
    unfold internalCutEdge; dsimp only; rw [hfalse]; rfl)]
  exact sumListInt_zero _

private theorem cross_pool_split_0 (p1 p2 : Fin 3) (b : Bool) :
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    let s : Int := if b then 1 else -1
    (if decide (p1 ≠ p2) && ((decide (p1 = c0) && !decide (p2 = c0)) || (!decide (p1 = c0) && decide (p2 = c0))) then
       if decide (p1 = c0) && !decide (p2 = c0) then s else if !decide (p1 = c0) && decide (p2 = c0) then -s else 0
     else 0) =
    (if (decide (p1 = c0) && decide (p2 = c1)) || (decide (p1 = c1) && decide (p2 = c0)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) +
    (if (decide (p1 = c0) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c0)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) := by
  revert p1 p2 b; decide

private theorem cross_pool_split_1 (p1 p2 : Fin 3) (b : Bool) :
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    let s : Int := if b then 1 else -1
    (if decide (p1 ≠ p2) && ((decide (p1 = c1) && !decide (p2 = c1)) || (!decide (p1 = c1) && decide (p2 = c1))) then
       if decide (p1 = c1) && !decide (p2 = c1) then s else if !decide (p1 = c1) && decide (p2 = c1) then -s else 0
     else 0) =
    -(if (decide (p1 = c0) && decide (p2 = c1)) || (decide (p1 = c1) && decide (p2 = c0)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) +
    (if (decide (p1 = c1) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c1)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) := by
  revert p1 p2 b; decide

private theorem cross_pool_split_2 (p1 p2 : Fin 3) (b : Bool) :
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    let s : Int := if b then 1 else -1
    (if decide (p1 ≠ p2) && ((decide (p1 = c2) && !decide (p2 = c2)) || (!decide (p1 = c2) && decide (p2 = c2))) then
       if decide (p1 = c2) && !decide (p2 = c2) then s else if !decide (p1 = c2) && decide (p2 = c2) then -s else 0
     else 0) =
    -(if (decide (p1 = c0) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c0)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) -
    (if (decide (p1 = c1) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c1)) then
       if (if p1.val < p2.val then b else !b) then (1 : Int) else -1 else 0) := by
  revert p1 p2 b; decide

/-- Exact cluster cross-sum under Event `H`:
    for each cluster `c : Fin 3`, if the three pools `(0,1), (0,2), (1,2)` realize `t01, t02, t12`
    with `2 * t_{ab} - m_{ab} = σ_{ab}`, then `∑_{v ∈ U_c} Δ_cross(v) = clusterNetSum σ c`! -/
theorem sum_deltaCross_cluster_of_eventH {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (σ : Int × Int × Int) (t01 t02 t12 : Nat)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8)
    (h01 : 2 * (countFin (fun i => poolEdge D P ⟨0, by omega⟩ ⟨1, by omega⟩ i && crossFwdBool D P i (ω i)) : Int) -
           (countFin (poolEdge D P ⟨0, by omega⟩ ⟨1, by omega⟩) : Int) = σ.1)
    (h02 : 2 * (countFin (fun i => poolEdge D P ⟨0, by omega⟩ ⟨2, by omega⟩ i && crossFwdBool D P i (ω i)) : Int) -
           (countFin (poolEdge D P ⟨0, by omega⟩ ⟨2, by omega⟩) : Int) = σ.2.1)
    (h12 : 2 * (countFin (fun i => poolEdge D P ⟨1, by omega⟩ ⟨2, by omega⟩ i && crossFwdBool D P i (ω i)) : Int) -
           (countFin (poolEdge D P ⟨1, by omega⟩ ⟨2, by omega⟩) : Int) = σ.2.2)
    (_ht : t01 = t01 ∧ t02 = t02 ∧ t12 = t12)
    (c : Fin 3) :
    sumFinInt n (fun v => if partSet P c v then deltaCrossVert D P ω v else 0) = clusterNetSum σ c := by
  rw [sum_deltaCross_eq_cut_edges D P c (partSet P c) (fun v hv => by simp [partSet] at hv; exact hv) ω]
  let M := (edgeListG (digonGraph D)).length
  have hpool_sum : ∀ (a b : Fin 3), a.val < b.val →
      sumFinInt M (fun i => if poolEdge D P a b i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) =
      2 * (countFin (fun i => poolEdge D P a b i && crossFwdBool D P i (ω i)) : Int) -
      (countFin (poolEdge D P a b) : Int) := by
    intro a b _
    have h1 : sumFinInt M (fun i => if poolEdge D P a b i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) =
        sumFinInt M (fun i => (if poolEdge D P a b i && crossFwdBool D P i (ω i) then (1 : Int) else 0) -
                              (if poolEdge D P a b i && !crossFwdBool D P i (ω i) then (1 : Int) else 0)) := by
      apply sumFinInt_congr; intro i
      cases poolEdge D P a b i <;> cases crossFwdBool D P i (ω i) <;> simp
    rw [h1, sumFinInt_sub]
    have hc : ∀ p : Fin M → Bool, sumFinInt M (fun i => if p i then (1 : Int) else 0) = (countFin p : Int) := by
      intro p; rw [← sumFin_eq_countFin p, ← sumFinInt_ofNat]
      apply sumFinInt_congr; intro i; cases p i <;> rfl
    rw [hc, hc]
    have hsp : countFin (n := M) (fun i => poolEdge D P a b i && crossFwdBool D P i (ω i)) +
        countFin (n := M) (fun i => poolEdge D P a b i && !crossFwdBool D P i (ω i)) =
        countFin (n := M) (poolEdge D P a b) :=
      countFin_and_add_and_not (poolEdge D P a b) (fun i => crossFwdBool D P i (ω i))
    change (countFin (n := M) (fun i => poolEdge D P a b i && crossFwdBool D P i (ω i)) : Int) -
      (countFin (n := M) (fun i => poolEdge D P a b i && !crossFwdBool D P i (ω i)) : Int) =
      2 * (countFin (n := M) (fun i => poolEdge D P a b i && crossFwdBool D P i (ω i)) : Int) -
      (countFin (n := M) (poolEdge D P a b) : Int)
    omega
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  have hps01 := hpool_sum c0 c1 (show (0 : Nat) < 1 by omega)
  have hps02 := hpool_sum c0 c2 (show (0 : Nat) < 2 by omega)
  have hps12 := hpool_sum c1 c2 (show (1 : Nat) < 2 by omega)
  have hfin3 : ∀ x : Fin 3, x = c0 ∨ x = c1 ∨ x = c2 := by
    intro ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hdec4 : ∀ x : Fin 8, decide (4 ≤ x.val) = !decide (x.val < 4) := by decide
  rcases hfin3 c with rfl | rfl | rfl
  · have hrew : sumFinInt M (fun i => if crossIncidentEdge D P c0 (partSet P c0) i then deltaCrossCutSign D (partSet P c0) i (ω i) else 0) =
        sumFinInt M (fun i => if poolEdge D P c0 c1 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) +
        sumFinInt M (fun i => if poolEdge D P c0 c2 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) := by
      rw [← sumFinInt_add]
      apply sumFinInt_congr; intro i
      unfold crossIncidentEdge deltaCrossCutSign poolEdge crossFwdBool partSet; dsimp only
      rw [hdec4 (ω i)]
      have hs := cross_pool_split_0 (P.part (edgeAt (digonGraph D) i).1) (P.part (edgeAt (digonGraph D) i).2) (decide ((ω i).val < 4))
      dsimp only at hs
      by_cases hx : (ω i).val < 4 <;> simp only [hx, decide_true, decide_false, ite_true, ite_false] at hs ⊢ <;> exact hs
    rw [hrew, hps01, hps02, h01, h02]; rfl
  · have hrew : sumFinInt M (fun i => if crossIncidentEdge D P c1 (partSet P c1) i then deltaCrossCutSign D (partSet P c1) i (ω i) else 0) =
        -sumFinInt M (fun i => if poolEdge D P c0 c1 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) +
        sumFinInt M (fun i => if poolEdge D P c1 c2 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) := by
      rw [← sumFinInt_neg, ← sumFinInt_add]
      apply sumFinInt_congr; intro i
      unfold crossIncidentEdge deltaCrossCutSign poolEdge crossFwdBool partSet; dsimp only
      rw [hdec4 (ω i)]
      have hs := cross_pool_split_1 (P.part (edgeAt (digonGraph D) i).1) (P.part (edgeAt (digonGraph D) i).2) (decide ((ω i).val < 4))
      dsimp only at hs
      by_cases hx : (ω i).val < 4 <;> simp only [hx, decide_true, decide_false, ite_true, ite_false] at hs ⊢ <;> exact hs
    rw [hrew, hps01, hps12, h01, h12]; rfl
  · have hrew : sumFinInt M (fun i => if crossIncidentEdge D P c2 (partSet P c2) i then deltaCrossCutSign D (partSet P c2) i (ω i) else 0) =
        -sumFinInt M (fun i => if poolEdge D P c0 c2 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) -
        sumFinInt M (fun i => if poolEdge D P c1 c2 i then (if crossFwdBool D P i (ω i) then (1 : Int) else -1) else 0) := by
      rw [← sumFinInt_neg, ← sumFinInt_sub]
      apply sumFinInt_congr; intro i
      unfold crossIncidentEdge deltaCrossCutSign poolEdge crossFwdBool partSet; dsimp only
      rw [hdec4 (ω i)]
      have hs := cross_pool_split_2 (P.part (edgeAt (digonGraph D) i).1) (P.part (edgeAt (digonGraph D) i).2) (decide ((ω i).val < 4))
      dsimp only at hs
      by_cases hx : (ω i).val < 4 <;> simp only [hx, decide_true, decide_false, ite_true, ite_false] at hs ⊢ <;> exact hs
    rw [hrew, hps02, hps12, h02, h12]; rfl

/-! ### Individual Tail Lemmas for Regime 2 -/

/-- **Regime 2 Frozen Cut Bound (`8^e * #{e_frozen(A, B) = 0} ≤ 8^M * 5^e`):** -/
theorem reg2_frozen_cut_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (A B : Fin n → Bool) (hdisj : ∀ v, ¬ (A v = true ∧ B v = true)) :
    let M := (edgeListG (digonGraph D)).length
    8 ^ arcsBetween D A B *
      sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0) ≤
    8 ^ M * 5 ^ arcsBetween D A B := by
  intro M
  by_cases hsingle : ∃ u v : Fin n, A u = true ∧ B v = true ∧ D.arc u v = true ∧ D.arc v u = false
  · obtain ⟨u, v, hu, hv, huv, hvu⟩ := hsingle
    have hz : sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0) = 0 := by
      rw [sumProd_congr _ (fun _ => 0) (fun ω => by
        have hT : (frozenReg2 D P ω).arc u v = true := by unfold frozenReg2; dsimp only; simp [huv, hvu]
        have hnz : arcsBetween (frozenReg2 D P ω) A B ≠ 0 := fun h0 => by
          have := no_arc_of_arcsBetween_zero h0 hu hv; rw [hT] at this; exact Bool.noConfusion this
        simp [hnz]), sumProd_const]
      simp
    rw [hz]; simp
  · have hall_digon : ∀ u v : Fin n, A u = true → B v = true → D.arc u v = true → D.arc v u = true := by
      intro u v hu hv huv
      cases hvu : D.arc v u
      · exfalso; exact hsingle ⟨u, v, hu, hv, huv, hvu⟩
      · rfl
    have he_eq : arcsBetween D A B = edgesBetweenG (digonGraph D) A B := by
      unfold arcsBetween edgesBetweenG
      apply sumFin_congr; intro u
      cases hu : A u
      · simp
      · simp only [ite_true]
        apply countFin_congr; intro v
        cases hv : B v
        · simp
        · simp only [Bool.true_and, digonGraph]
          cases huv : D.arc u v
          · simp
          · simp [hall_digon u v hu hv huv]
    let active : Fin M → Bool := fun i =>
      (A (edgeAt (digonGraph D) i).1 && B (edgeAt (digonGraph D) i).2) ||
      (B (edgeAt (digonGraph D) i).1 && A (edgeAt (digonGraph D) i).2)
    have hact_cnt : countFin active = arcsBetween D A B := by
      rw [he_eq]; exact countFin_edges_between_eq (digonGraph D) A B hdisj
    let bad : Fin M → Fin 8 → Bool := fun i x =>
      let e := edgeAt (digonGraph D) i
      if P.part e.1 ≠ P.part e.2 then
        if A e.1 && B e.2 then decide (4 ≤ x.val) else decide (x.val < 4)
      else
        if A e.1 && B e.2 then !decide (2 ≤ x.val ∧ x.val < 5) else decide (x.val < 5)
    have hmono : sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0) ≤
        sumProd 8 M (fun ω => if (List.finRange M).all (fun i => !active i || bad i (ω i)) then 1 else 0) := by
      apply sumProd_mono; intro ω
      by_cases h0 : arcsBetween (frozenReg2 D P ω) A B = 0
      · simp only [h0, ite_true]
        have hall : (List.finRange M).all (fun i => !active i || bad i (ω i)) = true := by
          rw [List.all_eq_true]; intro i _
          cases ha : active i
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            have hsp := edgeAt_spec (digonGraph D) i
            let u := (edgeAt (digonGraph D) i).1
            let v := (edgeAt (digonGraph D) i).2
            have hD1 : D.arc u v = true := by simp [digonGraph] at hsp; exact hsp.2.1
            have hD2 : D.arc v u = true := by simp [digonGraph] at hsp; exact hsp.2.2
            have hidx : findEdgeIdx (digonGraph D) u v = some i := findEdgeIdx_edgeAt (digonGraph D) i
            have hidx' : findEdgeIdx (digonGraph D) v u = some i := by rw [findEdgeIdx_symm]; exact hidx
            have hlt : u.val < v.val := hsp.1
            have hnot : ¬ (v.val < u.val) := by omega
            unfold active at ha; simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
            rcases ha with ⟨hAu, hBv⟩ | ⟨hBu, hAv⟩
            · have hno : (frozenReg2 D P ω).arc u v = false := no_arc_of_arcsBetween_zero h0 hAu hBv
              unfold frozenReg2 at hno; dsimp only at hno
              simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
                Bool.and_self, ite_true, hidx, hlt] at hno
              unfold bad; dsimp only
              change (if P.part u ≠ P.part v then _ else _) = true
              by_cases hp : P.part u = P.part v
              · simp only [hp, ne_eq, not_true_eq_false, ite_false] at hno
                simp only [hp, ne_eq, not_true_eq_false, ite_false, hAu, hBv, Bool.and_self, ite_true, Bool.not_eq_true']
                exact hno
              · have hp_ne : P.part u ≠ P.part v := hp
                simp only [hp_ne, ne_eq, not_false_eq_true, ite_true, hAu, hBv, Bool.and_self, decide_eq_true_eq] at hno ⊢
                simp only [decide_eq_false_iff_not] at hno; omega
            · have hno : (frozenReg2 D P ω).arc v u = false := no_arc_of_arcsBetween_zero h0 hAv hBu
              unfold frozenReg2 at hno; dsimp only at hno
              simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
                Bool.and_self, ite_true, hidx', hnot] at hno
              have hAuF : A u = false := by cases h : A u; rfl; exact False.elim (hdisj u ⟨h, hBu⟩)
              unfold bad; dsimp only
              change (if P.part u ≠ P.part v then
                (if A u && B v then decide (4 ≤ (ω i).val) else decide ((ω i).val < 4))
                else (if A u && B v then !decide (2 ≤ (ω i).val ∧ (ω i).val < 5) else decide ((ω i).val < 5))) = true
              by_cases hp : P.part u = P.part v
              · have hp' : P.part v = P.part u := hp.symm
                simp only [hp', ne_eq, not_true_eq_false, ite_false, decide_eq_false_iff_not] at hno
                simp only [hp, ne_eq, not_true_eq_false, ite_false, hAuF, Bool.false_and, Bool.false_eq_true, decide_eq_true_eq]
                omega
              · have hp_ne : P.part u ≠ P.part v := hp
                have hp' : P.part v ≠ P.part u := Ne.symm hp
                simp only [hp', ne_eq, not_false_eq_true, ite_true, decide_eq_false_iff_not] at hno
                simp only [hp_ne, ne_eq, not_false_eq_true, ite_true, hAuF, Bool.false_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
                omega
        simp [hall]
      · simp only [h0, ite_false]; exact Nat.zero_le _
    have hfb := frozen_cut_bound active bad 5 (fun i _ => by
      unfold bad; dsimp only
      split
      · split <;> decide
      · split <;> decide)
    rw [hact_cnt] at hfb
    exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) hfb

/-- Frozen disagreement indicator on an edge pair `(i1, i2)` for common neighbor `w` of `u ≠ v`:
    `true` iff BOTH `i1` (edge `{u, w}`) and `i2` (edge `{v, w}`) are frozen AND exactly one points out of `{u, v}` into `w`! -/
def edgeOutDir {n : Nat} (D : Digraph n) (P : ClusterPartition n) (u : Fin n)
    (idx : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Int :=
  let e := edgeAt (digonGraph D) idx
  if e.1 = u then
    if P.part e.1 ≠ P.part e.2 then (if x.val < 4 then 1 else -1)
    else (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
  else
    if P.part e.1 ≠ P.part e.2 then (if x.val < 4 then -1 else 1)
    else (if 2 ≤ x.val ∧ x.val < 5 then -1 else if 5 ≤ x.val then 1 else 0)

def pairFrozenDisagree {n : Nat} (D : Digraph n) (P : ClusterPartition n) (u v : Fin n)
    (p : Fin (edgeListG (digonGraph D)).length × Fin (edgeListG (digonGraph D)).length)
    (x y : Fin 8) : Bool :=
  let s1 := edgeOutDir D P u p.1 x
  let s2 := edgeOutDir D P v p.2 y
  decide ((s1 = 1 ∧ s2 = -1) ∨ (s1 = -1 ∧ s2 = 1))

private theorem pairFrozenDisagree_weight_aux (b1 c1 b2 c2 : Bool) :
    sumFin 8 (fun x => sumFin 8 (fun y =>
      let s1 : Int :=
        if b1 then (if c1 then (if x.val < 4 then 1 else -1) else (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0))
        else (if c1 then (if x.val < 4 then -1 else 1) else (if 2 ≤ x.val ∧ x.val < 5 then -1 else if 5 ≤ x.val then 1 else 0))
      let s2 : Int :=
        if b2 then (if c2 then (if y.val < 4 then 1 else -1) else (if 2 ≤ y.val ∧ y.val < 5 then 1 else if 5 ≤ y.val then -1 else 0))
        else (if c2 then (if y.val < 4 then -1 else 1) else (if 2 ≤ y.val ∧ y.val < 5 then -1 else if 5 ≤ y.val then 1 else 0))
      if decide ((s1 = 1 ∧ s2 = -1) ∨ (s1 = -1 ∧ s2 = 1)) then 1 else 2)) ≤ 110 := by
  cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> decide

theorem pairFrozenDisagree_weight_le_110 {n : Nat} (D : Digraph n) (P : ClusterPartition n) (u v : Fin n)
    (p : Fin (edgeListG (digonGraph D)).length × Fin (edgeListG (digonGraph D)).length) :
    sumFin 8 (fun x => sumFin 8 (fun y => if pairFrozenDisagree D P u v p x y then 1 else 2)) ≤ 110 := by
  have haux := pairFrozenDisagree_weight_aux
    (decide ((edgeAt (digonGraph D) p.1).1 = u))
    (decide (P.part (edgeAt (digonGraph D) p.1).1 ≠ P.part (edgeAt (digonGraph D) p.1).2))
    (decide ((edgeAt (digonGraph D) p.2).1 = v))
    (decide (P.part (edgeAt (digonGraph D) p.2).1 ≠ P.part (edgeAt (digonGraph D) p.2).2))
  have heq : sumFin 8 (fun x => sumFin 8 (fun y => if pairFrozenDisagree D P u v p x y then 1 else 2)) =
      sumFin 8 (fun x => sumFin 8 (fun y =>
        let b1 := decide ((edgeAt (digonGraph D) p.1).1 = u)
        let c1 := decide (P.part (edgeAt (digonGraph D) p.1).1 ≠ P.part (edgeAt (digonGraph D) p.1).2)
        let b2 := decide ((edgeAt (digonGraph D) p.2).1 = v)
        let c2 := decide (P.part (edgeAt (digonGraph D) p.2).1 ≠ P.part (edgeAt (digonGraph D) p.2).2)
        let s1 : Int :=
          if b1 then (if c1 then (if x.val < 4 then 1 else -1) else (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0))
          else (if c1 then (if x.val < 4 then -1 else 1) else (if 2 ≤ x.val ∧ x.val < 5 then -1 else if 5 ≤ x.val then 1 else 0))
        let s2 : Int :=
          if b2 then (if c2 then (if y.val < 4 then 1 else -1) else (if 2 ≤ y.val ∧ y.val < 5 then 1 else if 5 ≤ y.val then -1 else 0))
          else (if c2 then (if y.val < 4 then -1 else 1) else (if 2 ≤ y.val ∧ y.val < 5 then -1 else if 5 ≤ y.val then 1 else 0))
        if decide ((s1 = 1 ∧ s2 = -1) ∨ (s1 = -1 ∧ s2 = 1)) then 1 else 2)) := by
    apply sumFin_congr; intro x; apply sumFin_congr; intro y
    unfold pairFrozenDisagree edgeOutDir; dsimp only
    by_cases h1 : (edgeAt (digonGraph D) p.1).1 = u <;>
    by_cases hc1 : P.part (edgeAt (digonGraph D) p.1).1 ≠ P.part (edgeAt (digonGraph D) p.1).2 <;>
    by_cases h2 : (edgeAt (digonGraph D) p.2).1 = v <;>
    by_cases hc2 : P.part (edgeAt (digonGraph D) p.2).1 ≠ P.part (edgeAt (digonGraph D) p.2).2 <;>
    simp [h1, hc1, h2, hc2]
  rw [heq]; exact haux

/-- **Regime 2 Pairwise Disagreement Tail (`64^L * #{≤ 48 frozen disagreements} ≤ 8^M * 2^48 * 55^L`):** -/
theorem reg2_pair_disagree_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    {u v : Fin n} (huv : u ≠ v) :
    let G := digonGraph D
    let M := (edgeListG G).length
    let pairs := commonNeighborPairs G u v
    64 ^ countFin (fun w => G.adj u w && G.adj v w) *
      sumProd 8 M (fun ω =>
        if pairs.countP (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤ T_disagree then 1 else 0) ≤
    8 ^ M * 2 ^ T_disagree * 55 ^ countFin (fun w => G.adj u w && G.adj v w) := by
  intro G M pairs
  have hlen : pairs.length = countFin (fun w => G.adj u w && G.adj v w) :=
    commonNeighborPairs_length G u v
  rw [← hlen]
  exact mgf_disagree_pairs_bound pairs (pairFrozenDisagree D P u v) T_disagree
    (commonNeighborPairs_flat_nodup G huv)
    (fun p _ => pairFrozenDisagree_weight_le_110 D P u v p)

/-- Every frozen disagreement counted in `commonNeighborPairs` persists as a real disagreement
    in `completeOrient D P ω O`! -/
theorem frozen_disagreements_le_complete {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (O : Fin 3 → Digraph n)
    (hO : ∀ i : Fin 3, IsGraphOrientation (O i) (reservoirClusterG D P ω i))
    {u v : Fin n} :
    (commonNeighborPairs (digonGraph D) u v).countP (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤
    countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
      ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)) := by
  have hOri := completeOrient_isOrientation D P ω O hO
  have hdir_T : ∀ (a w : Fin n) (idx : Fin (edgeListG (digonGraph D)).length),
      (digonGraph D).adj a w = true → findEdgeIdx (digonGraph D) a w = some idx →
      edgeAt (digonGraph D) idx = canonPair a w →
      (edgeOutDir D P a idx (ω idx) = 1 → (completeOrient D P ω O).arc a w = true) ∧
      (edgeOutDir D P a idx (ω idx) = -1 → (completeOrient D P ω O).arc a w = false) := by
    intro a w idx hadj hidx heq
    have hD1 : D.arc a w = true := by simp [digonGraph] at hadj; exact hadj.1
    have hD2 : D.arc w a = true := by simp [digonGraph] at hadj; exact hadj.2
    have hne : a ≠ w := fun h => by subst h; rw [D.loopless a] at hD1; exact Bool.noConfusion hD1
    have hval : a.val ≠ w.val := fun h => hne (Fin.ext h)
    have hidx' : findEdgeIdx (digonGraph D) w a = some idx := by rw [findEdgeIdx_symm]; exact hidx
    have hf1 : edgeOutDir D P a idx (ω idx) = 1 → (frozenReg2 D P ω).arc a w = true := by
      intro h1
      unfold edgeOutDir at h1; rw [heq] at h1
      unfold canonPair at h1
      unfold frozenReg2; dsimp only
      simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        Bool.and_self, ite_true]
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · simp only [hlt, ite_true, hidx] at h1 ⊢
        by_cases hp : P.part a ≠ P.part w
        · simp only [hp, ne_eq, not_false_eq_true, ite_true] at h1 ⊢
          by_cases hx : (ω idx).val < 4
          · simp [hx]
          · simp [hx] at h1
        · simp only [hp, ite_false] at h1 ⊢
          by_cases h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5
          · simp [h25.1, h25.2]
          · simp only [h25, ite_false] at h1
            by_cases h5 : 5 ≤ (ω idx).val <;> simp [h5] at h1
      · have hnot : ¬ (a.val < w.val) := by omega
        simp only [hnot, ite_false, Ne.symm hne] at h1
        simp only [hnot, ite_false, hidx]
        by_cases hp : P.part w ≠ P.part a
        · have hp' : P.part a ≠ P.part w := Ne.symm hp
          simp only [hp, ne_eq, not_false_eq_true, ite_true] at h1
          simp only [hp', ne_eq, not_false_eq_true, ite_true]
          by_cases hx : (ω idx).val < 4
          · simp [hx] at h1
          · simp only [decide_eq_true_eq]; omega
        · have hp' : ¬ (P.part a ≠ P.part w) := fun h => hp (Ne.symm h)
          simp only [hp, ite_false] at h1
          simp only [hp', ite_false]
          by_cases h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5
          · simp [h25] at h1
          · simp only [h25, ite_false] at h1
            by_cases h5 : 5 ≤ (ω idx).val
            · simp [h5]
            · simp [h5] at h1
    have hf2 : edgeOutDir D P a idx (ω idx) = -1 → (frozenReg2 D P ω).arc w a = true := by
      intro h1
      unfold edgeOutDir at h1; rw [heq] at h1
      unfold canonPair at h1
      unfold frozenReg2; dsimp only
      simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        Bool.and_self, ite_true]
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have hnot : ¬ (w.val < a.val) := by omega
        simp only [hlt, ite_true] at h1
        simp only [hnot, ite_false, hidx']
        by_cases hp : P.part a ≠ P.part w
        · have hp' : P.part w ≠ P.part a := Ne.symm hp
          simp only [hp, ne_eq, not_false_eq_true, ite_true] at h1
          simp only [hp', ne_eq, not_false_eq_true, ite_true]
          by_cases hx : (ω idx).val < 4
          · simp [hx] at h1
          · simp only [decide_eq_true_eq]; omega
        · have hp' : ¬ (P.part w ≠ P.part a) := fun h => hp (Ne.symm h)
          simp only [hp, ite_false] at h1
          simp only [hp', ite_false]
          by_cases h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5
          · simp [h25] at h1
          · simp only [h25, ite_false] at h1
            by_cases h5 : 5 ≤ (ω idx).val
            · simp [h5]
            · simp [h5] at h1
      · have hnot : ¬ (a.val < w.val) := by omega
        simp only [hnot, ite_false, Ne.symm hne] at h1
        simp only [hgt, ite_true, hidx']
        by_cases hp : P.part w ≠ P.part a
        · simp only [hp, ne_eq, not_false_eq_true, ite_true] at h1 ⊢
          by_cases hx : (ω idx).val < 4
          · simp [hx]
          · simp [hx] at h1
        · simp only [hp, ite_false] at h1 ⊢
          by_cases h25 : 2 ≤ (ω idx).val ∧ (ω idx).val < 5
          · simp [h25.1, h25.2]
          · simp only [h25, ite_false] at h1
            by_cases h5 : 5 ≤ (ω idx).val <;> simp [h5] at h1
    refine ⟨fun h1 => completeOrient_preserves_frozen D P ω O (hf1 h1), fun h1 => ?_⟩
    have hTwa := completeOrient_preserves_frozen D P ω O (hf2 h1)
    cases hTaw : (completeOrient D P ω O).arc a w
    · rfl
    · exact False.elim (hOri.1 a w ⟨hTaw, hTwa⟩)
  unfold commonNeighborPairs countFin
  have haux : ∀ (l : List (Fin n)),
      (∀ w ∈ l, (digonGraph D).adj u w = true ∧ (digonGraph D).adj v w = true) →
      (l.filterMap fun w =>
        match findEdgeIdx (digonGraph D) u w, findEdgeIdx (digonGraph D) v w with
        | some i1, some i2 => some (i1, i2)
        | _, _ => none).countP (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤
      l.countP (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
        ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)) := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl 0
    | cons w ws ih =>
      intro hall
      have hw := hall w List.mem_cons_self
      obtain ⟨i1, hi1, hi1_eq⟩ := findEdgeIdx_some_of_adj (digonGraph D) hw.1
      obtain ⟨i2, hi2, hi2_eq⟩ := findEdgeIdx_some_of_adj (digonGraph D) hw.2
      simp only [List.filterMap_cons, hi1, hi2, List.countP_cons]
      have iht := ih (fun w' hw' => hall w' (List.mem_cons_of_mem w hw'))
      cases hdis : pairFrozenDisagree D P u v (i1, i2) (ω i1) (ω i2)
      · simp only [Bool.false_eq_true, ite_false]
        cases ((digonGraph D).adj u w && (digonGraph D).adj v w &&
          ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)) <;> simp <;> omega
      · have hTdiff : ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w) = true := by
          unfold pairFrozenDisagree at hdis
          simp only [decide_eq_true_eq] at hdis
          have h1 := hdir_T u w i1 hw.1 hi1 hi1_eq
          have h2 := hdir_T v w i2 hw.2 hi2 hi2_eq
          rcases hdis with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
          · rw [h1.1 hu1, h2.2 hv1]; rfl
          · rw [h1.2 hu1, h2.1 hv1]; rfl
        simp [hw.1, hw.2, hTdiff]
        omega
  have hle1 := haux ((List.finRange n).filter (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)) (fun w hw => by
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hw; exact hw)
  have hfm : ((List.finRange n).filter (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)).filterMap
      (fun w => match findEdgeIdx (digonGraph D) u w, findEdgeIdx (digonGraph D) v w with
        | some i1, some i2 => some (i1, i2) | _, _ => none) =
      commonNeighborPairs (digonGraph D) u v := by
    unfold commonNeighborPairs
    have hcongr : ∀ {α β : Type} (l : List α) (f g : α → Option β), (∀ x, f x = g x) →
        l.filterMap f = l.filterMap g := by
      intro α β l f g hfg; induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.filterMap_cons, hfg x]; cases g x <;> simp [ih]
    apply hcongr; intro w
    cases findEdgeIdx (digonGraph D) u w <;> cases findEdgeIdx (digonGraph D) v w <;> rfl
  have hle2 : ((List.finRange n).filter (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)).countP
      (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
        ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)) =
      (List.finRange n).countP (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
        ((completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)) := by
    have hfilt : ∀ {α : Type} (l : List α) (p q : α → Bool),
        (l.filter p).countP (fun x => p x && q x) = l.countP (fun x => p x && q x) := by
      intro α l p q; induction l with
      | nil => rfl
      | cons a t ih =>
        cases hp : p a
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, List.countP_cons, Bool.false_and, ih, Nat.add_zero]
        · simp only [List.filter_cons, hp, ite_true, List.countP_cons, Bool.true_and, ih]
    exact hfilt (List.finRange n)
      (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)
      (fun w => (completeOrient D P ω O).arc u w != (completeOrient D P ω O).arc v w)
  change (commonNeighborPairs (digonGraph D) u v).countP (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤ _
  rw [← hfm]
  exact Nat.le_trans hle1 (Nat.le_of_eq hle2)

private theorem sumFin_8 (f : Fin 8 → Nat) :
    sumFin 8 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  have hr : List.finRange 8 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] := rfl
  unfold sumFin; rw [hr]; simp only [sumList]; omega

/-- **Regime 2 Hakimi Cut-Set Tail Lemma (serves BOTH small and large `W ⊆ U_c`!):** -/
theorem reg2_hakimi_set_tails {n : Nat} (D : Digraph n) (P : ClusterPartition n) (c : Fin 3)
    (W : Fin n → Bool) (hWU : ∀ v, W v = true → P.part v = c)
    (B : Nat) (hB : 1 ≤ B)
    (he_le : edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) ≤
             B * (edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) / 25 + 1))
    (hcr_le : edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) ≤
              B * (edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) / 25 + 1)) :
    let M := (edgeListG (digonGraph D)).length
    let e := edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)
    let A := e / 25 + 1
    (16 ^ (e / 8) *
      sumProd 8 M (fun ω =>
        if 8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e then 1 else 0) ≤
      8 ^ M * 11 ^ (e / 8)) ∧
    ((2 * B + 1) ^ A *
      sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) then 1 else 0) ≤
      8 ^ M * (2 * B) ^ A) ∧
    ((2 * B + 1) ^ A *
      sumProd 8 M (fun ω => if (A : Int) ≤ -sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) then 1 else 0) ≤
      8 ^ M * (2 * B) ^ A) ∧
    ((2 * B + 1) ^ A *
      sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) then 1 else 0) ≤
      8 ^ M * (2 * B) ^ A) ∧
    ((2 * B + 1) ^ A *
      sumProd 8 M (fun ω => if (A : Int) ≤ -sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) then 1 else 0) ≤
      8 ^ M * (2 * B) ^ A) := by
  intro M e A
  have hint_eq : countFin (internalCutEdge D P c W) =
      edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by
    have hdisj : ∀ v, ¬ (W v = true ∧ (partSet P c v && !W v) = true) := by
      intro v ⟨a, b⟩; simp at b; rw [a] at b; simp at b
    rw [← countFin_edges_between_eq (digonGraph D) W (fun v => partSet P c v && !W v) hdisj]
    apply countFin_congr; intro i
    unfold internalCutEdge; dsimp only
    cases h1 : W (edgeAt (digonGraph D) i).1 <;> cases h2 : W (edgeAt (digonGraph D) i).2
    · simp
    · simp [partSet, hWU _ h2]
    · simp [partSet, hWU _ h1]
    · simp
  have hcr_eq : countFin (crossIncidentEdge D P c W) =
      edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) := by
    have hdisj : ∀ v, ¬ (W v = true ∧ (!partSet P c v) = true) := by
      intro v ⟨a, b⟩; simp [partSet, hWU v a] at b
    rw [← countFin_edges_between_eq (digonGraph D) W (fun v => !partSet P c v) hdisj]
    apply countFin_congr; intro i
    unfold crossIncidentEdge; dsimp only
    cases h1 : W (edgeAt (digonGraph D) i).1 <;> cases h2 : W (edgeAt (digonGraph D) i).2
    · simp
    · have h2c : P.part (edgeAt (digonGraph D) i).2 = c := hWU _ h2
      by_cases h1c : P.part (edgeAt (digonGraph D) i).1 = c
      · simp [partSet, h1c, h2c]
      · simp [partSet, h1c, h2c]
    · have h1c : P.part (edgeAt (digonGraph D) i).1 = c := hWU _ h1
      by_cases h2c : P.part (edgeAt (digonGraph D) i).2 = c
      · simp [partSet, h1c, h2c]
      · simp [partSet, h1c, h2c, Ne.symm h2c]
    · have h1c := hWU _ h1; have h2c := hWU _ h2
      simp [partSet, h1c, h2c]
  have hres_eq : ∀ ω : Fin M → Fin 8,
      edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) =
      countFin (fun i => internalCutEdge D P c W i && decide ((ω i).val < 2)) := by
    intro ω
    rw [← sumFin_eq_countFin]
    have hrew : sumFin M (fun i => if internalCutEdge D P c W i && decide ((ω i).val < 2) then 1 else 0) =
        sumFin M (fun i =>
          let a := (edgeAt (digonGraph D) i).1
          let b := (edgeAt (digonGraph D) i).2
          if (W a && (partSet P c b && !W b) && (reservoirClusterG D P ω c).adj a b) ||
             (W b && (partSet P c a && !W a) && (reservoirClusterG D P ω c).adj b a) then 1 else 0) := by
      apply sumFin_congr; intro i
      have hsp := edgeAt_spec (digonGraph D) i
      have hidx := findEdgeIdx_edgeAt (digonGraph D) i
      have hidx' : findEdgeIdx (digonGraph D) (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = some i := by
        rw [findEdgeIdx_symm]; exact hidx
      unfold internalCutEdge reservoirClusterG reservoirG; dsimp only
      by_cases h1 : W (edgeAt (digonGraph D) i).1 = true <;>
      by_cases h2 : W (edgeAt (digonGraph D) i).2 = true
      · simp [h1, h2]
      · have h1c := hWU _ h1
        have h2f : W (edgeAt (digonGraph D) i).2 = false := by cases h : W (edgeAt (digonGraph D) i).2; rfl; exact False.elim (h2 h)
        by_cases h2c : P.part (edgeAt (digonGraph D) i).2 = c
        · simp [partSet, h1, h2f, h1c, h2c, hsp.2, hidx]
        · simp [partSet, h1, h2f, h2c]
      · have h2c := hWU _ h2
        have h1f : W (edgeAt (digonGraph D) i).1 = false := by cases h : W (edgeAt (digonGraph D) i).1; rfl; exact False.elim (h1 h)
        by_cases h1c : P.part (edgeAt (digonGraph D) i).1 = c
        · have hadj' : (digonGraph D).adj (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = true := by
            rw [(digonGraph D).symm]; exact hsp.2
          simp [partSet, h1f, h2, h1c, h2c, hadj', hidx']
        · simp [partSet, h1f, h2, h1c]
      · have h1f : W (edgeAt (digonGraph D) i).1 = false := by cases h : W (edgeAt (digonGraph D) i).1; rfl; exact False.elim (h1 h)
        have h2f : W (edgeAt (digonGraph D) i).2 = false := by cases h : W (edgeAt (digonGraph D) i).2; rfl; exact False.elim (h2 h)
        simp [h1f, h2f]
    rw [hrew, sumFin_edgeListG_eq_sumPairs (digonGraph D) (fun a b =>
      if (W a && (partSet P c b && !W b) && (reservoirClusterG D P ω c).adj a b) ||
         (W b && (partSet P c a && !W a) && (reservoirClusterG D P ω c).adj b a) then 1 else 0)]
    have hsubG : ∀ a b, (reservoirClusterG D P ω c).adj a b = true → (digonGraph D).adj a b = true := by
      intro a b h; unfold reservoirClusterG reservoirG at h; dsimp only at h
      simp only [Bool.and_eq_true] at h; have hr := h.2
      split at hr
      · rename_i hc; exact hc.1
      · exact Bool.noConfusion hr
    have hsplit : sumFin n (fun a => sumFin n (fun b =>
        if decide (a.val < b.val) && (digonGraph D).adj a b then
          (if (W a && (partSet P c b && !W b) && (reservoirClusterG D P ω c).adj a b) ||
              (W b && (partSet P c a && !W a) && (reservoirClusterG D P ω c).adj b a) then 1 else 0)
        else 0)) =
        sumFin n (fun a => sumFin n (fun b =>
          if decide (a.val < b.val) && W a && (partSet P c b && !W b) && (reservoirClusterG D P ω c).adj a b then 1 else 0)) +
        sumFin n (fun a => sumFin n (fun b =>
          if decide (a.val < b.val) && W b && (partSet P c a && !W a) && (reservoirClusterG D P ω c).adj b a then 1 else 0)) := by
      rw [← sumFin_add]; apply sumFin_congr; intro a
      rw [← sumFin_add]; apply sumFin_congr; intro b
      cases hr : (reservoirClusterG D P ω c).adj a b
      · have hr' : (reservoirClusterG D P ω c).adj b a = false := by rw [(reservoirClusterG D P ω c).symm]; exact hr
        simp [hr']
      · have hr' : (reservoirClusterG D P ω c).adj b a = true := by rw [(reservoirClusterG D P ω c).symm]; exact hr
        have hg : (digonGraph D).adj a b = true := hsubG a b hr
        cases W a <;> cases W b <;> cases decide (a.val < b.val) <;> simp [hr', hg]
    rw [hsplit]
    have hswap : sumFin n (fun a => sumFin n (fun b =>
        if decide (a.val < b.val) && W b && (partSet P c a && !W a) && (reservoirClusterG D P ω c).adj b a then 1 else 0)) =
        sumFin n (fun a => sumFin n (fun b =>
          if decide (b.val < a.val) && W a && (partSet P c b && !W b) && (reservoirClusterG D P ω c).adj a b then 1 else 0)) := by
      rw [sumFin_comm]
    rw [hswap, ← sumFin_add]
    unfold edgesBetweenG
    symm
    apply sumFin_congr; intro a
    rw [← sumFin_add]
    cases hwa : W a
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumFin_congr _ (fun _ => 0) (fun b => by simp), sumFin_const]; simp
    · simp only [ite_true]; rw [← sumFin_eq_countFin]
      apply sumFin_congr; intro b
      by_cases hab : a = b
      · subst hab; simp [(reservoirClusterG D P ω c).loopless a]
      · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · have h2' : ¬ (b.val < a.val) := by omega
          cases (partSet P c b && !W b) <;> cases (reservoirClusterG D P ω c).adj a b <;> simp [h1, h2']
        · have h1' : ¬ (a.val < b.val) := by omega
          cases (partSet P c b && !W b) <;> cases (reservoirClusterG D P ω c).adj a b <;> simp [h1', h2]
  have hmgf_int_ok : ∀ (pos : Bool),
      sumFin 8 (fun x =>
        let s : Int := if pos then (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                       else -(if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
        if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) ≤
      4 * ((B + 1) * (B + 1) + B * B) := by
    intro pos
    have h2PQ : 2 * ((B + 1) * B) ≤ (B + 1) * (B + 1) + B * B := by
      have e1 : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have e2 : (B + 1) * B = B * B + B := by rw [Nat.add_mul, Nat.one_mul]
      omega
    cases pos <;> (rw [sumFin_8]; dsimp only; simp; omega)
  have hmgf_cross_ok : ∀ (pos : Bool),
      sumFin 8 (fun x =>
        let s : Int := if pos then (if x.val < 4 then 1 else -1) else -(if x.val < 4 then 1 else -1)
        if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) ≤
      4 * ((B + 1) * (B + 1) + B * B) := by
    intro pos
    cases pos <;> (rw [sumFin_8]; dsimp only; simp; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Reservoir lower tail
    have hrb := mgf_reservoir_bound (internalCutEdge D P c W)
    dsimp only at hrb
    rw [hint_eq] at hrb
    rw [sumProd_congr _ (fun ω => if 8 * countFin (fun i => internalCutEdge D P c W i && decide ((ω i).val < 2)) < e then 1 else 0)
      (fun ω => by rw [hres_eq ω])]
    exact hrb
  · -- 2. Δ_1 upper tail
    rw [sumProd_congr _ (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if internalCutEdge D P c W i then delta1CutSign D W i (ω i) else 0) then 1 else 0)
      (fun ω => by rw [sum_delta1_eq_cut_edges D P c W hWU ω])]
    exact mgf_signed_block (internalCutEdge D P c W) (delta1CutSign D W) B A hB (by rw [hint_eq]; exact he_le)
      (fun i x _ => by
        unfold delta1CutSign; dsimp only
        cases W (edgeAt (digonGraph D) i).1 <;> cases W (edgeAt (digonGraph D) i).2 <;>
        by_cases h25 : 2 ≤ x.val ∧ x.val < 5 <;> by_cases h5 : 5 ≤ x.val <;> simp [h25, h5])
      (fun i hi => by
        unfold internalCutEdge at hi; dsimp only at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
        rcases hi.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc : sumFin 8 (fun x => if delta1CutSign D W i x = 1 then (B + 1) * (B + 1)
              else if delta1CutSign D W i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if true then (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                               else -(if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold delta1CutSign; dsimp only; simp [h1, h2])
          rw [hc]; exact hmgf_int_ok true
        · have hc : sumFin 8 (fun x => if delta1CutSign D W i x = 1 then (B + 1) * (B + 1)
              else if delta1CutSign D W i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if false then (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                               else -(if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold delta1CutSign; dsimp only; simp [h1, h2])
          rw [hc]; exact hmgf_int_ok false)
  · -- 3. Δ_1 lower tail (negated sign)
    let negS : Fin M → Fin 8 → Int := fun i x => -delta1CutSign D W i x
    rw [sumProd_congr _ (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if internalCutEdge D P c W i then negS i (ω i) else 0) then 1 else 0)
      (fun ω => by
        rw [sum_delta1_eq_cut_edges D P c W hWU ω, ← sumFinInt_neg]
        congr 2; apply sumFinInt_congr; intro i; unfold negS; cases internalCutEdge D P c W i <;> simp)]
    exact mgf_signed_block (internalCutEdge D P c W) negS B A hB (by rw [hint_eq]; exact he_le)
      (fun i x _ => by
        unfold negS delta1CutSign; dsimp only
        cases W (edgeAt (digonGraph D) i).1 <;> cases W (edgeAt (digonGraph D) i).2 <;>
        by_cases h25 : 2 ≤ x.val ∧ x.val < 5 <;> by_cases h5 : 5 ≤ x.val <;> simp [h25, h5])
      (fun i hi => by
        unfold internalCutEdge at hi; dsimp only at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
        rcases hi.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc : sumFin 8 (fun x => if negS i x = 1 then (B + 1) * (B + 1)
              else if negS i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if false then (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                               else -(if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold negS delta1CutSign; dsimp only; simp [h1, h2])
          rw [hc]; exact hmgf_int_ok false
        · have hc : sumFin 8 (fun x => if negS i x = 1 then (B + 1) * (B + 1)
              else if negS i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if true then (if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                               else -(if 2 ≤ x.val ∧ x.val < 5 then 1 else if 5 ≤ x.val then -1 else 0)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold negS delta1CutSign; dsimp only; simp [h1, h2])
          rw [hc]; exact hmgf_int_ok true)
  · -- 4. Δ_cross upper tail
    rw [sumProd_congr _ (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if crossIncidentEdge D P c W i then deltaCrossCutSign D W i (ω i) else 0) then 1 else 0)
      (fun ω => by rw [sum_deltaCross_eq_cut_edges D P c W hWU ω])]
    exact mgf_signed_block (crossIncidentEdge D P c W) (deltaCrossCutSign D W) B A hB (by rw [hcr_eq]; exact hcr_le)
      (fun i x _ => by
        unfold deltaCrossCutSign; dsimp only
        cases W (edgeAt (digonGraph D) i).1 <;> cases W (edgeAt (digonGraph D) i).2 <;> by_cases hx : x.val < 4 <;> simp [hx])
      (fun i hi => by
        unfold crossIncidentEdge at hi; dsimp only at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
        rcases hi.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hw2 : W (edgeAt (digonGraph D) i).2 = false := by
            cases h : W (edgeAt (digonGraph D) i).2; rfl; simp [partSet, hWU _ h] at h2
          have hc : sumFin 8 (fun x => if deltaCrossCutSign D W i x = 1 then (B + 1) * (B + 1)
              else if deltaCrossCutSign D W i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if true then (if x.val < 4 then 1 else -1) else -(if x.val < 4 then 1 else -1)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold deltaCrossCutSign; dsimp only; simp [h1, hw2])
          rw [hc]; exact hmgf_cross_ok true
        · have hw1 : W (edgeAt (digonGraph D) i).1 = false := by
            cases h : W (edgeAt (digonGraph D) i).1; rfl; simp [partSet, hWU _ h] at h1
          have hc : sumFin 8 (fun x => if deltaCrossCutSign D W i x = 1 then (B + 1) * (B + 1)
              else if deltaCrossCutSign D W i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if false then (if x.val < 4 then 1 else -1) else -(if x.val < 4 then 1 else -1)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold deltaCrossCutSign; dsimp only; simp [hw1, h2])
          rw [hc]; exact hmgf_cross_ok false)
  · -- 5. Δ_cross lower tail (negated sign)
    let negS : Fin M → Fin 8 → Int := fun i x => -deltaCrossCutSign D W i x
    rw [sumProd_congr _ (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if crossIncidentEdge D P c W i then negS i (ω i) else 0) then 1 else 0)
      (fun ω => by
        rw [sum_deltaCross_eq_cut_edges D P c W hWU ω, ← sumFinInt_neg]
        congr 2; apply sumFinInt_congr; intro i; unfold negS; cases crossIncidentEdge D P c W i <;> simp)]
    exact mgf_signed_block (crossIncidentEdge D P c W) negS B A hB (by rw [hcr_eq]; exact hcr_le)
      (fun i x _ => by
        unfold negS deltaCrossCutSign; dsimp only
        cases W (edgeAt (digonGraph D) i).1 <;> cases W (edgeAt (digonGraph D) i).2 <;> by_cases hx : x.val < 4 <;> simp [hx])
      (fun i hi => by
        unfold crossIncidentEdge at hi; dsimp only at hi
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
        rcases hi.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hw2 : W (edgeAt (digonGraph D) i).2 = false := by
            cases h : W (edgeAt (digonGraph D) i).2; rfl; simp [partSet, hWU _ h] at h2
          have hc : sumFin 8 (fun x => if negS i x = 1 then (B + 1) * (B + 1)
              else if negS i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if false then (if x.val < 4 then 1 else -1) else -(if x.val < 4 then 1 else -1)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold negS deltaCrossCutSign; dsimp only; simp [h1, hw2])
          rw [hc]; exact hmgf_cross_ok false
        · have hw1 : W (edgeAt (digonGraph D) i).1 = false := by
            cases h : W (edgeAt (digonGraph D) i).1; rfl; simp [partSet, hWU _ h] at h1
          have hc : sumFin 8 (fun x => if negS i x = 1 then (B + 1) * (B + 1)
              else if negS i x = 0 then (B + 1) * B else B * B) =
              sumFin 8 (fun x =>
                let s : Int := if true then (if x.val < 4 then 1 else -1) else -(if x.val < 4 then 1 else -1)
                if s = 1 then (B + 1) * (B + 1) else if s = 0 then (B + 1) * B else B * B) :=
            sumFin_congr _ _ (fun x => by unfold negS deltaCrossCutSign; dsimp only; simp [hw1, h2])
          rw [hc]; exact hmgf_cross_ok true)

end KStrongThresholdCert
