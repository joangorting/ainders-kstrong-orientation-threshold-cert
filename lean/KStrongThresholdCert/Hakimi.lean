/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Hakimi's Graph Orientation Theorem (complete pure Lean 4 proof via augmenting-path
discrepancy minimization) + 3-Cluster Parity Matching + Reservoir Degree Repair.
-/
import KStrongThresholdCert.PartitionLemma

namespace KStrongThresholdCert

/-- `O` is an orientation of a simple undirected graph `H`: oriented, subdigraph of `H`,
    and every edge of `H` receives at least one direction. -/
def IsGraphOrientation {n : Nat} (O : Digraph n) (H : SimpleGraph n) : Prop :=
  IsOriented O ∧
  (∀ u v : Fin n, O.arc u v = true → H.adj u v = true) ∧
  (∀ u v : Fin n, H.adj u v = true → O.arc u v = true ∨ O.arc v u = true)

/-- Canonical orientation of `H`: direct every edge from smaller index to larger index. -/
def canonOrient {n : Nat} (H : SimpleGraph n) : Digraph n where
  arc u v := decide (u.val < v.val) && H.adj u v
  loopless v := by simp [H.loopless v]

theorem canonOrient_isGraphOrientation {n : Nat} (H : SimpleGraph n) :
    IsGraphOrientation (canonOrient H) H := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v ⟨h1, h2⟩
    simp [canonOrient] at h1 h2
    omega
  · intro u v h
    simp [canonOrient] at h; exact h.2
  · intro u v h
    have hne : u ≠ v := fun heq => by subst heq; rw [H.loopless u] at h; exact Bool.noConfusion h
    have hv : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
    rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
    · left; simp [canonOrient, hlt, h]
    · right; simp [canonOrient, hgt, H.symm v u, h]

/-- Flipping a single arc `u → v` to `v → u` in a graph orientation `O`. -/
def flipArc {n : Nat} (O : Digraph n) (u v : Fin n) : Digraph n where
  arc a b :=
    if a = u ∧ b = v then false
    else if a = v ∧ b = u then true
    else O.arc a b
  loopless a := by
    by_cases h1 : a = u ∧ a = v
    · exact ite_eq_left h1
    · by_cases h2 : a = v ∧ a = u
      · exact False.elim (h1 ⟨h2.2, h2.1⟩)
      · simp [h1, h2, O.loopless a]

theorem flipArc_isGraphOrientation {n : Nat} {O : Digraph n} {H : SimpleGraph n}
    (hO : IsGraphOrientation O H) {u v : Fin n} (huv : O.arc u v = true) :
    IsGraphOrientation (flipArc O u v) H := by
  have hne : u ≠ v := fun h => by subst h; rw [O.loopless u] at huv; exact Bool.noConfusion huv
  have hvu : O.arc v u = false := by
    cases h : O.arc v u; rfl; exact False.elim (hO.1 u v ⟨huv, h⟩)
  have hadj : H.adj u v = true := hO.2.1 u v huv
  refine ⟨?_, ?_, ?_⟩
  · intro a b ⟨h1, h2⟩
    unfold flipArc at h1 h2; dsimp only at h1 h2
    by_cases hab : a = u ∧ b = v
    · simp [hab] at h1
    · by_cases hba : a = v ∧ b = u
      · simp [hba.1, hba.2] at h2
      · simp [hab, hba] at h1
        have hba' : ¬ (b = u ∧ a = v) := fun h => hba ⟨h.2, h.1⟩
        have hab' : ¬ (b = v ∧ a = u) := fun h => hab ⟨h.2, h.1⟩
        simp [hba', hab'] at h2
        exact hO.1 a b ⟨h1, h2⟩
  · intro a b h
    unfold flipArc at h; dsimp only at h
    by_cases hab : a = u ∧ b = v
    · simp [hab] at h
    · by_cases hba : a = v ∧ b = u
      · rw [hba.1, hba.2, H.symm]; exact hadj
      · simp [hab, hba] at h
        exact hO.2.1 a b h
  · intro a b h
    unfold flipArc; dsimp only
    by_cases hab : a = u ∧ b = v
    · right; simp [hab.1, hab.2, Ne.symm hne]
    · by_cases hba : a = v ∧ b = u
      · left; simp [hba.1, hba.2, Ne.symm hne]
      · have hba' : ¬ (b = u ∧ a = v) := fun h' => hba ⟨h'.2, h'.1⟩
        have hab' : ¬ (b = v ∧ a = u) := fun h' => hab ⟨h'.2, h'.1⟩
        simp [hab, hba, hba', hab']
        exact hO.2.2 a b h

theorem flipArc_outDeg_u {n : Nat} {O : Digraph n} (_hO : IsOriented O)
    {u v : Fin n} (huv : O.arc u v = true) :
    outDeg (flipArc O u v) u + 1 = outDeg O u := by
  have hne : u ≠ v := fun h => by subst h; rw [O.loopless u] at huv; exact Bool.noConfusion huv
  unfold outDeg
  have heq : countFin (fun w => (flipArc O u v).arc u w) =
             countFin (fun w => O.arc u w && decide (w ≠ v)) := by
    apply countFin_congr; intro w
    unfold flipArc; dsimp only
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv, hne]
  rw [heq]
  exact countFin_erase_single (fun w => O.arc u w) v huv

theorem flipArc_outDeg_v {n : Nat} {O : Digraph n} (hO : IsOriented O)
    {u v : Fin n} (huv : O.arc u v = true) :
    outDeg (flipArc O u v) v = outDeg O v + 1 := by
  have hne : u ≠ v := fun h => by subst h; rw [O.loopless u] at huv; exact Bool.noConfusion huv
  have hvu : O.arc v u = false := by
    cases h : O.arc v u; rfl; exact False.elim (hO u v ⟨huv, h⟩)
  unfold outDeg
  have heq : countFin (fun w => (flipArc O u v).arc v w) =
             countFin (fun w => O.arc v w || decide (w = u)) := by
    apply countFin_congr; intro w
    unfold flipArc; dsimp only
    by_cases hwu : w = u
    · subst hwu; simp [Ne.symm hne]
    · simp [hwu, Ne.symm hne]
  rw [heq]
  exact countFin_insert_single (fun w => O.arc v w) u hvu

theorem flipArc_outDeg_other {n : Nat} (O : Digraph n) {u v w : Fin n}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    outDeg (flipArc O u v) w = outDeg O w := by
  unfold outDeg
  apply countFin_congr; intro x
  unfold flipArc; dsimp only
  simp [hwu, hwv]

/-- Key augmenting-path lemma: if `t` is reachable from `s` in `d` steps (`s ≠ t`),
    then there exists an orientation `O'` of `H` transferring 1 unit of out-degree from `s` to `t`
    while keeping every other vertex's out-degree unchanged. -/
theorem exists_orient_step_transfer {n : Nat} {H : SimpleGraph n} :
    ∀ (d : Nat) (O : Digraph n), IsGraphOrientation O H →
    ∀ (s t : Fin n), s ≠ t → reachSteps O (fun _ => false) s d t = true →
    ∃ O' : Digraph n, IsGraphOrientation O' H ∧
      outDeg O' s + 1 = outDeg O s ∧
      outDeg O' t = outDeg O t + 1 ∧
      ∀ w : Fin n, w ≠ s → w ≠ t → outDeg O' w = outDeg O w := by
  intro d
  induction d with
  | zero =>
    intro O _ s t hne hr
    simp [reachSteps] at hr
    exact False.elim (hne hr.symm)
  | succ d ih =>
    intro O hO s t hne hr
    -- First check if t is already reachable in d steps:
    cases hd : reachSteps O (fun _ => false) s d t
    · -- Not reachable in d steps => there is y reachable in d steps with arc y → t!
      simp only [reachSteps, hd, Bool.false_or, Bool.not_false, Bool.true_and, List.any_eq_true,
        Bool.and_eq_true] at hr
      obtain ⟨y, _, hy_reach, hyt⟩ := hr
      by_cases hys : y = s
      · subst hys
        refine ⟨flipArc O y t, flipArc_isGraphOrientation hO hyt,
          flipArc_outDeg_u hO.1 hyt, flipArc_outDeg_v hO.1 hyt,
          fun w hws hwt => flipArc_outDeg_other O hws hwt⟩
      · have hyt_ne : y ≠ t := fun h => by subst h; rw [O.loopless y] at hyt; exact Bool.noConfusion hyt
        -- Flip y → t first to get O1; since t is NOT reachable in ≤ d steps in O,
        -- reachSteps O1 false s j x = true for every j ≤ d and x with reachSteps O false s j x = true!
        let O1 := flipArc O y t
        have hO1 : IsGraphOrientation O1 H := flipArc_isGraphOrientation hO hyt
        have hreach1 : ∀ j ≤ d, ∀ x : Fin n,
            reachSteps O (fun _ => false) s j x = true →
            reachSteps O1 (fun _ => false) s j x = true := by
          intro j
          induction j with
          | zero =>
            intro _ x hx; simp [reachSteps] at hx ⊢; exact hx
          | succ j ihj =>
            intro hj x hx
            have hx_ne_t : x ≠ t := by
              intro hxt; subst hxt
              have hle := reachSteps_le_mono O (fun _ => false) s hj x hx
              rw [hd] at hle; exact Bool.noConfusion hle
            simp only [reachSteps, Bool.or_eq_true, Bool.not_false, Bool.true_and,
              List.any_eq_true, Bool.and_eq_true] at hx ⊢
            rcases hx with hprev | ⟨z, _, hz, hzx⟩
            · left; exact ihj (by omega) x hprev
            · right
              have hz_ne_t : z ≠ t := by
                intro hzt; subst hzt
                have hle := reachSteps_le_mono O (fun _ => false) s (show j ≤ d by omega) z hz
                rw [hd] at hle; exact Bool.noConfusion hle
              refine ⟨z, List.mem_finRange z, ihj (by omega) z hz, ?_⟩
              -- Since z ≠ t and x ≠ t, O1.arc z x = O.arc z x!
              change (if z = y ∧ x = t then false else if z = t ∧ x = y then true else O.arc z x) = true
              simp [hx_ne_t, hz_ne_t, hzx]
        have hy_reach1 : reachSteps O1 (fun _ => false) s d y = true :=
          hreach1 d (Nat.le_refl d) y hy_reach
        obtain ⟨O2, hO2, hs2, hy2, hoth2⟩ := ih O1 hO1 s y (Ne.symm hys) hy_reach1
        have hO1_s : outDeg O1 s = outDeg O s := flipArc_outDeg_other O (Ne.symm hys) hne
        have hO1_y : outDeg O1 y + 1 = outDeg O y := flipArc_outDeg_u hO.1 hyt
        have hO1_t : outDeg O1 t = outDeg O t + 1 := flipArc_outDeg_v hO.1 hyt
        refine ⟨O2, hO2, by omega, ?_, ?_⟩
        · have ht2 : outDeg O2 t = outDeg O1 t := hoth2 t (Ne.symm hne) (Ne.symm hyt_ne)
          omega
        · intro w hws hwt
          by_cases hwy : w = y
          · subst hwy; omega
          · have h1 := hoth2 w hws hwy
            have h2 : outDeg O1 w = outDeg O w := flipArc_outDeg_other O hwy hwt
            omega
    · exact ih O hO s t hne hd

/-- Closed-set out-degree sum equals internal edges of `H[R]`:
    for any `IsGraphOrientation O H` and subset `R` closed under outgoing arcs of `O`,
    `∑_{u ∈ R} outDeg O u = internalEdgesG H R`. -/
theorem sum_outDeg_closed_eq_internalEdgesG {n : Nat} {O : Digraph n} {H : SimpleGraph n}
    (hO : IsGraphOrientation O H) (R : Fin n → Bool)
    (hclosed : ∀ u v : Fin n, R u = true → O.arc u v = true → R v = true) :
    sumFin n (fun u => if R u then outDeg O u else 0) = internalEdgesG H R := by
  -- Show 2 * sum = edgesBetweenG H R R = 2 * internalEdgesG H R!
  have h1 : sumFin n (fun u => if R u then outDeg O u else 0) = arcsBetween O R R := by
    unfold arcsBetween outDeg
    apply sumFin_congr; intro u
    cases hu : R u
    · simp
    · simp only [ite_true]
      apply countFin_congr; intro v
      cases huv : O.arc u v
      · simp
      · simp [hclosed u v hu huv]
  have h2 : arcsBetween O R R + arcsBetween (revDigraph O) R R = edgesBetweenG H R R := by
    unfold arcsBetween revDigraph edgesBetweenG
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    cases hu : R u
    · simp
    · simp only [ite_true]
      rw [countFin_disjoint_add]
      · apply countFin_congr; intro v
        cases hv : R v
        · simp
        · simp only [Bool.true_and]
          cases hH : H.adj u v
          · have h1' : O.arc u v = false := by
              cases h : O.arc u v; rfl; exfalso; have := hO.2.1 u v h; rw [hH] at this; exact Bool.noConfusion this
            have h2' : O.arc v u = false := by
              cases h : O.arc v u; rfl; exfalso; have := hO.2.1 v u h; rw [H.symm, hH] at this; exact Bool.noConfusion this
            simp [h1', h2']
          · rcases hO.2.2 u v hH with h1' | h2'
            · simp [h1']
            · simp [h2']
      · intro v ⟨a, b⟩; simp at a b; exact hO.1 u v ⟨a.2, b.2⟩
  have hrev := arcsBetween_rev O R R
  have hhand := sum_internal_deg_eq_two_mul_internalEdgesG H R
  omega

/-- L1 discrepancy between `outDeg O` and target `f`. -/
def orientDisc {n : Nat} (O : Digraph n) (f : Fin n → Nat) : Nat :=
  sumFin n (fun v => if f v ≤ outDeg O v then outDeg O v - f v else f v - outDeg O v)

/-- **Hakimi's Graph Orientation Theorem (100% pure Lean 4, zero Mathlib):**
    A finite simple graph `H` admits an orientation `O` with out-degrees `f` if
    `∑_v f(v) = |E(H)|` and `∀ W, |E(H[W])| ≤ ∑_{v ∈ W} f(v)`. -/
theorem hakimi_orientation {n : Nat} (H : SimpleGraph n) (f : Fin n → Nat)
    (htot : sumFin n f = internalEdgesG H (fun _ => true))
    (hcut : ∀ W : Fin n → Bool, internalEdgesG H W ≤ sumFin n (fun v => if W v then f v else 0)) :
    ∃ O : Digraph n, IsGraphOrientation O H ∧ ∀ v : Fin n, outDeg O v = f v := by
  suffices hind : ∀ D : Nat, ∀ O : Digraph n, IsGraphOrientation O H → orientDisc O f = D →
      ∃ O' : Digraph n, IsGraphOrientation O' H ∧ ∀ v : Fin n, outDeg O' v = f v by
    exact hind (orientDisc (canonOrient H) f) (canonOrient H) (canonOrient_isGraphOrientation H) rfl
  intro D
  refine Nat.strongRecOn D ?_
  intro D ih O hO hD
  by_cases hD0 : D = 0
  · refine ⟨O, hO, fun v => ?_⟩
    have hle := sumFin_le_of_elem (fun x => if f x ≤ outDeg O x then outDeg O x - f x else f x - outDeg O x) v
    change (if f v ≤ outDeg O v then outDeg O v - f v else f v - outDeg O v) ≤ orientDisc O f at hle
    rw [hD, hD0] at hle
    by_cases hfv : f v ≤ outDeg O v <;> simp [hfv] at hle <;> omega
  · -- D > 0: since sum (outDeg O) = |E(H)| = sum f, there must exist a surplus vertex s with f s < outDeg O s!
    have hsumO : sumFin n (outDeg O) = sumFin n f := by
      have hcl := sum_outDeg_closed_eq_internalEdgesG hO (fun _ => true) (fun _ _ _ _ => rfl)
      have heq : sumFin n (fun u => if true then outDeg O u else 0) = sumFin n (outDeg O) :=
        sumFin_congr _ _ (fun _ => rfl)
      rw [heq] at hcl
      omega
    have hex_s : ∃ s : Fin n, f s < outDeg O s := by
      apply Classical.byContradiction
      intro hno
      have hle_all : ∀ v : Fin n, outDeg O v ≤ f v := fun v =>
        Classical.byContradiction fun h => hno ⟨v, by omega⟩
      have heq_all : ∀ v : Fin n, outDeg O v = f v := by
        intro v
        have h1 : sumFin n f = sumFin n (outDeg O) + sumFin n (fun x => f x - outDeg O x) := by
          rw [← sumFin_add]
          apply sumFin_congr; intro x; have := hle_all x; omega
        have h2 := sumFin_le_of_elem (fun x => f x - outDeg O x) v
        have h3 := hle_all v
        omega
      have hzero : orientDisc O f = 0 := by
        unfold orientDisc
        rw [sumFin_congr _ (fun _ => 0) (fun v => by rw [heq_all v]; simp), sumFin_const]
        simp
      omega
    obtain ⟨s, hs⟩ := hex_s
    let R : Fin n → Bool := reachSteps O (fun _ => false) s n
    have hRs : R s = true :=
      (reachSteps_iff_reachAvoiding O (fun _ => false) s s).mpr (ReachAvoiding.refl rfl)
    have hRclosed : ∀ u v : Fin n, R u = true → O.arc u v = true → R v = true := by
      intro u v hu huv
      have hstep := reachSteps_step_closed O (fun _ => false) s n u v hu huv rfl
      rw [reachSteps_stabilizes_by_n O (fun _ => false) s v] at hstep
      exact hstep
    by_cases hex_t : ∃ t : Fin n, R t = true ∧ outDeg O t < f t
    · -- Augment along s →* t: strictly decreases orientDisc by 2!
      obtain ⟨t, hRt, ht⟩ := hex_t
      have hst : s ≠ t := fun h => by subst h; omega
      obtain ⟨O', hO', hs', ht', hoth'⟩ := exists_orient_step_transfer n O hO s t hst hRt
      have hdisc_lt : orientDisc O' f < D := by
        rw [← hD]
        -- Compare orientDisc term-by-term: drops by 1 at s, drops by 1 at t, unchanged elsewhere!
        let g : Digraph n → Fin n → Nat :=
          fun Q v => if f v ≤ outDeg Q v then outDeg Q v - f v else f v - outDeg Q v
        have hsplit : ∀ Q : Digraph n, orientDisc Q f =
            g Q s + g Q t + sumFin n (fun v => if decide (v ≠ s) && decide (v ≠ t) then g Q v else 0) := by
          intro Q
          change sumFin n (g Q) = _
          have h1 := sumFin_split_bool (fun v => decide (v = s)) (g Q)
          have h1a : sumFin n (fun v => if decide (v = s) then g Q v else 0) = g Q s := by
            rw [sumFin_congr _ (fun v => if v = s then g Q v else 0) (fun v => by by_cases h : v = s <;> simp [h])]
            exact sumFin_single s (g Q)
          have h2 := sumFin_split_bool (fun v => decide (v = t)) (fun v => if !decide (v = s) then g Q v else 0)
          have h2a : sumFin n (fun v => if decide (v = t) then (if !decide (v = s) then g Q v else 0) else 0) = g Q t := by
            rw [sumFin_congr _ (fun v => if v = t then g Q v else 0) (fun v => by
              by_cases h : v = t
              · subst h; simp [Ne.symm hst]
              · simp [h])]
            exact sumFin_single t (g Q)
          have h2b : sumFin n (fun v => if !decide (v = t) then (if !decide (v = s) then g Q v else 0) else 0) =
              sumFin n (fun v => if decide (v ≠ s) && decide (v ≠ t) then g Q v else 0) := by
            apply sumFin_congr; intro v
            by_cases hv1 : v = s <;> by_cases hv2 : v = t <;> simp [hv1, hv2]
          omega
        have hrest : sumFin n (fun v => if decide (v ≠ s) && decide (v ≠ t) then g O' v else 0) =
                     sumFin n (fun v => if decide (v ≠ s) && decide (v ≠ t) then g O v else 0) := by
          apply sumFin_congr; intro v
          by_cases hv1 : v = s
          · simp [hv1]
          · by_cases hv2 : v = t
            · simp [hv2]
            · simp only [decide_eq_true hv1, decide_eq_true hv2, Bool.and_self, ite_true, g]
              rw [hoth' v hv1 hv2]
        have hgs : g O' s + 1 = g O s := by
          unfold g; split <;> split <;> omega
        have hgt : g O' t + 1 = g O t := by
          unfold g; split <;> split <;> omega
        rw [hsplit O', hsplit O, hrest]
        omega
      exact ih (orientDisc O' f) hdisc_lt O' hO' rfl
    · -- No deficit vertex in R: then sum_{v ∈ R} f v < sum_{v ∈ R} outDeg O v = internalEdgesG H R,
      -- contradicting hcut R!
      exfalso
      have hge_R : ∀ v : Fin n, R v = true → f v ≤ outDeg O v := fun v hv =>
        Classical.byContradiction fun hlt => hex_t ⟨v, hv, by omega⟩
      have hstrict : sumFin n (fun v => if R v then f v else 0) <
                     sumFin n (fun v => if R v then outDeg O v else 0) := by
        have hsplit : ∀ h : Fin n → Nat, sumFin n (fun v => if R v then h v else 0) =
            h s + sumFin n (fun v => if R v && decide (v ≠ s) then h v else 0) := by
          intro h
          have h1 := sumFin_split_bool (fun v => decide (v = s)) (fun v => if R v then h v else 0)
          have h1a : sumFin n (fun v => if decide (v = s) then (if R v then h v else 0) else 0) = h s := by
            rw [sumFin_congr _ (fun v => if v = s then h v else 0) (fun v => by
              by_cases hv : v = s
              · subst hv; simp [hRs]
              · simp [hv])]
            exact sumFin_single s h
          have h1b : sumFin n (fun v => if !decide (v = s) then (if R v then h v else 0) else 0) =
              sumFin n (fun v => if R v && decide (v ≠ s) then h v else 0) := by
            apply sumFin_congr; intro v
            by_cases hv : v = s <;> cases R v <;> simp [hv]
          omega
        rw [hsplit f, hsplit (outDeg O)]
        have hrest_le : sumFin n (fun v => if R v && decide (v ≠ s) then f v else 0) ≤
                        sumFin n (fun v => if R v && decide (v ≠ s) then outDeg O v else 0) := by
          apply sumFin_mono; intro v
          cases hv : R v
          · simp
          · by_cases hvs : v = s
            · simp [hvs]
            · simp [hvs, hge_R v hv]
        omega
      have hcl := sum_outDeg_closed_eq_internalEdgesG hO R hRclosed
      have hcutR := hcut R
      omega

/-! ### 3-Cluster Parity Matching & Reservoir Degree Repair -/

/-- Choose prescribed cross-pool net signs `(σ01, σ02, σ12) ∈ {-1, 0, +1}^3` matching parities
    `(m01 % 2, m02 % 2, m12 % 2)` so every cluster net sum `Σ_i ∈ {-1, 0, +1}`. -/
def chooseCrossSigns (m01 m02 m12 : Nat) : Int × Int × Int :=
  if m01 % 2 = 0 then
    if m02 % 2 = 0 then
      if m12 % 2 = 0 then (0, 0, 0) else (0, 0, 1)
    else
      if m12 % 2 = 0 then (0, 1, 0) else (0, 1, -1)
  else
    if m02 % 2 = 0 then
      if m12 % 2 = 0 then (1, 0, 0) else (1, 0, 1)
    else
      if m12 % 2 = 0 then (1, -1, 0) else (1, -1, 1)

/-- Resulting cluster net imbalance `Σ_i` for `i : Fin 3` given `(σ01, σ02, σ12)`. -/
def clusterNetSum (σ : Int × Int × Int) (i : Fin 3) : Int :=
  match i with
  | ⟨0, _⟩ => σ.1 + σ.2.1
  | ⟨1, _⟩ => -σ.1 + σ.2.2
  | ⟨2, _⟩ => -σ.2.1 - σ.2.2

theorem chooseCrossSigns_spec (m01 m02 m12 : Nat) :
    let σ := chooseCrossSigns m01 m02 m12
    (σ.1 = -1 ∨ σ.1 = 0 ∨ σ.1 = 1) ∧
    (σ.2.1 = -1 ∨ σ.2.1 = 0 ∨ σ.2.1 = 1) ∧
    (σ.2.2 = -1 ∨ σ.2.2 = 0 ∨ σ.2.2 = 1) ∧
    ((m01 : Int) + σ.1) % 2 = 0 ∧
    ((m02 : Int) + σ.2.1) % 2 = 0 ∧
    ((m12 : Int) + σ.2.2) % 2 = 0 ∧
    (m01 = 0 → σ.1 = 0) ∧
    (m02 = 0 → σ.2.1 = 0) ∧
    (m12 = 0 → σ.2.2 = 0) ∧
    (∀ i : Fin 3, clusterNetSum σ i = -1 ∨ clusterNetSum σ i = 0 ∨ clusterNetSum σ i = 1) ∧
    (((m01 + m02 : Nat) : Int) - clusterNetSum σ ⟨0, by omega⟩) % 2 = 0 ∧
    (((m01 + m12 : Nat) : Int) - clusterNetSum σ ⟨1, by omega⟩) % 2 = 0 ∧
    (((m02 + m12 : Nat) : Int) - clusterNetSum σ ⟨2, by omega⟩) % 2 = 0 := by
  have h1 : m01 % 2 = 0 ∨ m01 % 2 = 1 := by omega
  have h2 : m02 % 2 = 0 ∨ m02 % 2 = 1 := by omega
  have h3 : m12 % 2 = 0 ∨ m12 % 2 = 1 := by omega
  dsimp only
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals
    simp only [chooseCrossSigns, clusterNetSum, h1, h2, h3, ite_true, ite_false,
      Nat.one_ne_zero]
    refine ⟨by simp, by simp, by simp, by omega, by omega, by omega,
            fun h => by subst h; simp at *; try omega,
            fun h => by subst h; simp at *; try omega,
            fun h => by subst h; simp at *; try omega, ?_, by omega, by omega, by omega⟩
    intro i
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp

/-- Given a subset `U` of `Fin n`, a parity predicate `isOdd : Fin n → Bool`, and target `S_tgt ∈ {-1, 0, +1}`
    with `(countFin (fun v => U v && isOdd v) : Int) ≡ S_tgt (mod 2)`, construct `τ : Fin n → Int`
    supported on `U` with `τ v ∈ {-1, 0, +1}`, `τ v = 0 ↔ !isOdd v`, and `∑_{v ∈ U} τ v = S_tgt`. -/
theorem exists_vertex_targets_on_cluster {n : Nat} (U isOdd : Fin n → Bool) (S_tgt : Int)
    (hS_tgt : S_tgt = -1 ∨ S_tgt = 0 ∨ S_tgt = 1)
    (hpar : ((countFin (fun v => U v && isOdd v) : Nat) : Int) % 2 = (if S_tgt = 0 then 0 else 1)) :
    ∃ τ : Fin n → Int,
      (∀ v, U v = false → τ v = 0) ∧
      (∀ v, U v = true → isOdd v = false → τ v = 0) ∧
      (∀ v, U v = true → isOdd v = true → (τ v = 1 ∨ τ v = -1)) ∧
      sumFinInt n (fun v => if U v then τ v else 0) = S_tgt := by
  -- Assign +1 to the first `p = (o + S_tgt)/2` vertices in `U ∩ isOdd`, and -1 to the rest!
  let o := countFin (fun v => U v && isOdd v)
  have hp_nat : ∃ p : Nat, 2 * p ≤ 2 * o ∧ (2 * (p : Int) - (o : Int) = S_tgt) := by
    rcases hS_tgt with rfl | rfl | rfl
    · refine ⟨(o - 1) / 2, by omega, by omega⟩
    · refine ⟨o / 2, by omega, by omega⟩
    · refine ⟨(o + 1) / 2, by omega, by omega⟩
  obtain ⟨p, hpo, hp_eq⟩ := hp_nat
  -- Define τ(v) by counting how many odd vertices of U precede v:
  let rank : Fin n → Nat := fun v =>
    countFin (fun w => decide (w.val < v.val) && U w && isOdd w)
  let τ : Fin n → Int := fun v =>
    if U v && isOdd v then (if rank v < p then 1 else -1) else 0
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp [τ, hv]
  · intro v _ ho; simp [τ, ho]
  · intro v hu ho; simp only [τ, hu, ho, Bool.and_self, ite_true]
    split <;> simp
  · -- Prove ∑_{v ∈ U} τ v = 2 * p - o = Σ!
    -- Show count of v with U v && isOdd v && rank v < p equals p!
    have hcount_lt : ∀ m ≤ o, countFin (fun v => U v && isOdd v && decide (rank v < m)) = m := by
      intro m
      induction m with
      | zero =>
        intro _
        calc countFin (fun v => U v && isOdd v && decide (rank v < 0))
            = countFin (fun _ : Fin n => false) := countFin_congr _ _ (fun v => by simp)
          _ = 0 := countFin_false n
      | succ m ih =>
        intro hm
        -- Show there is a UNIQUE vertex v0 with U v0 && isOdd v0 && rank v0 = m!
        -- By induction on `k ≤ n`, the count of elements in `{0..k-1} ∩ (U ∩ isOdd)`
        -- with `rank < t` equals `min (count_in_prefix k) t`.
        suffices hpref : ∀ k ≤ n, ∀ t : Nat,
            countFin (fun v => decide (v.val < k) && U v && isOdd v && decide (rank v < t)) =
            min (countFin (fun v => decide (v.val < k) && U v && isOdd v)) t by
          have hfull := hpref n (Nat.le_refl n) (m + 1)
          have he1 : countFin (fun v => decide (v.val < n) && U v && isOdd v && decide (rank v < m + 1)) =
                     countFin (fun v => U v && isOdd v && decide (rank v < m + 1)) :=
            countFin_congr _ _ (fun v => by simp [v.isLt])
          have he2 : countFin (fun v => decide (v.val < n) && U v && isOdd v) = o :=
            countFin_congr _ _ (fun v => by simp [v.isLt])
          rw [he1, he2] at hfull
          omega
        intro k
        induction k with
        | zero =>
          intro _ t
          have h0 : countFin (fun v : Fin n => decide (v.val < 0) && U v && isOdd v) = 0 := by
            calc _ = countFin (fun _ : Fin n => false) := countFin_congr _ _ (fun v => by simp)
              _ = 0 := countFin_false n
          have h0' : countFin (fun v : Fin n => decide (v.val < 0) && U v && isOdd v && decide (rank v < t)) = 0 := by
            calc _ = countFin (fun _ : Fin n => false) := countFin_congr _ _ (fun v => by simp)
              _ = 0 := countFin_false n
          rw [h0, h0']; simp
        | succ k ihk =>
          intro hk t
          let vk : Fin n := ⟨k, hk⟩
          have hsplit1 : countFin (fun v => decide (v.val < k + 1) && U v && isOdd v) =
              countFin (fun v => decide (v.val < k) && U v && isOdd v) +
              (if U vk && isOdd vk then 1 else 0) := by
            have hd := countFin_disjoint_add
              (fun v => decide (v.val < k) && U v && isOdd v)
              (fun v => decide (v = vk) && U v && isOdd v)
              (fun v ⟨a, b⟩ => by
                simp at a b
                have : v.val = k := congrArg Fin.val b.1.1
                omega)
            have heq : countFin (fun v => (decide (v.val < k) && U v && isOdd v) ||
                                          (decide (v = vk) && U v && isOdd v)) =
                       countFin (fun v => decide (v.val < k + 1) && U v && isOdd v) := by
              apply countFin_congr; intro v
              by_cases hvk : v = vk
              · subst hvk; have : ¬ (k < k) := by omega
                have hlt : k < k + 1 := by omega
                simp [vk, this, hlt]
              · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
                have hiff : v.val < k + 1 ↔ v.val < k := by omega
                simp [hvk, hiff]
            have hsing : countFin (fun v => decide (v = vk) && U v && isOdd v) =
                (if U vk && isOdd vk then 1 else 0) := by
              cases h : U vk && isOdd vk
              · simp only [Bool.false_eq_true, ite_false]
                rw [← countFin_false n]; apply countFin_congr; intro v
                by_cases hvk : v = vk
                · subst hvk; simp only [decide_true, Bool.true_and]; exact h
                · simp [hvk]
              · simp only [ite_true]
                rw [← countFin_single vk]; apply countFin_congr; intro v
                by_cases hvk : v = vk
                · subst hvk; simp at h ⊢; exact h
                · simp [hvk]
            omega
          have hsplit2 : countFin (fun v => decide (v.val < k + 1) && U v && isOdd v && decide (rank v < t)) =
              countFin (fun v => decide (v.val < k) && U v && isOdd v && decide (rank v < t)) +
              (if U vk && isOdd vk && decide (rank vk < t) then 1 else 0) := by
            have hd := countFin_disjoint_add
              (fun v => decide (v.val < k) && U v && isOdd v && decide (rank v < t))
              (fun v => decide (v = vk) && U v && isOdd v && decide (rank v < t))
              (fun v ⟨a, b⟩ => by
                simp at a b
                have : v.val = k := congrArg Fin.val b.1.1.1
                omega)
            have heq : countFin (fun v => (decide (v.val < k) && U v && isOdd v && decide (rank v < t)) ||
                                          (decide (v = vk) && U v && isOdd v && decide (rank v < t))) =
                       countFin (fun v => decide (v.val < k + 1) && U v && isOdd v && decide (rank v < t)) := by
              apply countFin_congr; intro v
              by_cases hvk : v = vk
              · subst hvk; have : ¬ (k < k) := by omega
                have hlt : k < k + 1 := by omega
                simp [vk, this, hlt]
              · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
                have hiff : v.val < k + 1 ↔ v.val < k := by omega
                simp [hvk, hiff]
            have hsing : countFin (fun v => decide (v = vk) && U v && isOdd v && decide (rank v < t)) =
                (if U vk && isOdd vk && decide (rank vk < t) then 1 else 0) := by
              cases h : U vk && isOdd vk && decide (rank vk < t)
              · simp only [Bool.false_eq_true, ite_false]
                rw [← countFin_false n]; apply countFin_congr; intro v
                by_cases hvk : v = vk
                · subst hvk; simp at h ⊢; intro hu ho; exact h hu ho
                · simp [hvk]
              · simp only [ite_true]
                rw [← countFin_single vk]; apply countFin_congr; intro v
                by_cases hvk : v = vk
                · subst hvk; simp at h ⊢; exact h
                · simp [hvk]
            omega
          have hprev := ihk (by omega) t
          have hrank_vk : rank vk = countFin (fun v => decide (v.val < k) && U v && isOdd v) := rfl
          rw [hsplit1, hsplit2, hprev, ← hrank_vk]
          cases h : U vk && isOdd vk
          · simp
          · by_cases hrt : rank vk < t <;> simp [hrt] <;> omega
    have hpos_cnt := hcount_lt p (by omega)
    have hneg_cnt : countFin (fun v => U v && isOdd v && !decide (rank v < p)) = o - p := by
      have h := countFin_and_add_and_not (fun v => U v && isOdd v) (fun v => decide (rank v < p))
      omega
    have hsum_eq : sumFinInt n (fun v => if U v then τ v else 0) =
        (countFin (fun v => U v && isOdd v && decide (rank v < p)) : Int) -
        (countFin (fun v => U v && isOdd v && !decide (rank v < p)) : Int) := by
      have h1 : sumFinInt n (fun v => if U v then τ v else 0) =
          sumFinInt n (fun v => (if U v && isOdd v && decide (rank v < p) then (1 : Int) else 0) -
                                (if U v && isOdd v && !decide (rank v < p) then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro v
        unfold τ
        by_cases hlt : rank v < p <;> cases U v <;> cases isOdd v <;> simp [hlt]
      rw [h1, sumFinInt_sub]
      have hcast : ∀ q : Fin n → Bool,
          sumFinInt n (fun v => if q v then (1 : Int) else 0) = (countFin q : Int) := by
        intro q
        rw [← sumFin_eq_countFin q, ← sumFinInt_ofNat]
        apply sumFinInt_congr; intro v; cases q v <;> rfl
      rw [hcast, hcast]
    rw [hsum_eq, hpos_cnt, hneg_cnt]
    omega

/-- **Cluster Reservoir Repair Criterion (Bridge from `|g(W)| ≤ e_{H2}(W, U_i \ W)` to Hakimi):**
    Given a simple graph `H2` whose edges all lie inside cluster `U`, and integer imbalances
    `g : Fin n → Int` supported on `U` with `∑_{v ∈ U} g v = 0`, parity `(gDeg H2 v - g v) % 2 = 0`,
    and `|∑_{v ∈ W} g v| ≤ edgesBetweenG H2 W (U \ W)` for all `W ⊆ U` with `1 ≤ |W| ≤ |U|/2`,
    there exists an orientation `O` of `H2` such that for all `v ∈ U`,
    `(outDeg O v : Int) - (inDeg O v : Int) = - g v` (i.e., `2 * outDeg O v = d_{H2}(v) - g v`)! -/
theorem hakimi_cluster_repair {n : Nat} (H2 : SimpleGraph n) (U : Fin n → Bool)
    (hH2_in : ∀ u v : Fin n, H2.adj u v = true → U u = true ∧ U v = true)
    (g : Fin n → Int)
    (hg_out : ∀ v, U v = false → g v = 0)
    (hg_sum : sumFinInt n g = 0)
    (hg_par : ∀ v, ((gDeg H2 v : Int) - g v) % 2 = 0)
    (hg_cut : ∀ W : Fin n → Bool, (∀ v, W v = true → U v = true) →
      1 ≤ countFin W → 2 * countFin W ≤ countFin U →
      -(edgesBetweenG H2 W (fun v => U v && !W v) : Int) ≤ sumFinInt n (fun v => if W v then g v else 0) ∧
      sumFinInt n (fun v => if W v then g v else 0) ≤ (edgesBetweenG H2 W (fun v => U v && !W v) : Int)) :
    ∃ O : Digraph n, IsGraphOrientation O H2 ∧
      ∀ v : Fin n, 2 * (outDeg O v : Int) = (gDeg H2 v : Int) - g v := by
  -- First prove `|g(W)| ≤ e_{H2}(W, U \ W)` for ALL `W ⊆ U` (including empty, full, and |W| > |U|/2)!
  have hg_all : ∀ W : Fin n → Bool, (∀ v, W v = true → U v = true) →
      sumFinInt n (fun v => if W v then g v else 0) ≤
      (edgesBetweenG H2 W (fun v => U v && !W v) : Int) := by
    intro W hWU
    by_cases hW0 : countFin W = 0
    · have hallF : ∀ v, W v = false := fun v => by
        cases h : W v; rfl
        have := sumFin_le_of_elem (fun x => if W x then 1 else 0) v
        rw [sumFin_eq_countFin] at this; simp [h] at this; omega
      have hs0 : sumFinInt n (fun v => if W v then g v else 0) = 0 := by
        rw [sumFinInt_congr _ (fun _ => 0) (fun v => by simp [hallF v])]
        exact sumListInt_zero _
      rw [hs0]; omega
    · by_cases hWhalf : 2 * countFin W ≤ countFin U
      · exact (hg_cut W hWU (by omega) hWhalf).2
      · -- Take complement Wc = U \ W!
        let Wc : Fin n → Bool := fun v => U v && !W v
        have hWcU : ∀ v, Wc v = true → U v = true := fun v hv => by simp [Wc] at hv; exact hv.1
        have hU_eq : countFin U = countFin W + countFin Wc := by
          have h1 := countFin_and_add_and_not U W
          have h2 : countFin (fun v => U v && W v) = countFin W :=
            countFin_congr _ _ (fun v => by
              cases h : W v
              · simp
              · simp [hWU v h])
          change countFin (fun v => U v && W v) + countFin Wc = countFin U at h1
          omega
        -- Note sum_{W} g + sum_{Wc} g = sum_{U} g = sum g = 0!
        have hsum_comp : sumFinInt n (fun v => if W v then g v else 0) +
            sumFinInt n (fun v => if Wc v then g v else 0) = 0 := by
          rw [← sumFinInt_add]
          calc sumFinInt n (fun v => (if W v then g v else 0) + (if Wc v then g v else 0))
              = sumFinInt n g := by
                apply sumFinInt_congr; intro v
                unfold Wc
                cases hu : U v
                · have hw : W v = false := by cases h : W v; rfl; have := hWU v h; rw [hu] at this; exact Bool.noConfusion this
                  simp [hw, hg_out v hu]
                · cases hw : W v <;> simp
            _ = 0 := hg_sum
        by_cases hWc0 : countFin Wc = 0
        · have hallF : ∀ v, Wc v = false := fun v => by
            cases h : Wc v; rfl
            have := sumFin_le_of_elem (fun x => if Wc x then 1 else 0) v
            rw [sumFin_eq_countFin] at this; simp [h] at this; omega
          have hs0 : sumFinInt n (fun v => if Wc v then g v else 0) = 0 := by
            rw [sumFinInt_congr _ (fun _ => 0) (fun v => by simp [hallF v])]
            exact sumListInt_zero _
          omega
        · have hcut_c := (hg_cut Wc hWcU (by omega) (by omega)).1
          have hsym : edgesBetweenG H2 Wc (fun v => U v && !Wc v) = edgesBetweenG H2 W (fun v => U v && !W v) := by
            have heq : (fun v => U v && !Wc v) = W := by
              funext v; unfold Wc
              cases hw : W v
              · cases U v <;> rfl
              · simp [hWU v hw]
            rw [heq, edgesBetweenG_symm]
          rw [hsym] at hcut_c
          omega
  -- Also for every v: `g v ≤ gDeg H2 v` (taking W = {v} when U v = true, and trivial when U v = false)!
  have hg_le_deg : ∀ v : Fin n, g v ≤ (gDeg H2 v : Int) := by
    intro v
    cases hu : U v
    · rw [hg_out v hu]; omega
    · let sv : Fin n → Bool := fun x => decide (x = v)
      have h1 := hg_all sv (fun x hx => by simp [sv] at hx; subst hx; exact hu)
      have hsum_v : sumFinInt n (fun x => if sv x then g x else 0) = g v := by
        -- Prove single-element sum for sumFinInt via splitting or induction
        have haux : ∀ (l : List (Fin n)), l.Nodup → v ∈ l →
            sumListInt l (fun x => if decide (x = v) then g x else 0) = g v := by
          intro l
          induction l with
          | nil => intro _ hm; cases hm
          | cons a t ih =>
            intro hnd hm
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hmt
            · have hz : sumListInt t (fun x => if decide (x = v) then g x else 0) = 0 := by
                rw [sumListInt_congr t _ (fun _ => 0) (fun x hx => by
                  have hne : x ≠ v := fun h => hnd.1 (h ▸ hx)
                  simp [hne])]
                exact sumListInt_zero t
              simp only [sumListInt, decide_true, ite_true, hz, Int.add_zero]
            · have hne : a ≠ v := fun h => hnd.1 (h ▸ hmt)
              simp only [sumListInt, decide_eq_false hne, Bool.false_eq_true, ite_false, Int.zero_add]
              exact ih hnd.2 hmt
        exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
      have hcut_v : edgesBetweenG H2 sv (fun x => U x && !sv x) ≤ gDeg H2 v := by
        unfold edgesBetweenG
        have heq : sumFin n (fun u => if sv u then countFin (fun w => (U w && !sv w) && H2.adj u w) else 0) =
                   countFin (fun w => (U w && !sv w) && H2.adj v w) := by
          rw [sumFin_congr _ (fun u => if u = v then countFin (fun w => (U w && !sv w) && H2.adj u w) else 0)
            (fun u => by by_cases h : u = v <;> simp [sv, h])]
          exact sumFin_single v _
        rw [heq]
        unfold gDeg
        exact countFin_mono _ _ (fun w hw => by simp at hw; exact hw.2)
      rw [hsum_v] at h1
      omega
  -- Define Nat target out-degrees `f v := ((gDeg H2 v : Int) - g v).toNat / 2`:
  let f : Fin n → Nat := fun v => ((gDeg H2 v : Int) - g v).toNat / 2
  have hf_eq : ∀ v : Fin n, 2 * (f v : Int) = (gDeg H2 v : Int) - g v := by
    intro v
    have hle := hg_le_deg v
    have hpar := hg_par v
    unfold f
    omega
  -- Verify Hakimi total sum:
  have htot : sumFin n f = internalEdgesG H2 (fun _ => true) := by
    have h2sum : 2 * (sumFin n f : Int) = (edgesBetweenG H2 (fun _ => true) (fun _ => true) : Int) := by
      have h1 : 2 * (sumFin n f : Int) = sumFinInt n (fun v => 2 * (f v : Int)) := by
        rw [← sumFinInt_ofNat]
        have haux : ∀ (l : List (Fin n)), 2 * sumListInt l (fun v => (f v : Int)) =
            sumListInt l (fun v => 2 * (f v : Int)) := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih => simp [sumListInt, ← ih]; omega
        exact haux (List.finRange n)
      rw [h1, sumFinInt_congr _ _ hf_eq, sumFinInt_sub, hg_sum, Int.sub_zero, sumFinInt_ofNat]
      congr 1
    have hhand := sum_internal_deg_eq_two_mul_internalEdgesG H2 (fun _ => true)
    omega
  -- Verify Hakimi cut condition for EVERY W : Fin n → Bool:
  have hcut : ∀ W : Fin n → Bool, internalEdgesG H2 W ≤ sumFin n (fun v => if W v then f v else 0) := by
    intro W
    -- Restrict W to W' = W ∩ U: since H2 has all edges inside U, internalEdgesG H2 W = internalEdgesG H2 W',
    -- and sum_{W'} f <= sum_W f!
    let W' : Fin n → Bool := fun v => W v && U v
    have hW'U : ∀ v, W' v = true → U v = true := fun v hv => by simp [W'] at hv; exact hv.2
    have hint_eq : internalEdgesG H2 W = internalEdgesG H2 W' := by
      unfold internalEdgesG
      apply sumFin_congr; intro u
      cases hwu : W u
      · simp [W', hwu]
      · cases hu : U u
        · simp only [W', hwu, hu, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
          rw [← countFin_false n]; apply countFin_congr; intro v
          cases hadj : H2.adj u v
          · simp
          · exfalso; have := (hH2_in u v hadj).1; rw [hu] at this; exact Bool.noConfusion this
        · simp only [W', hwu, hu, Bool.and_self, ite_true]
          apply countFin_congr; intro v
          cases hadj : H2.adj u v
          · simp
          · simp [(hH2_in u v hadj).2]
    have hsum_le : sumFin n (fun v => if W' v then f v else 0) ≤ sumFin n (fun v => if W v then f v else 0) :=
      sumFin_mono _ _ (fun v => by unfold W'; cases W v <;> cases U v <;> simp)
    -- Now 2 * sum_{W'} f = sum_{W'} d_{H2} - sum_{W'} g = 2 * internalEdgesG H2 W' + cut(W', U \ W') - sum_{W'} g >= 2 * internalEdgesG H2 W'!
    have h2W' : 2 * (sumFin n (fun v => if W' v then f v else 0) : Int) =
        (edgesBetweenG H2 W' U : Int) - sumFinInt n (fun v => if W' v then g v else 0) := by
      have h1 : 2 * (sumFin n (fun v => if W' v then f v else 0) : Int) =
          sumFinInt n (fun v => if W' v then 2 * (f v : Int) else 0) := by
        rw [← sumFinInt_ofNat]
        have haux : ∀ (l : List (Fin n)), 2 * sumListInt l (fun v => ((if W' v then f v else 0 : Nat) : Int)) =
            sumListInt l (fun v => if W' v then 2 * (f v : Int) else 0) := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih =>
            simp only [sumListInt, ← ih]
            cases W' a <;> simp <;> omega
        exact haux (List.finRange n)
      rw [h1]
      have h2 : sumFinInt n (fun v => if W' v then 2 * (f v : Int) else 0) =
          sumFinInt n (fun v => (if W' v then (gDeg H2 v : Int) else 0) - (if W' v then g v else 0)) := by
        apply sumFinInt_congr; intro v; cases W' v <;> simp [hf_eq v]
      rw [h2, sumFinInt_sub]
      congr 1
      have hdeg_U : sumFinInt n (fun v => if W' v then (gDeg H2 v : Int) else 0) = (edgesBetweenG H2 W' U : Int) := by
        have hc : sumFinInt n (fun v => if W' v then (gDeg H2 v : Int) else 0) =
                  (sumFin n (fun v => if W' v then gDeg H2 v else 0) : Int) := by
          rw [← sumFinInt_ofNat]; apply sumFinInt_congr; intro v; cases W' v <;> rfl
        rw [hc]; congr 1
        unfold edgesBetweenG gDeg
        apply sumFin_congr; intro u
        cases W' u
        · simp
        · simp only [ite_true]; apply countFin_congr; intro v
          cases hadj : H2.adj u v
          · simp
          · simp [(hH2_in u v hadj).2]
      exact hdeg_U
    have hhandW := sum_deg_sub_eq_two_internal_add_cut H2 U W' hW'U
    have hbound := hg_all W' hW'U
    omega
  obtain ⟨O, hO, hOf⟩ := hakimi_orientation H2 f htot hcut
  exact ⟨O, hO, fun v => by rw [hOf v]; exact hf_eq v⟩

end KStrongThresholdCert
