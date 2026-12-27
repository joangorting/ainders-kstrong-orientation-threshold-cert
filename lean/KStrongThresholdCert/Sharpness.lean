/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Sharpness theorems: for every k >= 1 and every n <= 3k (specifically k + 1 <= n <= 3k),
there exists an n-vertex loopless symmetric digraph with minimum semidegree at least
floor((n + k - 1)/2) that admits no k-strong orientation.
-/
import KStrongThresholdCert.Digraph

namespace KStrongThresholdCert

/-- Count of `w : Fin n` with `w ≠ u` and `w.val < n - 1` when `u.val < n - 1`. -/
theorem countFin_clique_deg (n : Nat) (hn : 2 ≤ n) (u : Fin n) (hu : u.val < n - 1) :
    countFin (fun w : Fin n => decide (w ≠ u) && decide (w.val < n - 1)) = n - 2 := by
  have h1 := countFin_lt n (n - 1) (by omega)
  have h2 := countFin_erase_single (fun w : Fin n => decide (w.val < n - 1)) u (by simp [hu])
  have hcomm : countFin (fun w : Fin n => decide (w ≠ u) && decide (w.val < n - 1)) =
      countFin (fun w : Fin n => decide (w.val < n - 1) && decide (w ≠ u)) :=
    countFin_congr _ _ (fun _ => Bool.and_comm _ _)
  omega

/-- **Sharpness Theorem (`k + 2 ≤ n ≤ 3k`):**
    Take `K_{n-1}` plus one vertex `v0` joined by `d = ⌊(n + k - 1)/2⌋` digons.
    Then `δ⁰(D) ≥ d`, yet in any orientation `T`, `outDeg T v0 + inDeg T v0 ≤ d ≤ 2k - 1`,
    so `T` cannot be `k`-strong. -/
theorem sharpness_counterexample (n k : Nat) (hk : 1 ≤ k)
    (hlo : k + 2 ≤ n) (hhi : n ≤ 3 * k) :
    ∃ D : Digraph n, (∀ u v : Fin n, D.arc u v = D.arc v u) ∧
      HasMinSemiDeg D ((n + k - 1) / 2) ∧
      ∀ T : Digraph n, IsOrientation T D → ¬ IsKStrong T k := by
  let d := (n + k - 1) / 2
  have hd_le_2k1 : d ≤ 2 * k - 1 := by omega
  have hd_le_n2 : d ≤ n - 2 := by omega
  have hn2 : 2 ≤ n := by omega
  let D : Digraph n := {
    arc := fun u v =>
      if u = v then false
      else if u.val < n - 1 ∧ v.val < n - 1 then true
      else if u.val = n - 1 ∧ v.val < d then true
      else if v.val = n - 1 ∧ u.val < d then true
      else false
    loopless := fun v => by simp
  }
  have hsym : ∀ u w : Fin n, D.arc u w = D.arc w u := by
    intro u w
    change (if u = w then false else _) = (if w = u then false else _)
    by_cases huw : u = w
    · subst huw; simp
    · have hwu : w ≠ u := Ne.symm huw
      rw [ite_eq_right huw, ite_eq_right hwu]
      by_cases h1 : u.val < n - 1 ∧ w.val < n - 1
      · have h1' : w.val < n - 1 ∧ u.val < n - 1 := ⟨h1.2, h1.1⟩
        rw [ite_eq_left h1, ite_eq_left h1']
      · have h1' : ¬ (w.val < n - 1 ∧ u.val < n - 1) := fun h => h1 ⟨h.2, h.1⟩
        rw [ite_eq_right h1, ite_eq_right h1']
        by_cases h2 : u.val = n - 1 ∧ w.val < d
        · have h3 : ¬ (w.val = n - 1 ∧ u.val < d) := by omega
          rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h2]
        · by_cases h3 : w.val = n - 1 ∧ u.val < d
          · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
          · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, ite_eq_right h2]
  refine ⟨D, hsym, ?_, ?_⟩
  · intro v
    have hdeg : d ≤ outDeg D v := by
      by_cases hv : v.val < n - 1
      · have hmono : countFin (fun w : Fin n => decide (w ≠ v) && decide (w.val < n - 1)) ≤ outDeg D v := by
          unfold outDeg
          apply countFin_mono
          intro w hw
          simp at hw
          have hne : v ≠ w := Ne.symm hw.1
          change (if v = w then false else _) = true
          simp [hne, hv, hw.2]
        rw [countFin_clique_deg n hn2 v hv] at hmono
        omega
      · have hv_eq : v.val = n - 1 := by omega
        have heq : outDeg D v = countFin (fun w : Fin n => decide (w.val < d)) := by
          unfold outDeg
          apply countFin_congr
          intro w
          change (if v = w then false else _) = decide (w.val < d)
          by_cases hvw : v = w
          · subst hvw
            have : ¬ (v.val < d) := by omega
            simp [this]
          · rw [ite_eq_right hvw]
            have h1 : ¬ (v.val < n - 1 ∧ w.val < n - 1) := by omega
            have h3 : ¬ (w.val = n - 1 ∧ v.val < d) := by omega
            rw [ite_eq_right h1]
            by_cases hwd : w.val < d
            · have h2 : v.val = n - 1 ∧ w.val < d := ⟨hv_eq, hwd⟩
              rw [ite_eq_left h2]; simp [hwd]
            · have h2 : ¬ (v.val = n - 1 ∧ w.val < d) := fun h => hwd h.2
              rw [ite_eq_right h2, ite_eq_right h3]; simp [hwd]
        rw [heq, countFin_lt n d (by omega)]
        exact Nat.le_refl d
    have hin : inDeg D v = outDeg D v := by
      unfold inDeg outDeg
      exact countFin_congr _ _ (fun w => hsym w v)
    exact ⟨hdeg, hin ▸ hdeg⟩
  · intro T hT hks
    let v0 : Fin n := ⟨n - 1, by omega⟩
    have hout : k ≤ outDeg T v0 := kStrong_min_outDeg hks v0
    have hin : k ≤ inDeg T v0 := kStrong_min_inDeg hks v0
    have hsum : outDeg T v0 + inDeg T v0 = countFin (fun w => T.arc v0 w || T.arc w v0) :=
      countFin_disjoint_add _ _ (fun w => hT.1 v0 w)
    have hle : countFin (fun w => T.arc v0 w || T.arc w v0) ≤ countFin (fun w : Fin n => decide (w.val < d)) := by
      apply countFin_mono
      intro w hw
      simp only [Bool.or_eq_true] at hw
      have hD : D.arc v0 w = true ∨ D.arc w v0 = true := by
        rcases hw with h1 | h2
        · exact Or.inl (hT.2.1 v0 w h1)
        · exact Or.inr (hT.2.1 w v0 h2)
      have hwd : w.val < d := by
        rcases hD with h1 | h2
        · change (if v0 = w then false else _) = true at h1
          by_cases heq : v0 = w
          · simp [heq] at h1
          · rw [ite_eq_right heq] at h1
            have h1a : ¬ (v0.val < n - 1 ∧ w.val < n - 1) := by
              change ¬ (n - 1 < n - 1 ∧ w.val < n - 1); omega
            have h1c : ¬ (w.val = n - 1 ∧ v0.val < d) := by
              change ¬ (w.val = n - 1 ∧ n - 1 < d); omega
            rw [ite_eq_right h1a] at h1
            by_cases hwd' : w.val < d
            · exact hwd'
            · have h1b : ¬ (v0.val = n - 1 ∧ w.val < d) := fun h => hwd' h.2
              rw [ite_eq_right h1b, ite_eq_right h1c] at h1
              exact Bool.noConfusion h1
        · change (if w = v0 then false else _) = true at h2
          by_cases heq : w = v0
          · simp [heq] at h2
          · rw [ite_eq_right heq] at h2
            have h2a : ¬ (w.val < n - 1 ∧ v0.val < n - 1) := by
              change ¬ (w.val < n - 1 ∧ n - 1 < n - 1); omega
            have h2b : ¬ (w.val = n - 1 ∧ v0.val < d) := by
              change ¬ (w.val = n - 1 ∧ n - 1 < d); omega
            rw [ite_eq_right h2a, ite_eq_right h2b] at h2
            by_cases hwd' : w.val < d
            · exact hwd'
            · have h2c : ¬ (v0.val = n - 1 ∧ w.val < d) := fun h => hwd' h.2
              rw [ite_eq_right h2c] at h2
              exact Bool.noConfusion h2
      simp [hwd]
    rw [countFin_lt n d (by omega)] at hle
    omega

/-- **Endpoint Sharpness (`n = k + 1`):**
    The complete symmetric digraph `K_{k+1}` has `δ⁰ = k = ⌊(n + k - 1)/2⌋`,
    but every orientation has total out-degree at most `k(k+1)/2 < k(k+1)`. -/
theorem sharpness_endpoint (k : Nat) (hk : 1 ≤ k) :
    ∃ D : Digraph (k + 1), (∀ u v : Fin (k + 1), D.arc u v = D.arc v u) ∧
      HasMinSemiDeg D ((k + 1 + k - 1) / 2) ∧
      ∀ T : Digraph (k + 1), IsOrientation T D → ¬ IsKStrong T k := by
  let D : Digraph (k + 1) := {
    arc := fun u v => decide (u ≠ v)
    loopless := fun v => by simp
  }
  have hsym : ∀ u v : Fin (k + 1), D.arc u v = D.arc v u := by
    intro u v
    by_cases h : u = v
    · subst h; simp [D]
    · have h' : v ≠ u := Ne.symm h
      simp [D, h, h']
  refine ⟨D, hsym, ?_, ?_⟩
  · intro v
    have hdeg : outDeg D v = k := by
      unfold outDeg
      change countFin (fun w : Fin (k + 1) => decide (v ≠ w)) = k
      have h1 := countFin_erase_single (fun _ : Fin (k + 1) => true) v rfl
      rw [countFin_true] at h1
      have h2 : countFin (fun w : Fin (k + 1) => true && decide (w ≠ v)) =
                countFin (fun w : Fin (k + 1) => decide (v ≠ w)) :=
        countFin_congr _ _ (fun w => by
          by_cases h : w = v
          · subst h; simp
          · have h' : v ≠ w := Ne.symm h
            simp [h, h'])
      omega
    have hin : inDeg D v = outDeg D v := by
      unfold inDeg outDeg
      apply countFin_congr
      intro w
      by_cases h : w = v
      · subst h; simp [D]
      · have h' : v ≠ w := Ne.symm h
        simp [D, h, h']
    have hd : (k + 1 + k - 1) / 2 = k := by omega
    rw [hd, hin, hdeg]
    exact ⟨Nat.le_refl k, Nat.le_refl k⟩
  · intro T hT hks
    have hge : (k + 1) * k ≤ sumFin (k + 1) (fun u => outDeg T u) := by
      calc (k + 1) * k = sumFin (k + 1) (fun _ => k) := (sumFin_const (k + 1) k).symm
        _ ≤ sumFin (k + 1) (fun u => outDeg T u) := sumFin_mono _ _ (fun u => kStrong_min_outDeg hks u)
    have hle := two_mul_sum_outDeg_oriented T hT.1
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hle
    have hpos : 0 < (k + 1) * k := Nat.mul_pos (by omega) (by omega)
    omega

/-- **Complete Sharpness Theorem (`k + 1 ≤ n ≤ 3k`):**
    Combines the general construction (`k + 2 ≤ n ≤ 3k`) and the `n = k + 1` endpoint. -/
theorem sharpness_counterexample_full (n k : Nat) (hk : 1 ≤ k)
    (hlo : k + 1 ≤ n) (hhi : n ≤ 3 * k) :
    ∃ D : Digraph n, (∀ u v : Fin n, D.arc u v = D.arc v u) ∧
      HasMinSemiDeg D ((n + k - 1) / 2) ∧
      ∀ T : Digraph n, IsOrientation T D → ¬ IsKStrong T k := by
  by_cases heq : n = k + 1
  · subst heq; exact sharpness_endpoint k hk
  · exact sharpness_counterexample n k hk (by omega) hhi

end KStrongThresholdCert
