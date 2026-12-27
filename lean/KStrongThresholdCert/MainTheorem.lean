/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Main Theorem — Exact Sharp Threshold for k-Strong Orientations of Digraphs:
  Combines Regime 1 (`100 * (n - 3 * k) ≥ n`), Regime 2 (`100 * (n - 3 * k) < n`),
  and the unconditional Sharpness Theorem (`k + 1 ≤ n ≤ 3 * k`) into a single
  end-to-end zero-Mathlib, zero-custom-axiom theorem!
-/
import KStrongThresholdCert.Sharpness
import KStrongThresholdCert.Regime2

namespace KStrongThresholdCert

/-- **Main Theorem (Exact Sharp Threshold `n ≥ 3k + 1` for `k`-Strong Orientations):**
    For every `n ≥ 10^9`, `k ≥ 1`, and `n ≥ 3k + 1`, every `n`-vertex simple digraph `D`
    with minimum semidegree `δ⁰(D) ≥ ⌊(n + k - 1) / 2⌋` admits a `k`-strong orientation `T`. -/
theorem exact_k_strong_orientation_threshold :
    ∀ (n k : Nat), n0_threshold ≤ n → 1 ≤ k → 3 * k + 1 ≤ n →
    ∀ (D : Digraph n), HasMinSemiDeg D ((n + k - 1) / 2) →
    ∃ (T : Digraph n), IsOrientation T D ∧ IsKStrong T k := by
  intro n k hn hk h3k D hdeg
  rcases Nat.lt_or_ge (100 * (n - 3 * k)) n with hlt | hge
  · exact regime2_existence hn hk h3k hlt D hdeg
  · exact regime1_existence hn hk h3k hge D hdeg

/-- **Exact Sharp Threshold Dichotomy (`n ≥ 10^9`, `1 ≤ k`, `k + 1 ≤ n`):**
    1. If `n ≥ 3k + 1`: EVERY `n`-vertex digraph with `δ⁰(D) ≥ ⌊(n + k - 1) / 2⌋` admits a `k`-strong orientation.
    2. If `k + 1 ≤ n ≤ 3k`: THERE EXISTS an `n`-vertex loopless symmetric digraph with `δ⁰(D) ≥ ⌊(n + k - 1) / 2⌋` admitting NO `k`-strong orientation! -/
theorem exact_sharp_threshold_dichotomy (n k : Nat) (hn : n0_threshold ≤ n) (hk : 1 ≤ k) (hlo : k + 1 ≤ n) :
    (3 * k + 1 ≤ n →
      ∀ (D : Digraph n), HasMinSemiDeg D ((n + k - 1) / 2) →
        ∃ (T : Digraph n), IsOrientation T D ∧ IsKStrong T k) ∧
    (n ≤ 3 * k →
      ∃ (D : Digraph n), (∀ u v : Fin n, D.arc u v = D.arc v u) ∧
        HasMinSemiDeg D ((n + k - 1) / 2) ∧
        ∀ (T : Digraph n), IsOrientation T D → ¬ IsKStrong T k) :=
  ⟨fun h3k D hdeg => exact_k_strong_orientation_threshold n k hn hk h3k D hdeg,
   fun hle => sharpness_counterexample_full n k hk hlo hle⟩

end KStrongThresholdCert
