/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Hard Lemma B (Universal Balanced Low-Cut Count all the way to n >= 3k + 1):
  For integer C >= 1, integer Lambda >= 1, n >= max 100 (12 * C), 1 <= k, 3*k + 1 <= n:
  Every cut partition (A, S, B) with |S| = k - 1, min(|A|, |B|) > floor(m/2) - C, and
  e_D(A, B) < Lambda * n admits witnesses x0, y0 such that
    |B Δ nonOutNbr(D, x0)| <= R   and   |A Δ nonInNbr(D, y0)| <= R,
  where R = (C - 1) + 8 * Lambda.
  Hence every low balanced cut is encoded by (x0, y0, cB, cA) with cB, cA : Fin R -> Fin (n + 1).
-/
import KStrongThresholdCert.CutAlgebra

namespace KStrongThresholdCert

/-- Exact missing-arc slack identity:
    `n - 1 - ⌊(n + k - 1)/2⌋ = ⌊(n - k)/2⌋`. -/
theorem hard_lemma_b_slack (n k : Nat) (h : k + 1 ≤ n) :
    n - 1 - (n + k - 1) / 2 = (n - k) / 2 := by
  omega

/-- Non-out-neighbors of `x` (excluding `x` itself): `{v ≠ x : x ↛ v}`. -/
def nonOutNbr {n : Nat} (D : Digraph n) (x : Fin n) : Fin n → Bool :=
  fun v => decide (v ≠ x) && !D.arc x v

/-- Non-in-neighbors of `y` (excluding `y` itself): `{u ≠ y : u ↛ y}`. -/
def nonInNbr {n : Nat} (D : Digraph n) (y : Fin n) : Fin n → Bool :=
  fun u => decide (u ≠ y) && !D.arc u y

/-- Symmetric difference of two boolean subsets of `Fin n`. -/
def symDiff {n : Nat} (P Q : Fin n → Bool) : Fin n → Bool :=
  fun v => P v != Q v

theorem symDiff_involution {n : Nat} (P Q : Fin n → Bool) (v : Fin n) :
    symDiff Q (symDiff P Q) v = P v := by
  unfold symDiff
  cases P v <;> cases Q v <;> rfl

/-- Exact symmetric-difference bound for `x ∈ A`:
    `|B Δ nonOutNbr(D, x)| ≤ (C - 1) + 2 * d_D^+(x, B)` for integer `C ≥ 1`. -/
theorem symDiff_bound_out {n k C : Nat} (D : Digraph n) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hC : 1 ≤ C) (hdeg : HasMinSemiDeg D ((n + k - 1) / 2))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B)
    (hB_big : (n - k + 1) / 2 + 1 ≤ countFin B + C)
    {x : Fin n} (hx : A x = true) :
    countFin (symDiff B (nonOutNbr D x)) ≤
      (C - 1) + 2 * countFin (fun v => B v && D.arc x v) := by
  -- Note x ∉ B since x ∈ A
  have hxB : B x = false := by
    cases h : B x; rfl; exfalso; exact hp.disjAB x ⟨hx, h⟩
  -- Split symDiff B (nonOutNbr D x) into:
  --   (1) B \ nonOutNbr D x = {v ∈ B : D.arc x v = true}
  --   (2) nonOutNbr D x \ B = {v ≠ x : v ∉ B ∧ D.arc x v = false}
  have hdisj : countFin (symDiff B (nonOutNbr D x)) =
      countFin (fun v => B v && D.arc x v) +
      countFin (fun v => !B v && decide (v ≠ x) && !D.arc x v) := by
    rw [countFin_disjoint_add]
    · apply countFin_congr
      intro v
      by_cases hvx : v = x
      · subst hvx; simp [symDiff, nonOutNbr, hxB]
      · unfold symDiff nonOutNbr
        cases B v <;> cases D.arc x v <;> simp [hvx]
    · intro v ⟨h1, h2⟩
      simp at h1 h2
      rw [h1.1] at h2; simp at h2
  -- Also countFin (nonOutNbr D x) = (n - 1) - outDeg D x
  have hnon_card : countFin (nonOutNbr D x) + outDeg D x = n - 1 := by
    unfold nonOutNbr outDeg
    have hdisj2 : countFin (fun v => decide (v ≠ x) && !D.arc x v) +
                  countFin (fun v => D.arc x v) =
                  countFin (fun v => decide (v ≠ x)) := by
      rw [countFin_disjoint_add]
      · apply countFin_congr
        intro v
        by_cases hvx : v = x
        · subst hvx; simp [D.loopless v]
        · cases D.arc x v <;> simp [hvx]
      · intro v ⟨h1, h2⟩
        simp at h1; rw [h2] at h1; simp at h1
    have hne : countFin (fun v : Fin n => decide (v ≠ x)) = n - 1 := by
      have h1 := countFin_erase_single (fun _ : Fin n => true) x rfl
      rw [countFin_true] at h1
      have h2 : countFin (fun v : Fin n => true && decide (v ≠ x)) =
                countFin (fun v : Fin n => decide (v ≠ x)) :=
        countFin_congr _ _ (fun _ => by simp)
      omega
    omega
  -- Split nonOutNbr D x by B v vs !B v:
  have hnon_split : countFin (nonOutNbr D x) =
      countFin (fun v => B v && !D.arc x v) +
      countFin (fun v => !B v && decide (v ≠ x) && !D.arc x v) := by
    rw [countFin_disjoint_add]
    · apply countFin_congr
      intro v
      by_cases hvx : v = x
      · subst hvx; simp [nonOutNbr, hxB]
      · unfold nonOutNbr; cases B v <;> cases D.arc x v <;> simp [hvx]
    · intro v ⟨h1, h2⟩
      simp at h1 h2; rw [h1.1] at h2; simp at h2
  have hB_split := countFin_and_add_and_not B (fun v => D.arc x v)
  have hdx := (hdeg x).1
  have hslack := hard_lemma_b_slack n k (by omega)
  have hfloor : (n - k) / 2 ≤ (n - k + 1) / 2 := by omega
  omega

/-- Hard Lemma B witness existence (both sides):
    For integer `C ≥ 1`, `Λ ≥ 1`, `n ≥ max 100 (12 * C)`, `1 ≤ k`, `3k + 1 ≤ n`:
    any balanced low cut `(A, S, B)` has witnesses `x0, y0` within symmetric-difference radius
    `R = (C - 1) + 8 * Λ`. -/
theorem hard_lemma_b_witness {n k C Λ : Nat} (D : Digraph n)
    (hk : 1 ≤ k) (h3k : 3 * k + 1 ≤ n) (hC : 1 ≤ C) (h100 : 100 ≤ n) (h12C : 12 * C ≤ n)
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B)
    (hbal : (n - k + 1) / 2 + 1 ≤ min (countFin A) (countFin B) + C)
    (hlow : arcsBetween D A B < Λ * n) :
    let R := (C - 1) + 8 * Λ
    (∃ x0 : Fin n, countFin (symDiff B (nonOutNbr D x0)) ≤ R) ∧
    (∃ y0 : Fin n, countFin (symDiff A (nonInNbr D y0)) ≤ R) := by
  intro R
  have hn : k + 1 ≤ n := by omega
  have hA_big : (n - k + 1) / 2 + 1 ≤ countFin A + C := by omega
  have hB_big : (n - k + 1) / 2 + 1 ≤ countFin B + C := by omega
  have hA_quarter : n ≤ 4 * countFin A := by omega
  have hB_quarter : n ≤ 4 * countFin B := by omega
  -- Out-witness x0 ∈ A
  have hex_x : ∃ x0 : Fin n, countFin (symDiff B (nonOutNbr D x0)) ≤ R := by
    have hlt : sumFin n (fun x => if A x then countFin (fun v => B v && D.arc x v) else 0) <
               countFin A * (4 * Λ) := by
      change arcsBetween D A B < countFin A * (4 * Λ)
      have : Λ * n ≤ countFin A * (4 * Λ) := by
        have e : countFin A * (4 * Λ) = Λ * (4 * countFin A) := by
          rw [Nat.mul_comm (countFin A) (4 * Λ), Nat.mul_comm 4 Λ, Nat.mul_assoc]
        rw [e]
        exact Nat.mul_le_mul_left Λ hA_quarter
      omega
    -- Since `d_D^+(x, B)` is an integer and `arcsBetween D A B < |A| * (4 * Λ)`,
    -- there exists `x0 ∈ A` with `d_D^+(x0, B) < 4 * Λ`, hence `2 * d_D^+(x0, B) ≤ 8 * Λ`.
    obtain ⟨x0, hx0A, hx0lt⟩ := exists_lt_of_sumFin_lt A
      (fun x => countFin (fun v => B v && D.arc x v)) (4 * Λ) hlt
    have hsd := symDiff_bound_out D hk hn hC hdeg hp hB_big hx0A
    exact ⟨x0, by omega⟩
  -- In-witness y0 ∈ B (by reversal!)
  have hex_y : ∃ y0 : Fin n, countFin (symDiff A (nonInNbr D y0)) ≤ R := by
    have hrev_low : arcsBetween (revDigraph D) B A < Λ * n := by
      rw [arcsBetween_rev]; exact hlow
    have hlt : sumFin n (fun y => if B y then countFin (fun u => A u && (revDigraph D).arc y u) else 0) <
               countFin B * (4 * Λ) := by
      change arcsBetween (revDigraph D) B A < countFin B * (4 * Λ)
      have : Λ * n ≤ countFin B * (4 * Λ) := by
        have e : countFin B * (4 * Λ) = Λ * (4 * countFin B) := by
          rw [Nat.mul_comm (countFin B) (4 * Λ), Nat.mul_comm 4 Λ, Nat.mul_assoc]
        rw [e]
        exact Nat.mul_le_mul_left Λ hB_quarter
      omega
    obtain ⟨y0, hy0B, hy0lt⟩ := exists_lt_of_sumFin_lt B
      (fun y => countFin (fun u => A u && (revDigraph D).arc y u)) (4 * Λ) hlt
    have hsd := symDiff_bound_out (revDigraph D) hk hn hC (hasMinSemiDeg_rev hdeg)
      (isCutPartition_rev hp) hA_big hy0B
    have hnon_eq : nonOutNbr (revDigraph D) y0 = nonInNbr D y0 := rfl
    rw [hnon_eq] at hsd
    exact ⟨y0, by omega⟩
  exact ⟨hex_x, hex_y⟩

/-! ### Universal finite subset encoding via `Fin R → Fin (n + 1)` and `Fin w → Fin n` -/

/-- Decode a subset of `Fin n` of size `≤ R` from a tuple `c : Fin R → Fin (n + 1)`
    (values `< n` are vertices; value `n` is padding). -/
def decodePadded {n R : Nat} (c : Fin R → Fin (n + 1)) : Fin n → Bool :=
  fun v => (List.finRange R).any (fun i => decide ((c i).val = v.val))

/-- Decode a nonempty subset of `Fin n` of size `≤ w` from a tuple `c : Fin w → Fin n`. -/
def decodeTuple {n w : Nat} (c : Fin w → Fin n) : Fin n → Bool :=
  fun v => (List.finRange w).any (fun i => decide (c i = v))

/-- Every subset `T : Fin n → Bool` of size `≤ R` is `decodePadded c` for some `c : Fin R → Fin (n + 1)`. -/
theorem exists_decodePadded_of_countFin_le {n R : Nat} (T : Fin n → Bool) (hT : countFin T ≤ R) :
    ∃ c : Fin R → Fin (n + 1), ∀ v : Fin n, decodePadded c v = T v := by
  let elems : List (Fin n) := (List.finRange n).filter T
  have hlen : elems.length = countFin T := by
    simp [elems, countFin, List.countP_eq_length_filter]
  let c : Fin R → Fin (n + 1) := fun i =>
    if hi : i.val < elems.length then
      ⟨(elems[i.val]'hi).val, by have := (elems[i.val]'hi).isLt; omega⟩
    else
      ⟨n, Nat.lt_succ_self n⟩
  refine ⟨c, fun v => ?_⟩
  unfold decodePadded
  cases hTv : T v
  · -- T v = false => v ∉ elems => no i hits v
    cases h : (List.finRange R).any (fun i => decide ((c i).val = v.val))
    · rfl
    · exfalso
      rw [List.any_eq_true] at h
      obtain ⟨i, _, hi⟩ := h
      simp only [decide_eq_true_eq] at hi
      by_cases hlt : i.val < elems.length
      · simp [c, hlt] at hi
        have hv_eq : elems[i.val]'hlt = v := Fin.ext hi
        have hmem : v ∈ elems := hv_eq ▸ List.getElem_mem hlt
        simp [elems] at hmem
        rw [hTv] at hmem; exact Bool.noConfusion hmem
      · simp [c, hlt] at hi
        have := v.isLt; omega
  · -- T v = true => v ∈ elems => some index j < elems.length ≤ R hits v
    have hmem : v ∈ elems := by
      simp [elems, hTv]
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hmem
    rw [List.any_eq_true]
    let idx : Fin R := ⟨j, by omega⟩
    refine ⟨idx, List.mem_finRange idx, ?_⟩
    simp [c, idx, hj, hvj]

/-- Every nonempty subset `W : Fin n → Bool` of size `≤ w` is `decodeTuple c` for some `c : Fin w → Fin n`. -/
theorem exists_decodeTuple_of_countFin_le {n w : Nat} (W : Fin n → Bool)
    (hpos : 1 ≤ countFin W) (hW : countFin W ≤ w) :
    ∃ c : Fin w → Fin n, ∀ v : Fin n, decodeTuple c v = W v := by
  let elems : List (Fin n) := (List.finRange n).filter W
  have hlen : elems.length = countFin W := by
    simp [elems, countFin, List.countP_eq_length_filter]
  have hlen_pos : 0 < elems.length := by omega
  let c : Fin w → Fin n := fun i =>
    if hi : i.val < elems.length then elems[i.val]'hi
    else elems[0]'hlen_pos
  refine ⟨c, fun v => ?_⟩
  unfold decodeTuple
  cases hWv : W v
  · cases h : (List.finRange w).any (fun i => decide (c i = v))
    · rfl
    · exfalso
      rw [List.any_eq_true] at h
      obtain ⟨i, _, hi⟩ := h
      simp only [decide_eq_true_eq] at hi
      have hmem : v ∈ elems := by
        by_cases hlt : i.val < elems.length
        · simp [c, hlt] at hi; exact hi ▸ List.getElem_mem hlt
        · simp [c, hlt] at hi; exact hi ▸ List.getElem_mem hlen_pos
      simp [elems] at hmem
      rw [hWv] at hmem; exact Bool.noConfusion hmem
  · have hmem : v ∈ elems := by simp [elems, hWv]
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hmem
    rw [List.any_eq_true]
    let idx : Fin w := ⟨j, by omega⟩
    refine ⟨idx, List.mem_finRange idx, ?_⟩
    simp [c, idx, hj, hvj]

/-- Combining Hard Lemma B with `decodePadded`:
    every low balanced cut `(A, S, B)` is recovered from `(x0, y0, cB, cA)` where
    `A = symDiff (nonInNbr D y0) (decodePadded cA)` and
    `B = symDiff (nonOutNbr D x0) (decodePadded cB)`. -/
theorem hard_lemma_b_code_exists {n k C Λ : Nat} (D : Digraph n)
    (hk : 1 ≤ k) (h3k : 3 * k + 1 ≤ n) (hC : 1 ≤ C) (h100 : 100 ≤ n) (h12C : 12 * C ≤ n)
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B)
    (hbal : (n - k + 1) / 2 + 1 ≤ min (countFin A) (countFin B) + C)
    (hlow : arcsBetween D A B < Λ * n) :
    let R := (C - 1) + 8 * Λ
    ∃ (x0 y0 : Fin n) (cB cA : Fin R → Fin (n + 1)),
      (∀ v, symDiff (nonOutNbr D x0) (decodePadded cB) v = B v) ∧
      (∀ v, symDiff (nonInNbr D y0) (decodePadded cA) v = A v) := by
  intro R
  obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ :=
    hard_lemma_b_witness D hk h3k hC h100 h12C hdeg hp hbal hlow
  obtain ⟨cB, hcB⟩ := exists_decodePadded_of_countFin_le (symDiff B (nonOutNbr D x0)) hx0
  obtain ⟨cA, hcA⟩ := exists_decodePadded_of_countFin_le (symDiff A (nonInNbr D y0)) hy0
  refine ⟨x0, y0, cB, cA, ?_, ?_⟩
  · intro v
    change (nonOutNbr D x0 v != decodePadded cB v) = B v
    rw [hcB v]
    exact symDiff_involution B (nonOutNbr D x0) v
  · intro v
    change (nonInNbr D y0 v != decodePadded cA v) = A v
    rw [hcA v]
    exact symDiff_involution A (nonInNbr D y0) v

end KStrongThresholdCert
