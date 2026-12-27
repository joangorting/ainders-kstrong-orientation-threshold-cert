/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Deterministic cut algebra:
  1. Separating cut characterization and enlargement to |S| = k - 1.
  2. Cut-size lower bound e_D(A, B) >= a * (floor(m/2) + 1 - a) and concavity.
  3. Digon-balance degree lower bound d_T^+(v) >= k + floor(s^+(v)/2) >= k.
  4. Elimination of a in {1, 2}.
  5. Exact common-neighbor disagreement upper bound <= 3 * (a - 2) for 3 <= a <= C
     (holding even when all common neighbors lie inside S).
-/
import KStrongThresholdCert.Digraph

namespace KStrongThresholdCert

/-- A valid cut partition `(A, S, B)` of `Fin n`: pairwise disjoint, covering `Fin n`,
    with `A` and `B` both nonempty. -/
structure IsCutPartition {n : Nat} (A S B : Fin n → Bool) : Prop where
  disjAS : ∀ v, ¬ (A v = true ∧ S v = true)
  disjAB : ∀ v, ¬ (A v = true ∧ B v = true)
  disjSB : ∀ v, ¬ (S v = true ∧ B v = true)
  cover : ∀ v, A v = true ∨ S v = true ∨ B v = true
  nonemptyA : 1 ≤ countFin A
  nonemptyB : 1 ≤ countFin B

theorem isCutPartition_rev {n : Nat} {A S B : Fin n → Bool} (h : IsCutPartition A S B) :
    IsCutPartition B S A where
  disjAS v hv := h.disjSB v ⟨hv.2, hv.1⟩
  disjAB v hv := h.disjAB v ⟨hv.2, hv.1⟩
  disjSB v hv := h.disjAS v ⟨hv.2, hv.1⟩
  cover v := by
    rcases h.cover v with hA | hS | hB
    · exact Or.inr (Or.inr hA)
    · exact Or.inr (Or.inl hS)
    · exact Or.inl hB
  nonemptyA := h.nonemptyB
  nonemptyB := h.nonemptyA

theorem isCutPartition_sum {n : Nat} {A S B : Fin n → Bool} (h : IsCutPartition A S B) :
    countFin A + countFin S + countFin B = n := by
  have h1 : countFin A + countFin S = countFin (fun v => A v || S v) :=
    countFin_disjoint_add A S h.disjAS
  have hdisj : ∀ v, ¬ ((A v || S v) = true ∧ B v = true) := by
    intro v ⟨hAS, hB⟩
    simp only [Bool.or_eq_true] at hAS
    rcases hAS with hA | hS
    · exact h.disjAB v ⟨hA, hB⟩
    · exact h.disjSB v ⟨hS, hB⟩
  have h2 : countFin (fun v => A v || S v) + countFin B = countFin (fun v => (A v || S v) || B v) :=
    countFin_disjoint_add _ B hdisj
  have hall : countFin (fun v => (A v || S v) || B v) = n := by
    calc countFin (fun v => (A v || S v) || B v)
        = countFin (fun _ : Fin n => true) := by
          apply countFin_congr
          intro v
          rcases h.cover v with hA | hS | hB
          · simp [hA]
          · simp [hS]
          · simp [hB]
      _ = n := countFin_true n
  omega

/-- Enlarge a separating triple `(A, S, B)` with `|S| < k` to one with `|S'| = k - 1`,
    preserving nonemptiness of both sides and zero forward arcs. -/
theorem enlarge_separating_cut {n k : Nat} (T : Digraph n) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (A S B : Fin n → Bool) (hp : IsCutPartition A S B)
    (hS : countFin S ≤ k - 1) (hzero : arcsBetween T A B = 0) :
    ∃ A' S' B' : Fin n → Bool,
      IsCutPartition A' S' B' ∧ countFin S' = k - 1 ∧ arcsBetween T A' B' = 0 := by
  -- Induction on the deficit `d = (k - 1) - countFin S`.
  suffices h : ∀ d : Nat, ∀ A S B : Fin n → Bool,
      IsCutPartition A S B → countFin S + d = k - 1 → arcsBetween T A B = 0 →
      ∃ A' S' B' : Fin n → Bool,
        IsCutPartition A' S' B' ∧ countFin S' = k - 1 ∧ arcsBetween T A' B' = 0 by
    exact h (k - 1 - countFin S) A S B hp (by omega) hzero
  intro d
  induction d with
  | zero =>
    intro A S B hp hSd hz
    exact ⟨A, S, B, hp, by omega, hz⟩
  | succ d ih =>
    intro A S B hp hSd hz
    obtain ⟨u, huA⟩ := exists_mem_of_countFin_pos A hp.nonemptyA
    obtain ⟨v, hvB⟩ := exists_mem_of_countFin_pos B hp.nonemptyB
    have huS : S u = false := by
      cases h : S u; rfl; exfalso; exact hp.disjAS u ⟨huA, h⟩
    have hvS : S v = false := by
      cases h : S v; rfl; exfalso; exact hp.disjSB v ⟨h, hvB⟩
    have hS3 : countFin S + 3 ≤ n := by omega
    obtain ⟨w, hwu, hwv, hwS⟩ := exists_third_of_countFin_lt S u v huS hvS hS3
    let A1 : Fin n → Bool := fun x => A x && decide (x ≠ w)
    let S1 : Fin n → Bool := fun x => S x || decide (x = w)
    let B1 : Fin n → Bool := fun x => B x && decide (x ≠ w)
    have hS1_card : countFin S1 = countFin S + 1 := countFin_insert_single S w hwS
    have hA1_u : A1 u = true := by simp [A1, huA, Ne.symm hwu]
    have hB1_v : B1 v = true := by simp [B1, hvB, Ne.symm hwv]
    have hp1 : IsCutPartition A1 S1 B1 := {
      disjAS := fun x ⟨h1, h2⟩ => by
        simp [A1, S1] at h1 h2
        rcases h2 with hSx | rfl
        · exact hp.disjAS x ⟨h1.1, hSx⟩
        · exact h1.2 rfl
      disjAB := fun x ⟨h1, h2⟩ => by
        simp [A1, B1] at h1 h2
        exact hp.disjAB x ⟨h1.1, h2.1⟩
      disjSB := fun x ⟨h1, h2⟩ => by
        simp [S1, B1] at h1 h2
        rcases h1 with hSx | rfl
        · exact hp.disjSB x ⟨hSx, h2.1⟩
        · exact h2.2 rfl
      cover := fun x => by
        by_cases hxw : x = w
        · subst hxw; right; left; simp [S1]
        · rcases hp.cover x with hA | hS' | hB
          · left; simp [A1, hA, hxw]
          · right; left; simp [S1, hS']
          · right; right; simp [B1, hB, hxw]
      nonemptyA := by
        have := sumFin_le_of_elem (fun x => if A1 x then 1 else 0) u
        rw [sumFin_eq_countFin] at this
        simp [hA1_u] at this
        exact this
      nonemptyB := by
        have := sumFin_le_of_elem (fun x => if B1 x then 1 else 0) v
        rw [sumFin_eq_countFin] at this
        simp [hB1_v] at this
        exact this
    }
    have hz1 : arcsBetween T A1 B1 = 0 := by
      have hle : arcsBetween T A1 B1 ≤ arcsBetween T A B := by
        unfold arcsBetween
        apply sumFin_mono
        intro x
        by_cases hxA1 : A1 x = true
        · have hxA : A x = true := by simp [A1] at hxA1; exact hxA1.1
          simp only [hxA1, hxA, ite_true]
          apply countFin_mono
          intro y hy
          simp [B1] at hy
          simp [hy.1.1, hy.2]
        · simp [hxA1]
      omega
    exact ih A1 S1 B1 hp1 (by omega) hz1

/-- Characterization: if `n ≥ k + 1` and `T` is not `k`-strong, there exists a cut partition
    `(A, S, B)` with `|S| = k - 1` and zero forward arcs `A → B`. -/
theorem exists_separating_cut {n k : Nat} (T : Digraph n) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hnot : ¬ IsKStrong T k) :
    ∃ A S B : Fin n → Bool,
      IsCutPartition A S B ∧ countFin S = k - 1 ∧ arcsBetween T A B = 0 := by
  have hex : ∃ (S0 : Fin n → Bool), countFin S0 < k ∧
      ∃ u v : Fin n, S0 u = false ∧ S0 v = false ∧ ¬ ReachAvoiding T S0 u v := by
    apply Classical.byContradiction
    intro h
    apply hnot
    refine ⟨hn, ?_⟩
    intro S0 hS0 u v hu hv
    exact Classical.byContradiction fun hnr => h ⟨S0, hS0, u, v, hu, hv, hnr⟩
  obtain ⟨S0, hS0, u, v, hu, hv, hnr⟩ := hex
  let A0 : Fin n → Bool := reachSteps T S0 u n
  let B0 : Fin n → Bool := fun x => !S0 x && !A0 x
  have hA0_iff : ∀ x, A0 x = true ↔ ReachAvoiding T S0 u x :=
    fun x => reachSteps_iff_reachAvoiding T S0 u x
  have hA0_u : A0 u = true := (hA0_iff u).mpr (ReachAvoiding.refl hu)
  have hA0_v : A0 v = false := by
    cases h : A0 v
    · rfl
    · exact False.elim (hnr ((hA0_iff v).mp h))
  have hB0_v : B0 v = true := by simp [B0, hv, hA0_v]
  have hreach_not_S : ∀ {a b : Fin n}, ReachAvoiding T S0 a b → S0 b = false := by
    intro a b hr
    induction hr with
    | refl h => exact h
    | step _ _ _ ih => exact ih
  have hp0 : IsCutPartition A0 S0 B0 := {
    disjAS := fun x ⟨hA, hS⟩ => by
      have hxS : S0 x = false := hreach_not_S ((hA0_iff x).mp hA)
      rw [hxS] at hS; exact Bool.noConfusion hS
    disjAB := fun x ⟨hA, hB⟩ => by simp [B0, hA] at hB
    disjSB := fun x ⟨hS, hB⟩ => by simp [B0, hS] at hB
    cover := fun x => by
      cases hS : S0 x
      · cases hA : A0 x
        · right; right; simp [B0, hS, hA]
        · left; rfl
      · right; left; rfl
    nonemptyA := by
      have := sumFin_le_of_elem (fun x => if A0 x then 1 else 0) u
      rw [sumFin_eq_countFin] at this; simp [hA0_u] at this; exact this
    nonemptyB := by
      have := sumFin_le_of_elem (fun x => if B0 x then 1 else 0) v
      rw [sumFin_eq_countFin] at this; simp [hB0_v] at this; exact this
  }
  have hz0 : arcsBetween T A0 B0 = 0 := by
    unfold arcsBetween
    have hall0 : ∀ x : Fin n, (if A0 x then countFin (fun y => B0 y && T.arc x y) else 0) = 0 := by
      intro x
      cases hx : A0 x
      · simp
      · simp only [ite_true]
        rw [← countFin_false n]
        apply countFin_congr
        intro y
        cases hy : B0 y
        · simp
        · cases hxy : T.arc x y
          · simp
          · exfalso
            have hrx : ReachAvoiding T S0 u x := (hA0_iff x).mp hx
            have hyS : S0 y = false := by simp [B0] at hy; exact hy.1
            have hyA : A0 y = false := by simp [B0] at hy; exact hy.2
            have hry : ReachAvoiding T S0 u y := by
              have happend : ∀ {a b : Fin n}, ReachAvoiding T S0 a b → T.arc b y = true →
                  ReachAvoiding T S0 a y := by
                intro a b hab hby
                induction hab with
                | refl ha => exact ReachAvoiding.step ha hby (ReachAvoiding.refl hyS)
                | step ha h1 _ ih1 => exact ReachAvoiding.step ha h1 (ih1 hby)
              exact happend hrx hxy
            have hyAt : A0 y = true := (hA0_iff y).mpr hry
            rw [hyA] at hyAt; exact Bool.noConfusion hyAt
    rw [sumFin_congr _ (fun _ => 0) hall0, sumFin_const]
    simp
  exact enlarge_separating_cut T hk hn A0 S0 B0 hp0 (by omega) hz0

/-- Zero forward arcs implies no arc from any `u ∈ A` to any `v ∈ B`. -/
theorem no_arc_of_arcsBetween_zero {n : Nat} {D : Digraph n} {A B : Fin n → Bool}
    (hz : arcsBetween D A B = 0) {u v : Fin n} (hu : A u = true) (hv : B v = true) :
    D.arc u v = false := by
  have h1 := sumFin_le_of_elem (fun x => if A x then countFin (fun y => B y && D.arc x y) else 0) u
  change (if A u then countFin (fun y => B y && D.arc u y) else 0) ≤ arcsBetween D A B at h1
  rw [hz, hu] at h1
  simp only [ite_true] at h1
  have h2 := sumFin_le_of_elem (fun y => if B y && D.arc u y then 1 else 0) v
  rw [sumFin_eq_countFin] at h2
  cases h : D.arc u v
  · rfl
  · simp [hv, h] at h2; omega

/-- Out-degree split along a cut partition `(A, S, B)` for `u ∈ A`:
    `outDeg D u = d^+(u, A) + d^+(u, S) + d^+(u, B) ≤ (|A| - 1) + |S| + d^+(u, B)`. -/
theorem outDeg_le_cut_parts {n : Nat} (D : Digraph n) {A S B : Fin n → Bool}
    (hp : IsCutPartition A S B) {u : Fin n} (hu : A u = true) :
    outDeg D u ≤ (countFin A - 1) + countFin S + countFin (fun v => B v && D.arc u v) := by
  have hsplit : outDeg D u =
      countFin (fun v => A v && D.arc u v) +
      countFin (fun v => S v && D.arc u v) +
      countFin (fun v => B v && D.arc u v) := by
    have h1 : countFin (fun v => A v && D.arc u v) + countFin (fun v => S v && D.arc u v) =
        countFin (fun v => (A v && D.arc u v) || (S v && D.arc u v)) :=
      countFin_disjoint_add _ _ (fun v ⟨h1, h2⟩ => by
        simp at h1 h2; exact hp.disjAS v ⟨h1.1, h2.1⟩)
    have h2 : countFin (fun v => (A v && D.arc u v) || (S v && D.arc u v)) +
        countFin (fun v => B v && D.arc u v) =
        countFin (fun v => ((A v && D.arc u v) || (S v && D.arc u v)) || (B v && D.arc u v)) :=
      countFin_disjoint_add _ _ (fun v ⟨h1, h2⟩ => by
        simp at h1 h2
        rcases h1 with h1 | h1
        · exact hp.disjAB v ⟨h1.1, h2.1⟩
        · exact hp.disjSB v ⟨h1.1, h2.1⟩)
    have h3 : countFin (fun v => ((A v && D.arc u v) || (S v && D.arc u v)) || (B v && D.arc u v)) =
        outDeg D u := by
      unfold outDeg
      apply countFin_congr
      intro v
      rcases hp.cover v with hA | hS | hB
      · cases D.arc u v <;> simp [hA]
      · cases D.arc u v <;> simp [hS]
      · cases D.arc u v <;> simp [hB]
    omega
  have hA : countFin (fun v => A v && D.arc u v) ≤ countFin A - 1 := by
    have herase := countFin_erase_single A u hu
    have hmono : countFin (fun v => A v && D.arc u v) ≤ countFin (fun v => A v && decide (v ≠ u)) := by
      apply countFin_mono
      intro v hv
      simp at hv
      have hne : v ≠ u := fun h => by subst h; rw [D.loopless v] at hv; exact Bool.noConfusion hv.2
      simp [hv.1, hne]
    omega
  have hS : countFin (fun v => S v && D.arc u v) ≤ countFin S :=
    countFin_mono _ _ (fun v hv => by simp at hv; exact hv.1)
  omega

/-- Cut-size lower bound using side `A`:
    `countFin A * (d + 1) ≤ arcsBetween D A B + countFin A * (countFin A + countFin S)`. -/
theorem cut_size_lower_bound_A {n d : Nat} (D : Digraph n) (hdeg : HasMinSemiDeg D d)
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) :
    countFin A * (d + 1) ≤ arcsBetween D A B + countFin A * (countFin A + countFin S) := by
  have hper : ∀ u : Fin n,
      (if A u then d + 1 else 0) ≤
      (if A u then countFin (fun v => B v && D.arc u v) else 0) +
      (if A u then countFin A + countFin S else 0) := by
    intro u
    cases hu : A u
    · simp
    · simp only [ite_true]
      have hd := (hdeg u).1
      have hcut := outDeg_le_cut_parts D hp hu
      have hApos := hp.nonemptyA
      omega
  have hsum := sumFin_mono _ _ hper
  rw [sumFin_add] at hsum
  have hL : sumFin n (fun u => if A u then d + 1 else 0) = countFin A * (d + 1) := by
    have : sumFin n (fun u => if A u then d + 1 else 0) =
           sumFin n (fun u => (if A u then 1 else 0) * (d + 1)) :=
      sumFin_congr _ _ (fun u => by cases A u <;> simp)
    rw [this, sumFin_mul_right, sumFin_eq_countFin]
  have hR : sumFin n (fun u => if A u then countFin A + countFin S else 0) =
      countFin A * (countFin A + countFin S) := by
    have : sumFin n (fun u => if A u then countFin A + countFin S else 0) =
           sumFin n (fun u => (if A u then 1 else 0) * (countFin A + countFin S)) :=
      sumFin_congr _ _ (fun u => by cases A u <;> simp)
    rw [this, sumFin_mul_right, sumFin_eq_countFin]
  rw [hL, hR] at hsum
  exact hsum

/-- Symmetric cut-size lower bound using `a = min(|A|, |B|)` and `h = ⌊(n - k + 1)/2⌋`:
    `a * (h + 1 - a) ≤ arcsBetween D A B` (stated cleanly without subtraction loss). -/
theorem cut_size_lower_bound {n k : Nat} (D : Digraph n) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) (hS : countFin S = k - 1) :
    let a := min (countFin A) (countFin B)
    let h := (n - k + 1) / 2
    a * (h + 1) ≤ arcsBetween D A B + a * a := by
  intro a h
  have hd_eq : (n + k - 1) / 2 = (k - 1) + h := by omega
  rcases Nat.le_total (countFin A) (countFin B) with hAB | hBA
  · have ha : a = countFin A := Nat.min_eq_left hAB
    have hA := cut_size_lower_bound_A D hdeg hp
    rw [hd_eq, hS, ← ha] at hA
    -- a * (k - 1 + h + 1) <= e + a * (a + (k - 1))
    have h1 : a * (k - 1 + h + 1) = a * (k - 1) + a * (h + 1) := by
      rw [Nat.add_assoc, Nat.mul_add]
    have h2 : a * (a + (k - 1)) = a * a + a * (k - 1) := Nat.mul_add a a (k - 1)
    omega
  · have ha : a = countFin B := Nat.min_eq_right hBA
    have hB := cut_size_lower_bound_A (revDigraph D) (hasMinSemiDeg_rev hdeg) (isCutPartition_rev hp)
    rw [arcsBetween_rev, hd_eq, hS, ← ha] at hB
    have h1 : a * (k - 1 + h + 1) = a * (k - 1) + a * (h + 1) := by
      rw [Nat.add_assoc, Nat.mul_add]
    have h2 : a * (a + (k - 1)) = a * a + a * (k - 1) := Nat.mul_add a a (k - 1)
    omega

/-- Concavity of `a ↦ a * (h + 1 - a)` on `[c, h - c]`:
    for `c ≤ a` and `a + c ≤ h`, we have `c * (h + 1 - c) ≤ a * (h + 1 - a)`. -/
theorem cut_concavity (a c h : Nat) (hlo : c ≤ a) (hhi : a + c ≤ h) :
    c * (h + 1 - c) ≤ a * (h + 1 - a) := by
  have hdiff : (a - c) * (h + 1 - a - c) + c * (h + 1 - c) = a * (h + 1 - a) := by
    have h1 : a = c + (a - c) := by omega
    have h2 : h + 1 - c = (h + 1 - a) + (a - c) := by omega
    have h3 : h + 1 - a = (h + 1 - a - c) + c := by omega
    have e1 : c * (h + 1 - c) = c * (h + 1 - a) + c * (a - c) := by rw [h2, Nat.mul_add]
    have e2 : a * (h + 1 - a) = c * (h + 1 - a) + (a - c) * (h + 1 - a) := by
      conv => lhs; arg 1; rw [h1]
      exact Nat.add_mul c (a - c) (h + 1 - a)
    have e3 : (a - c) * (h + 1 - a) = (a - c) * (h + 1 - a - c) + (a - c) * c := by
      conv => lhs; arg 2; rw [h3]
      exact Nat.mul_add (a - c) (h + 1 - a - c) c
    have e4 : (a - c) * c = c * (a - c) := Nat.mul_comm _ _
    omega
  omega

/-- Every cut partition with `|S| = k - 1` has `a = min(|A|, |B|) ≤ h = ⌊(n - k + 1)/2⌋`,
    so `a ≤ arcsBetween D A B`. -/
theorem cut_size_ge_a {n k : Nat} (D : Digraph n) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) (hS : countFin S = k - 1) :
    min (countFin A) (countFin B) ≤ arcsBetween D A B := by
  have hsum := isCutPartition_sum hp
  have ha_le : min (countFin A) (countFin B) ≤ (n - k + 1) / 2 := by
    have : 2 * min (countFin A) (countFin B) ≤ countFin A + countFin B := by omega
    omega
  have hcut := cut_size_lower_bound D hk hn hdeg hp hS
  dsimp only at hcut
  let a := min (countFin A) (countFin B)
  let h := (n - k + 1) / 2
  have h1 : a * (a + 1) ≤ a * (h + 1) := Nat.mul_le_mul_left a (Nat.add_le_add_right ha_le 1)
  have h2 : a * (a + 1) = a * a + a := by rw [Nat.mul_add, Nat.mul_one]
  change a * (h + 1) ≤ arcsBetween D A B + a * a at hcut
  change a ≤ arcsBetween D A B
  omega

/-! ### Digon-balance degree lower bounds & elimination of small cuts -/

/-- Digon out-degree of `v` in an orientation `T` of `D`. -/
def digonOutDeg {n : Nat} (D T : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => (digonGraph D).adj v w && T.arc v w)

/-- Digon in-degree of `v` in an orientation `T` of `D`. -/
def digonInDeg {n : Nat} (D T : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => (digonGraph D).adj v w && T.arc w v)

/-- Single out-arc count of `v` in `D`. -/
def singleOutDeg {n : Nat} (D : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => D.arc v w && !D.arc w v)

/-- Single in-arc count of `v` in `D`. -/
def singleInDeg {n : Nat} (D : Digraph n) (v : Fin n) : Nat :=
  countFin (fun w => D.arc w v && !D.arc v w)

/-- `T` is a balanced orientation of `D` if `|b^+(v) - b^-(v)| ≤ 1` for every vertex `v`. -/
def IsBalancedOrientation {n : Nat} (T D : Digraph n) : Prop :=
  IsOrientation T D ∧
  ∀ v : Fin n, digonInDeg D T v ≤ digonOutDeg D T v + 1 ∧
               digonOutDeg D T v ≤ digonInDeg D T v + 1

theorem isBalancedOrientation_rev {n : Nat} {T D : Digraph n} (hb : IsBalancedOrientation T D) :
    IsBalancedOrientation (revDigraph T) (revDigraph D) := by
  refine ⟨isOrientation_rev hb.1, fun v => ?_⟩
  have h1 : digonOutDeg (revDigraph D) (revDigraph T) v = digonInDeg D T v := by
    unfold digonOutDeg digonInDeg digonGraph revDigraph
    apply countFin_congr; intro w; simp [Bool.and_comm]
  have h2 : digonInDeg (revDigraph D) (revDigraph T) v = digonOutDeg D T v := by
    unfold digonOutDeg digonInDeg digonGraph revDigraph
    apply countFin_congr; intro w; simp [Bool.and_comm]
  rw [h1, h2]
  exact ⟨(hb.2 v).2, (hb.2 v).1⟩

theorem outDeg_decomp_D {n : Nat} (D : Digraph n) (v : Fin n) :
    outDeg D v = gDeg (digonGraph D) v + singleOutDeg D v := by
  unfold outDeg gDeg singleOutDeg
  rw [countFin_disjoint_add]
  · apply countFin_congr; intro w; dsimp only [digonGraph]; cases D.arc v w <;> cases D.arc w v <;> rfl
  · intro w h; dsimp only [digonGraph] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1.2] at h; exact Bool.noConfusion h.2.2

theorem outDeg_decomp_T {n : Nat} {T D : Digraph n} (hT : IsOrientation T D) (v : Fin n) :
    outDeg T v = digonOutDeg D T v + singleOutDeg D v := by
  unfold outDeg digonOutDeg singleOutDeg
  rw [countFin_disjoint_add]
  · apply countFin_congr
    intro w
    dsimp only [digonGraph]
    cases hvw : D.arc v w <;> cases hwv : D.arc w v
    · have ht : T.arc v w = false := by
        cases h : T.arc v w; rfl
        exfalso; have := hT.2.1 v w h; rw [hvw] at this; exact Bool.noConfusion this
      simp [ht]
    · have ht : T.arc v w = false := by
        cases h : T.arc v w; rfl
        exfalso; have := hT.2.1 v w h; rw [hvw] at this; exact Bool.noConfusion this
      simp [ht]
    · have ht : T.arc v w = true := hT.2.2.1 v w hvw hwv
      simp [ht]
    · simp
  · intro w h; dsimp only [digonGraph] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1.1.2] at h; exact Bool.noConfusion h.2.2

theorem digonDeg_eq_out_add_in {n : Nat} {T D : Digraph n} (hT : IsOrientation T D) (v : Fin n) :
    digonOutDeg D T v + digonInDeg D T v = gDeg (digonGraph D) v := by
  unfold digonOutDeg digonInDeg gDeg
  rw [countFin_disjoint_add]
  · apply countFin_congr
    intro w
    dsimp only [digonGraph]
    cases hvw : D.arc v w <;> cases hwv : D.arc w v
    · simp
    · simp
    · simp
    · rcases hT.2.2.2 v w hvw hwv with ht | ht <;> simp [ht]
  · intro w ⟨h1, h2⟩
    simp only [Bool.and_eq_true] at h1 h2
    exact hT.1 v w ⟨h1.2, h2.2⟩

/-- Scalar balance inequality: `k + s^+/2 ≤ outDeg T v`. -/
theorem balanced_outDeg_ge {n k : Nat} {T D : Digraph n}
    (hb : IsBalancedOrientation T D) (hdeg : HasMinSemiDeg D (2 * k)) (v : Fin n) :
    k + singleOutDeg D v / 2 ≤ outDeg T v := by
  have h1 := outDeg_decomp_D D v
  have h2 := outDeg_decomp_T hb.1 v
  have h3 := digonDeg_eq_out_add_in hb.1 v
  have h4 := (hdeg v).1
  have h5 := (hb.2 v).1
  omega

/-- Symmetric scalar balance inequality for in-degrees: `k + singleInDeg / 2 ≤ inDeg T v`. -/
theorem balanced_inDeg_ge {n k : Nat} {T D : Digraph n}
    (hb : IsBalancedOrientation T D) (hdeg : HasMinSemiDeg D (2 * k)) (v : Fin n) :
    k + singleInDeg D v / 2 ≤ inDeg T v :=
  balanced_outDeg_ge (isBalancedOrientation_rev hb) (hasMinSemiDeg_rev hdeg) v

/-- Total internal arcs of an oriented digraph on a subset `A` satisfies `2 * e_T(A) ≤ |A| * (|A| - 1)`. -/
theorem two_mul_arcsBetween_self_le {n : Nat} (T : Digraph n) (hO : IsOriented T) (A : Fin n → Bool) :
    2 * arcsBetween T A A ≤ countFin A * (countFin A - 1) := by
  have hsym : arcsBetween T A A = arcsBetween (revDigraph T) A A := (arcsBetween_rev T A A).symm
  have hsum : arcsBetween T A A + arcsBetween (revDigraph T) A A ≤ countFin A * (countFin A - 1) := by
    unfold arcsBetween revDigraph
    rw [← sumFin_add]
    have hper : ∀ u : Fin n,
        (if A u then countFin (fun v => A v && T.arc u v) else 0) +
        (if A u then countFin (fun v => A v && T.arc v u) else 0) ≤
        (if A u then countFin A - 1 else 0) := by
      intro u
      cases hu : A u
      · simp
      · simp only [ite_true]
        rw [countFin_disjoint_add _ _ (fun v ⟨h1, h2⟩ => by
          simp at h1 h2; exact hO u v ⟨h1.2, h2.2⟩)]
        have herase := countFin_erase_single A u hu
        have hmono : countFin (fun v => (A v && T.arc u v) || (A v && T.arc v u)) ≤
            countFin (fun v => A v && decide (v ≠ u)) := by
          apply countFin_mono
          intro v hv
          simp at hv
          rcases hv with ⟨hAv, h1⟩ | ⟨hAv, h2⟩
          · have hne : v ≠ u := fun h => by subst h; rw [T.loopless v] at h1; exact Bool.noConfusion h1
            simp [hAv, hne]
          · have hne : v ≠ u := fun h => by subst h; rw [T.loopless v] at h2; exact Bool.noConfusion h2
            simp [hAv, hne]
        omega
    calc sumFin n _ ≤ sumFin n (fun u => if A u then countFin A - 1 else 0) := sumFin_mono _ _ hper
      _ = countFin A * (countFin A - 1) := by
          have : sumFin n (fun u => if A u then countFin A - 1 else 0) =
                 sumFin n (fun u => (if A u then 1 else 0) * (countFin A - 1)) :=
            sumFin_congr _ _ (fun u => by cases A u <;> simp)
          rw [this, sumFin_mul_right, sumFin_eq_countFin]
  omega

/-- Any orientation with `min(outDeg, inDeg) ≥ k` eliminates cuts with `min(|A|, |B|) ∈ {1, 2}`. -/
theorem min_deg_rules_out_small_1_2 {n k : Nat} (T : Digraph n) (hk : 1 ≤ k)
    (hO : IsOriented T) (hdeg : HasMinSemiDeg T k)
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) (hS : countFin S = k - 1)
    (hzero : arcsBetween T A B = 0) :
    3 ≤ min (countFin A) (countFin B) := by
  have hside : ∀ (X Y Z : Fin n → Bool) (T' : Digraph n),
      IsOriented T' → HasMinSemiDeg T' k → IsCutPartition X Y Z →
      countFin Y = k - 1 → arcsBetween T' X Z = 0 → 3 ≤ countFin X := by
    intro X Y Z T' hO' hdeg' hp' hY' hz'
    have hsum_ge : countFin X * k ≤ sumFin n (fun u => if X u then outDeg T' u else 0) := by
      have : countFin X * k = sumFin n (fun u => if X u then k else 0) := by
        have e : sumFin n (fun u => if X u then k else 0) =
                 sumFin n (fun u => (if X u then 1 else 0) * k) :=
          sumFin_congr _ _ (fun u => by cases X u <;> simp)
        rw [e, sumFin_mul_right, sumFin_eq_countFin]
      rw [this]
      apply sumFin_mono
      intro u
      cases hu : X u
      · simp
      · simp [(hdeg' u).1]
    have hsum_le : sumFin n (fun u => if X u then outDeg T' u else 0) ≤
        arcsBetween T' X X + countFin X * (k - 1) := by
      have hper : ∀ u : Fin n,
          (if X u then outDeg T' u else 0) ≤
          (if X u then countFin (fun v => X v && T'.arc u v) else 0) +
          (if X u then k - 1 else 0) := by
        intro u
        cases hu : X u
        · simp
        · simp only [ite_true]
          have hdisj : outDeg T' u =
              countFin (fun v => X v && T'.arc u v) +
              countFin (fun v => Y v && T'.arc u v) +
              countFin (fun v => Z v && T'.arc u v) := by
            have h1 := countFin_disjoint_add (fun v => X v && T'.arc u v) (fun v => Y v && T'.arc u v)
              (fun v ⟨a, b⟩ => by simp at a b; exact hp'.disjAS v ⟨a.1, b.1⟩)
            have h2 := countFin_disjoint_add
              (fun v => (X v && T'.arc u v) || (Y v && T'.arc u v)) (fun v => Z v && T'.arc u v)
              (fun v ⟨a, b⟩ => by
                simp at a b
                rcases a with a | a
                · exact hp'.disjAB v ⟨a.1, b.1⟩
                · exact hp'.disjSB v ⟨a.1, b.1⟩)
            have h3 : countFin (fun v => ((X v && T'.arc u v) || (Y v && T'.arc u v)) || (Z v && T'.arc u v)) =
                outDeg T' u := by
              unfold outDeg; apply countFin_congr; intro v
              rcases hp'.cover v with hX | hY | hZ
              · cases T'.arc u v <;> simp [hX]
              · cases T'.arc u v <;> simp [hY]
              · cases T'.arc u v <;> simp [hZ]
            omega
          have hZ0 : countFin (fun v => Z v && T'.arc u v) = 0 := by
            rw [← countFin_false n]
            apply countFin_congr
            intro v
            cases hv : Z v
            · simp
            · simp [no_arc_of_arcsBetween_zero hz' hu hv]
          have hYle : countFin (fun v => Y v && T'.arc u v) ≤ k - 1 := by
            rw [← hY']
            exact countFin_mono _ _ (fun v hv => by simp at hv; exact hv.1)
          omega
      have hsm := sumFin_mono _ _ hper
      rw [sumFin_add] at hsm
      have hYtot : sumFin n (fun u => if X u then k - 1 else 0) = countFin X * (k - 1) := by
        have e : sumFin n (fun u => if X u then k - 1 else 0) =
                 sumFin n (fun u => (if X u then 1 else 0) * (k - 1)) :=
          sumFin_congr _ _ (fun u => by cases X u <;> simp)
        rw [e, sumFin_mul_right, sumFin_eq_countFin]
      rw [hYtot] at hsm
      exact hsm
    have hself := two_mul_arcsBetween_self_le T' hO' X
    have hX1 := hp'.nonemptyA
    -- 2 * |X| * k <= |X| * (|X| - 1) + 2 * |X| * (k - 1) ==> 2 * |X| <= |X| * (|X| - 1) ==> |X| >= 3
    have hmul : 2 * countFin X ≤ countFin X * (countFin X - 1) := by
      have : countFin X * k = countFin X * (k - 1) + countFin X := by
        have hk' : k = (k - 1) + 1 := by omega
        conv => lhs; rw [hk']
        rw [Nat.mul_add, Nat.mul_one]
      omega
    by_cases hX3 : countFin X ≤ 2
    · have : countFin X = 1 ∨ countFin X = 2 := by omega
      rcases this with h | h <;> rw [h] at hmul <;> omega
    · omega
  exact Nat.le_min.mpr
    ⟨hside A S B T hO hdeg hp hS hzero,
     hside B S A (revDigraph T) (fun u v h => hO v u h) (hasMinSemiDeg_rev hdeg)
       (isCutPartition_rev hp) hS (by rw [arcsBetween_rev]; exact hzero)⟩

/-- Exact small-side common-neighbor disagreement upper bound (handles all `W`, including `W ⊆ S`):
    If `T` is a balanced orientation of `D` with `δ⁰(D) ≥ 2k`, and `(A, S, B)` is a zero-arc cut
    with `|S| = k - 1` and `3 ≤ |A| ≤ C`, then there exist distinct `u, v ∈ A` such that:
    (1) `|N_G(u) ∩ N_G(v)| ≥ 4k - n - 2*(2C - 3)`, and
    (2) the number of `w ∈ N_G(u) ∩ N_G(v)` with `T.arc u w ≠ T.arc v w` is at most `3 * (C - 2)`. -/
theorem small_side_disagreements_A {n k C : Nat} (D T : Digraph n) (hk : 1 ≤ k)
    (hb : IsBalancedOrientation T D) (hdeg : HasMinSemiDeg D (2 * k))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) (hS : countFin S = k - 1)
    (hzero : arcsBetween T A B = 0) (hA3 : 3 ≤ countFin A) (hAC : countFin A ≤ C) :
    ∃ u v : Fin n, u ≠ v ∧
      4 * k ≤ countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) + n + 2 * (2 * C - 3) ∧
      countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
                          (T.arc u w != T.arc v w)) ≤ 3 * (C - 2) := by
  -- Pick two distinct vertices u, v ∈ A
  obtain ⟨u, huA⟩ := exists_mem_of_countFin_pos A (by omega)
  have herase := countFin_erase_single A u huA
  obtain ⟨v, hvA'⟩ := exists_mem_of_countFin_pos (fun x => A x && decide (x ≠ u)) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvA'
  obtain ⟨hvA, hvu⟩ := hvA'
  have huv : u ≠ v := Ne.symm hvu
  refine ⟨u, v, huv, ?_, ?_⟩
  · -- Lower bound on |N_G(u) ∩ N_G(v)|
    have hdeg_G : ∀ x : Fin n, A x = true → 2 * k ≤ gDeg (digonGraph D) x + (2 * C - 3) := by
      intro x hx
      have hbal := balanced_outDeg_ge hb hdeg x
      have hout_le : outDeg T x ≤ (countFin A - 1) + (k - 1) := by
        have hcut := outDeg_le_cut_parts T hp hx
        have hB0 : countFin (fun w => B w && T.arc x w) = 0 := by
          rw [← countFin_false n]
          apply countFin_congr; intro w
          cases hw : B w
          · simp
          · simp [no_arc_of_arcsBetween_zero hzero hx hw]
        omega
      have hs_le : singleOutDeg D x ≤ 2 * C - 3 := by omega
      have hdecomp := outDeg_decomp_D D x
      have hDx := (hdeg x).1
      omega
    have hGu := hdeg_G u huA
    have hGv := hdeg_G v hvA
    have hui := countFin_union_add_inter (fun w => (digonGraph D).adj u w) (fun w => (digonGraph D).adj v w)
    have hunion_le := countFin_le (fun w => (digonGraph D).adj u w || (digonGraph D).adj v w)
    unfold gDeg at hGu hGv
    omega
  · -- Upper bound on disagreements: at most 2*(|A|-2) outside A (all in S) + (|A|-2) inside A
    -- First, for any x ∈ A, P_x := {w ∈ S : T.arc x w = true} has |S \ P_x| ≤ |A| - 2.
    have hmiss_S : ∀ x : Fin n, A x = true →
        countFin (fun w => S w && !T.arc x w) ≤ countFin A - 2 := by
      intro x hx
      have hkx : k ≤ outDeg T x := by
        have := balanced_outDeg_ge hb hdeg x; omega
      have hcut := outDeg_le_cut_parts T hp hx
      have hB0 : countFin (fun w => B w && T.arc x w) = 0 := by
        rw [← countFin_false n]
        apply countFin_congr; intro w
        cases hw : B w
        · simp
        · simp [no_arc_of_arcsBetween_zero hzero hx hw]
      have hsplit : outDeg T x =
          countFin (fun w => A w && T.arc x w) +
          countFin (fun w => S w && T.arc x w) +
          countFin (fun w => B w && T.arc x w) := by
        have h1 := countFin_disjoint_add (fun w => A w && T.arc x w) (fun w => S w && T.arc x w)
          (fun w ⟨a, b⟩ => by simp at a b; exact hp.disjAS w ⟨a.1, b.1⟩)
        have h2 := countFin_disjoint_add
          (fun w => (A w && T.arc x w) || (S w && T.arc x w)) (fun w => B w && T.arc x w)
          (fun w ⟨a, b⟩ => by
            simp at a b
            rcases a with a | a
            · exact hp.disjAB w ⟨a.1, b.1⟩
            · exact hp.disjSB w ⟨a.1, b.1⟩)
        have h3 : countFin (fun w => ((A w && T.arc x w) || (S w && T.arc x w)) || (B w && T.arc x w)) =
            outDeg T x := by
          unfold outDeg; apply countFin_congr; intro w
          rcases hp.cover w with hA | hS' | hB
          · cases T.arc x w <;> simp [hA]
          · cases T.arc x w <;> simp [hS']
          · cases T.arc x w <;> simp [hB]
        omega
      have hA_le : countFin (fun w => A w && T.arc x w) ≤ countFin A - 1 := by
        have he := countFin_erase_single A x hx
        have hm : countFin (fun w => A w && T.arc x w) ≤ countFin (fun w => A w && decide (w ≠ x)) := by
          apply countFin_mono; intro w hw; simp at hw
          have hne : w ≠ x := fun h => by subst h; rw [T.loopless w] at hw; exact Bool.noConfusion hw.2
          simp [hw.1, hne]
        omega
      have hSsplit := countFin_and_add_and_not S (fun w => T.arc x w)
      omega
    have hmu := hmiss_S u huA
    have hmv := hmiss_S v hvA
    -- Every disagreeing common neighbor w either lies in A \ {u, v}, or in S \ P_u, or in S \ P_v!
    -- (Cannot lie in B because both T.arc u w = false and T.arc v w = false for w ∈ B!)
    let badA : Fin n → Bool := fun w => A w && decide (w ≠ u) && decide (w ≠ v)
    let badSu : Fin n → Bool := fun w => S w && !T.arc u w
    let badSv : Fin n → Bool := fun w => S w && !T.arc v w
    have hsub : countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
                                    (T.arc u w != T.arc v w)) ≤
                countFin (fun w => badA w || badSu w || badSv w) := by
      apply countFin_mono
      intro w hw
      simp only [Bool.and_eq_true, bne_iff_ne] at hw
      rcases hw with ⟨⟨hgu, hgv⟩, hdiff⟩
      have hwu : w ≠ u := fun h => by subst h; rw [(digonGraph D).loopless w] at hgu; exact Bool.noConfusion hgu
      have hwv : w ≠ v := fun h => by subst h; rw [(digonGraph D).loopless w] at hgv; exact Bool.noConfusion hgv
      rcases hp.cover w with hAw | hSw | hBw
      · simp [badA, hAw, hwu, hwv]
      · cases htu : T.arc u w <;> cases htv : T.arc v w
        · exact False.elim (hdiff (by rw [htu, htv]))
        · simp [badSu, hSw, htu]
        · simp [badSv, hSw, htv]
        · exact False.elim (hdiff (by rw [htu, htv]))
      · have h1 := no_arc_of_arcsBetween_zero hzero huA hBw
        have h2 := no_arc_of_arcsBetween_zero hzero hvA hBw
        exact False.elim (hdiff (by rw [h1, h2]))
    have hbadA_card : countFin badA = countFin A - 2 := by
      have h1 := countFin_erase_single A u huA
      have h2 := countFin_erase_single (fun w => A w && decide (w ≠ u)) v (by simp [hvA, hvu])
      change countFin badA + 1 = countFin (fun w => A w && decide (w ≠ u)) at h2
      omega
    have hunion1 : countFin (fun w => badA w || badSu w || badSv w) ≤
        countFin (fun w => badA w || badSu w) + countFin badSv := by
      have := countFin_union_add_inter (fun w => badA w || badSu w) badSv; omega
    have hunion2 : countFin (fun w => badA w || badSu w) ≤ countFin badA + countFin badSu := by
      have := countFin_union_add_inter badA badSu; omega
    change countFin badSu ≤ countFin A - 2 at hmu
    change countFin badSv ≤ countFin A - 2 at hmv
    omega

/-- Unified small-side disagreement theorem covering BOTH `|A| ≤ C` and `|B| ≤ C`
    with the SAME disagreement predicate `T.arc u w != T.arc v w`! -/
theorem small_side_disagreements {n k C : Nat} (D T : Digraph n) (hk : 1 ≤ k)
    (hb : IsBalancedOrientation T D) (hdeg : HasMinSemiDeg D (2 * k))
    {A S B : Fin n → Bool} (hp : IsCutPartition A S B) (hS : countFin S = k - 1)
    (hzero : arcsBetween T A B = 0)
    (h3 : 3 ≤ min (countFin A) (countFin B)) (hC : min (countFin A) (countFin B) ≤ C) :
    ∃ u v : Fin n, u ≠ v ∧
      4 * k ≤ countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) + n + 2 * (2 * C - 3) ∧
      countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
                          (T.arc u w != T.arc v w)) ≤ 3 * (C - 2) := by
  rcases Nat.le_total (countFin A) (countFin B) with hAB | hBA
  · have ha : min (countFin A) (countFin B) = countFin A := Nat.min_eq_left hAB
    rw [ha] at h3 hC
    exact small_side_disagreements_A D T hk hb hdeg hp hS hzero h3 hC
  · have ha : min (countFin A) (countFin B) = countFin B := Nat.min_eq_right hBA
    rw [ha] at h3 hC
    obtain ⟨u, v, huv, hW, hdis⟩ := small_side_disagreements_A (revDigraph D) (revDigraph T) hk
      (isBalancedOrientation_rev hb) (hasMinSemiDeg_rev hdeg) (isCutPartition_rev hp) hS
      (by rw [arcsBetween_rev]; exact hzero) h3 hC
    refine ⟨u, v, huv, ?_, ?_⟩
    · have hW_eq : countFin (fun w => (digonGraph (revDigraph D)).adj u w && (digonGraph (revDigraph D)).adj v w) =
                   countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) := by
        apply countFin_congr; intro w; unfold digonGraph revDigraph; simp [Bool.and_comm]
      omega
    · -- On digons of D, T.arc w x = !T.arc x w, so (T.arc w u != T.arc w v) = (T.arc u w != T.arc v w)
      have hdis_eq : countFin (fun w => (digonGraph (revDigraph D)).adj u w && (digonGraph (revDigraph D)).adj v w &&
                                         ((revDigraph T).arc u w != (revDigraph T).arc v w)) =
                     countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w &&
                                         (T.arc u w != T.arc v w)) := by
        apply countFin_congr
        intro w
        have hdg : ∀ x, (digonGraph (revDigraph D)).adj x w = (digonGraph D).adj x w := by
          intro x; unfold digonGraph revDigraph; simp [Bool.and_comm]
        rw [hdg u, hdg v]
        cases hgu : (digonGraph D).adj u w
        · simp
        · cases hgv : (digonGraph D).adj v w
          · simp
          · simp only [Bool.true_and, revDigraph]
            have hflip : ∀ x, (digonGraph D).adj x w = true → T.arc w x = !T.arc x w := by
              intro x hx
              unfold digonGraph at hx
              simp only [Bool.and_eq_true] at hx
              have h1 := hb.1.1 x w
              have h2 := hb.1.2.2.2 x w hx.1 hx.2
              cases htxw : T.arc x w <;> cases htwx : T.arc w x <;> simp_all
            rw [hflip u hgu, hflip v hgv]
            cases T.arc u w <;> cases T.arc v w <;> rfl
      omega

end KStrongThresholdCert
