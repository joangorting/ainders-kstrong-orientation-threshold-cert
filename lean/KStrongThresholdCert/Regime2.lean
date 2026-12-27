/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Regime 2 End-to-End Existence Proof (`100 * (n - 3 * k) < n`, `n ≥ 10^9`):
  1. Deduce `δ⁰(D) ≥ 2k` and `d_G(v) ≥ 0.32 n` for the digon graph `G`.
  2. Invoke `partition_lemma` to get `P : ClusterPartition n` (`r ≤ 3`).
  3. Fix prescribed cross-pool signs `σ = chooseCrossSigns m01 m02 m12` and
     vertex parity targets `τ : Fin n → Int` (`τ v ∈ {-1, 0, +1}`).
  4. Prove Event `H` lower bound `8^M ≤ n^6 * #H` (`hH_lb`) from `eventH_count_lower` and `m_ij + 1 ≤ n^2`.
  5. Bound all five bad-event counts (`badHakSmall`, `badHakLarge`, `badMid`,
     `badLow`, `badPair`) so `8 * n^6 * bad_j < 8^M`, hence total bad `< #H`.
  6. Extract `ω ∈ H \ Bad` via `exists_good_in_H`, repair all 3 clusters via
     `hakimi_cluster_repair`, assemble balanced orientation `T = completeOrient D P ω O`,
     and eliminate every possible zero-arc cut `(A, S, B)` (`a ∈ {1,2}`, `3 ≤ a ≤ 13`,
     `14 ≤ a ≤ h - 13`, `a > h - 13`).
-/
import KStrongThresholdCert.Regime2Setup

namespace KStrongThresholdCert

/-! ### Small-Base Power Conversion Helpers -/

private theorem cancel_pow_ratio (a b r e x Y : Nat)
    (hstep : 2 * b ^ r ≤ a ^ r) (hba : b ≤ a) (ha : 1 ≤ a) (_hr : 1 ≤ r)
    (h : a ^ e * x ≤ Y * b ^ e) :
    2 ^ (e / r) * x ≤ Y := by
  have h1 : 2 ^ (e / r) * b ^ (r * (e / r)) ≤ a ^ (r * (e / r)) := by
    have hpow := Nat.pow_le_pow_left hstep (e / r)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    exact hpow
  have hrem : e = r * (e / r) + e % r := (Nat.div_add_mod e r).symm
  have hba_rem : b ^ (e % r) ≤ a ^ (e % r) := Nat.pow_le_pow_left hba (e % r)
  have h2 : 2 ^ (e / r) * b ^ e ≤ a ^ e := by
    conv => lhs; arg 2; rw [hrem, Nat.pow_add]
    conv => rhs; rw [hrem, Nat.pow_add]
    calc 2 ^ (e / r) * (b ^ (r * (e / r)) * b ^ (e % r))
        = (2 ^ (e / r) * b ^ (r * (e / r))) * b ^ (e % r) := (Nat.mul_assoc _ _ _).symm
      _ ≤ a ^ (r * (e / r)) * a ^ (e % r) := Nat.mul_le_mul h1 hba_rem
  have hmul : 2 ^ (e / r) * x * b ^ e ≤ Y * b ^ e := by
    calc 2 ^ (e / r) * x * b ^ e
        = (2 ^ (e / r) * b ^ e) * x := by ac_rfl
      _ ≤ a ^ e * x := Nat.mul_le_mul_right x h2
      _ ≤ Y * b ^ e := h
  by_cases hb0 : b = 0
  · subst hb0
    cases e with
    | zero =>
      have : 0 / r = 0 := Nat.zero_div r
      rw [this, Nat.pow_zero, Nat.one_mul]
      simpa using h
    | succ e' =>
      have h0 : 0 ^ (e' + 1) = 0 := Nat.zero_pow (by omega)
      rw [h0, Nat.mul_zero] at h
      have ha_pos : 0 < a ^ (e' + 1) := Nat.pow_pos (by omega)
      have hx0 : x = 0 := by
        cases x with
        | zero => rfl
        | succ x' =>
          have : 0 < a ^ (e' + 1) * (x' + 1) := Nat.mul_pos ha_pos (by omega)
          omega
      rw [hx0, Nat.mul_zero]; exact Nat.zero_le Y
  · exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

private theorem step_16_11 : 2 * 11 ^ 2 ≤ 16 ^ 2 := by decide
private theorem step_8_5 : 2 * 5 ^ 2 ≤ 8 ^ 2 := by decide
private theorem step_64_55 : 2 * 55 ^ 5 ≤ 64 ^ 5 := by decide
private theorem step_343_250 : 2 * 250 ^ 3 ≤ 343 ^ 3 := by decide
private theorem step_4096_1875 : 2 * 1875 ^ 1 ≤ 4096 ^ 1 := by decide

/-! ### Cluster Parity Matching & Pool Size Identities -/

private theorem pool_counts_disjoint {n : Nat} (D : Digraph n) (P : ClusterPartition n) :
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    (∀ i, ¬ (poolEdge D P c0 c1 i = true ∧ poolEdge D P c0 c2 i = true)) ∧
    (∀ i, ¬ (poolEdge D P c0 c1 i = true ∧ poolEdge D P c1 c2 i = true)) ∧
    (∀ i, ¬ (poolEdge D P c0 c2 i = true ∧ poolEdge D P c1 c2 i = true)) := by
  intro c0 c1 c2
  have haux : ∀ p1 p2 : Fin 3,
      (¬ (((decide (p1 = c0) && decide (p2 = c1)) || (decide (p1 = c1) && decide (p2 = c0))) = true ∧
          ((decide (p1 = c0) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c0))) = true)) ∧
      (¬ (((decide (p1 = c0) && decide (p2 = c1)) || (decide (p1 = c1) && decide (p2 = c0))) = true ∧
          ((decide (p1 = c1) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c1))) = true)) ∧
      (¬ (((decide (p1 = c0) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c0))) = true ∧
          ((decide (p1 = c1) && decide (p2 = c2)) || (decide (p1 = c2) && decide (p2 = c1))) = true)) := by
    decide
  refine ⟨fun i => (haux _ _).1, fun i => (haux _ _).2.1, fun i => (haux _ _).2.2⟩

private theorem poolEdge_eq_edgesBetweenG {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (a b : Fin 3) (hab : a ≠ b) :
    countFin (poolEdge D P a b) = edgesBetweenG (digonGraph D) (partSet P a) (partSet P b) := by
  have hdisj : ∀ v, ¬ (partSet P a v = true ∧ partSet P b v = true) := by
    intro v ⟨h1, h2⟩; simp [partSet] at h1 h2; exact hab (h1.symm.trans h2)
  rw [← countFin_edges_between_eq (digonGraph D) (partSet P a) (partSet P b) hdisj]
  rfl

private theorem cluster_boundary_eq_pools {n : Nat} (D : Digraph n) (P : ClusterPartition n) :
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    let m01 := countFin (poolEdge D P c0 c1)
    let m02 := countFin (poolEdge D P c0 c2)
    let m12 := countFin (poolEdge D P c1 c2)
    edgesBetweenG (digonGraph D) (partSet P c0) (fun v => !partSet P c0 v) = m01 + m02 ∧
    edgesBetweenG (digonGraph D) (partSet P c1) (fun v => !partSet P c1 v) = m01 + m12 ∧
    edgesBetweenG (digonGraph D) (partSet P c2) (fun v => !partSet P c2 v) = m02 + m12 := by
  intro c0 c1 c2 m01 m02 m12
  have hsplit : ∀ (a b d : Fin 3), a ≠ b → a ≠ d → b ≠ d →
      (∀ x : Fin 3, x = a ∨ x = b ∨ x = d) →
      edgesBetweenG (digonGraph D) (partSet P a) (fun v => !partSet P a v) =
      edgesBetweenG (digonGraph D) (partSet P a) (partSet P b) +
      edgesBetweenG (digonGraph D) (partSet P a) (partSet P d) := by
    intro a b d hab had hbd hall
    unfold edgesBetweenG
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    cases partSet P a u
    · simp
    · simp only [ite_true]
      rw [countFin_disjoint_add]
      · apply countFin_congr; intro v
        rcases hall (P.part v) with h | h | h <;> simp [partSet, h, hab, had, hbd, hab.symm, had.symm, hbd.symm]
      · intro v ⟨h1, h2⟩
        simp [partSet] at h1 h2; exact hbd (h1.1.symm.trans h2.1)
  have hfin3 : ∀ x : Fin 3, x = c0 ∨ x = c1 ∨ x = c2 := by
    intro ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h01 := poolEdge_eq_edgesBetweenG D P c0 c1 (by decide)
  have h02 := poolEdge_eq_edgesBetweenG D P c0 c2 (by decide)
  have h12 := poolEdge_eq_edgesBetweenG D P c1 c2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit c0 c1 c2 (by decide) (by decide) (by decide) hfin3, ← h01, ← h02]
  · rw [hsplit c1 c0 c2 (by decide) (by decide) (by decide) (fun x => by rcases hfin3 x with h | h | h <;> simp [h])]
    rw [edgesBetweenG_symm (digonGraph D) (partSet P c1) (partSet P c0), ← h01, ← h12]
  · rw [hsplit c2 c0 c1 (by decide) (by decide) (by decide) (fun x => by rcases hfin3 x with h | h | h <;> simp [h])]
    rw [edgesBetweenG_symm (digonGraph D) (partSet P c2) (partSet P c0),
        edgesBetweenG_symm (digonGraph D) (partSet P c2) (partSet P c1), ← h02, ← h12]

private theorem odd_count_parity_cluster {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) :
    countFin (fun v => U v && decide (gDeg G v % 2 = 1)) % 2 =
    edgesBetweenG G U (fun v => !U v) % 2 := by
  have hhand := sum_deg_sub_eq_two_internal_add_cut G (fun _ => true) U (fun _ _ => rfl)
  have hU_eq : edgesBetweenG G U (fun _ => true) = sumFin n (fun v => if U v then gDeg G v else 0) := by
    unfold edgesBetweenG gDeg
    apply sumFin_congr; intro u
    cases U u <;> simp
  have hcut_eq : edgesBetweenG G U (fun v => true && !U v) = edgesBetweenG G U (fun v => !U v) := rfl
  rw [hU_eq, hcut_eq] at hhand
  have hmod : sumFin n (fun v => if U v then gDeg G v else 0) % 2 =
      countFin (fun v => U v && decide (gDeg G v % 2 = 1)) % 2 := by
    have haux : ∀ (l : List (Fin n)),
        sumList l (fun v => if U v then gDeg G v else 0) % 2 =
        l.countP (fun v => U v && decide (gDeg G v % 2 = 1)) % 2 := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [sumList, List.countP_cons]
        cases U a
        · simp [ih]
        · by_cases hodd : gDeg G a % 2 = 1
          · simp [hodd]; omega
          · have hev : gDeg G a % 2 = 0 := by omega
            simp [hodd]; omega
    exact haux (List.finRange n)
  omega

private theorem pool_size_le_crossEdgesG {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (a b : Fin 3) (hab : a ≠ b) :
    countFin (poolEdge D P a b) ≤ crossEdgesG (digonGraph D) P := by
  rw [poolEdge_eq_edgesBetweenG D P a b hab]
  have h1 : edgesBetweenG (digonGraph D) (partSet P a) (partSet P b) ≤
      edgesBetweenG (digonGraph D) (partSet P a) (fun v => !partSet P a v) := by
    unfold edgesBetweenG
    apply sumFin_mono; intro u
    cases partSet P a u
    · simp
    · simp only [ite_true]
      apply countFin_mono; intro v hv
      simp only [Bool.and_eq_true, partSet, decide_eq_true_eq] at hv ⊢
      exact ⟨by simp [hv.1, hab.symm], hv.2⟩
  exact Nat.le_trans h1 (part_boundary_le_crossEdgesG (digonGraph D) P a)

/-! ### Five Union-Bound Lemmas for Regime 2 -/

/-- **Bad Event 1 (`badHakSmall`):**
    Small subsets `W ⊆ U_c` (`1 ≤ |W|`, `100|W| < 7n`, `2|W| ≤ |U_c|`) across all 3 clusters. -/
private def badHakSmallPred {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (c : Fin 3) (W : Fin n → Bool) (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Bool :=
  let G := digonGraph D
  let e := edgesBetweenG G W (fun v => partSet P c v && !W v)
  let A := e / 25 + 1
  decide (8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e) ||
  decide ((A : Int) ≤ sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0)) ||
  decide ((A : Int) ≤ -sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0)) ||
  decide ((A : Int) ≤ sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0)) ||
  decide ((A : Int) ≤ -sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0))

private theorem countFin_le_n {n : Nat} (p : Fin n → Bool) : countFin p ≤ n :=
  Nat.le_trans (countFin_mono p (fun _ => true) (fun _ _ => rfl)) (Nat.le_of_eq (countFin_true n))

private theorem sumProd_sumFin {b m k : Nat} (f : Fin k → (Fin m → Fin b) → Nat) :
    sumProd b m (fun ω => sumFin k (fun i => f i ω)) = sumFin k (fun i => sumProd b m (fun ω => f i ω)) := by
  have haux : ∀ (l : List (Fin k)),
      sumProd b m (fun ω => sumList l (fun i => f i ω)) = sumList l (fun i => sumProd b m (fun ω => f i ω)) := by
    intro l; induction l with
    | nil => simp only [sumList]; rw [sumProd_const, Nat.mul_zero]
    | cons a t ih => simp only [sumList]; rw [sumProd_add, ih]
  exact haux (List.finRange k)

private theorem badHakSmallPred_sum_le {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (c : Fin 3) (W : Fin n → Bool) :
    let M := (edgeListG (digonGraph D)).length
    let e := edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)
    let A := e / 25 + 1
    sumProd 8 M (fun ω => if badHakSmallPred D P c W ω then 1 else 0) ≤
    sumProd 8 M (fun ω =>
      if 8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e then 1 else 0) +
    sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) then 1 else 0) +
    sumProd 8 M (fun ω => if (A : Int) ≤ -sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) then 1 else 0) +
    sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) then 1 else 0) +
    sumProd 8 M (fun ω => if (A : Int) ≤ -sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) then 1 else 0) := by
  intro M e A
  rw [← sumProd_add, ← sumProd_add, ← sumProd_add, ← sumProd_add]
  apply sumProd_mono; intro ω
  unfold badHakSmallPred; dsimp only
  have h5 : ∀ a b c d f : Bool,
      (if (a || b || c || d || f) = true then 1 else 0) ≤
      ((((if a = true then 1 else 0) + (if b = true then 1 else 0)) +
        (if c = true then 1 else 0)) + (if d = true then 1 else 0)) + (if f = true then 1 else 0) := by
    decide
  have h := h5
    (decide (8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e))
    (decide ((A : Int) ≤ sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0)))
    (decide ((A : Int) ≤ -sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0)))
    (decide ((A : Int) ≤ sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0)))
    (decide ((A : Int) ≤ -sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0)))
  simpa only [decide_eq_true_eq] using h

private def validSmallW {n : Nat} (P : ClusterPartition n) (c : Fin 3) (w : Nat) (W : Fin n → Bool) : Bool :=
  decide (c.val < P.r) &&
  decide (countFin W = w) &&
  decide (100 * w < 7 * n) &&
  decide (2 * w ≤ countFin (partSet P c)) &&
  (List.finRange n).all (fun v => !W v || decide (P.part v = c))

private def badHakSmallCount {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Nat :=
  sumFin 3 (fun c =>
    sumFin (7 * n / 100) (fun wIdx =>
      let w := wIdx.val + 1
      sumProd n w (fun code =>
        let W := decodeTuple code
        if validSmallW P c w W && badHakSmallPred D P c W ω then 1 else 0)))

private theorem badHakSmall_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (hn : n0_threshold ≤ n)
    (hsmall : ∀ (c : Fin 3), c.val < P.r → ∀ W : Fin n → Bool,
      (∀ v, W v = true → P.part v = c) → 2 * countFin W ≤ countFin (partSet P c) →
      100 * countFin W < 7 * n →
      3 * n * countFin W ≤ 100 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)) :
    8 * n ^ 6 * sumProd 8 (edgeListG (digonGraph D)).length (badHakSmallCount D P) <
    8 ^ (edgeListG (digonGraph D)).length := by
  let M := (edgeListG (digonGraph D)).length
  let qS := n / 1_400_000
  have hqS_pos : 1 ≤ qS := by unfold qS n0_threshold at *; omega
  -- Key poly vs exp bound: 120 * n^8 < 2^qS!
  have hpoly : 120 * n ^ 8 < 2 ^ qS := by
    exact poly_n_lt_two_pow_div n n0_threshold 1_400_000 120 8 7 22 10
      (by omega) hn (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
      (by decide) (by decide) (by decide) (by unfold n0_threshold; omega)
  have hn_lt_2q : n < 2 ^ qS := by
    have h1 : n ≤ 120 * n ^ 8 := by
      have h8 : n ≤ n ^ 8 := by
        have hpos : 1 ≤ n ^ 7 := Nat.pow_pos (by unfold n0_threshold at hn; omega)
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * n ^ 7 := Nat.mul_le_mul_left n hpos
          _ = n ^ 8 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      omega
    omega
  -- Per-(c, w, code) bound: 2^(w * qS) * sumProd 8 M (if valid && pred then 1 else 0) ≤ 5 * 8^M
  have hper_code : ∀ (c : Fin 3) (wIdx : Fin (7 * n / 100)) (code : Fin (wIdx.val + 1) → Fin n),
      2 ^ ((wIdx.val + 1) * qS) *
        sumProd 8 M (fun ω =>
          if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
             badHakSmallPred D P c (decodeTuple code) ω then 1 else 0) ≤
      5 * 8 ^ M := by
    intro c wIdx code
    let w := wIdx.val + 1
    let W := decodeTuple code
    cases hv : validSmallW P c w W
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumProd_const]; simp
    · simp only [Bool.true_and]
      unfold validSmallW at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hv
      obtain ⟨⟨⟨⟨hc, hWcnt⟩, hW7⟩, hWhalf⟩, hWU'⟩ := hv
      have hWU : ∀ v, W v = true → P.part v = c := fun v hv' => by
        rcases hWU' v (List.mem_finRange v) with hF | hEq
        · rw [hv'] at hF; exact Bool.noConfusion hF
        · exact hEq
      have he_lb := hsmall c hc W hWU (by rw [hWcnt]; exact hWhalf) (by rw [hWcnt]; exact hW7)
      rw [hWcnt] at he_lb
      let e := edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)
      let A := e / 25 + 1
      have he_ub : e ≤ w * n := by
        unfold e edgesBetweenG
        calc sumFin n (fun u => if W u then countFin (fun v => (partSet P c v && !W v) && (digonGraph D).adj u v) else 0)
            ≤ sumFin n (fun u => if W u then n else 0) :=
              sumFin_mono _ _ (fun u => by cases W u; simp; simp [countFin_le_n])
          _ = countFin W * n := by
              rw [sumFin_congr _ (fun u => (if W u then 1 else 0) * n) (fun u => by cases W u <;> simp),
                  sumFin_mul_right, sumFin_eq_countFin]
          _ = w * n := by rw [hWcnt]
      have hcr_ub : edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) ≤ w * n := by
        unfold edgesBetweenG
        calc sumFin n (fun u => if W u then countFin (fun v => (!partSet P c v) && (digonGraph D).adj u v) else 0)
            ≤ sumFin n (fun u => if W u then n else 0) :=
              sumFin_mono _ _ (fun u => by cases W u; simp; simp [countFin_le_n])
          _ = countFin W * n := by
              rw [sumFin_congr _ (fun u => (if W u then 1 else 0) * n) (fun u => by cases W u <;> simp),
                  sumFin_mul_right, sumFin_eq_countFin]
          _ = w * n := by rw [hWcnt]
      have h834 : w * n ≤ 834 * A := by
        have h25A : e ≤ 25 * A := by unfold A; omega
        have h1 : 2500 * (w * n) ≤ 2500 * (834 * A) := by
          have : 3 * (w * n) ≤ 100 * e := by rw [Nat.mul_comm w n, ← Nat.mul_assoc]; exact he_lb
          omega
        omega
      have htails := reg2_hakimi_set_tails D P c W hWU 834 (by omega)
        (Nat.le_trans he_ub h834) (Nat.le_trans hcr_ub h834)
      have hsum5 := badHakSmallPred_sum_le D P c W
      -- Compare exponents: w * qS ≤ (e / 8) / 2 and 1668 * (w * qS) ≤ A!
      have hq_res : w * qS ≤ (e / 8) / 2 := by
        have hmul : 16 * (w * qS) ≤ e := by
          have h1 : 100 * (16 * (w * qS)) ≤ 3 * n * w := by
            have hq : 1_400_000 * qS ≤ n := Nat.mul_div_le n 1_400_000
            have : 1600 * (w * qS) ≤ 3 * n * w := by
              have h1' : 1600 * qS ≤ 3 * n := by omega
              have h2' := Nat.mul_le_mul_left w h1'
              calc 1600 * (w * qS) = w * (1600 * qS) := by ac_rfl
                _ ≤ w * (3 * n) := h2'
                _ = 3 * n * w := by ac_rfl
            omega
          omega
        omega
      have hq_sig : 1668 * (w * qS) ≤ A := by
        have h25A : e ≤ 25 * A := by unfold A; omega
        have hq : 1_400_000 * qS ≤ n := Nat.mul_div_le n 1_400_000
        have h1 : 4_170_000 * qS ≤ 3 * n := by omega
        have h2 : 2500 * (1668 * (w * qS)) ≤ 3 * n * w := by
          have hmul := Nat.mul_le_mul_left w h1
          calc 2500 * (1668 * (w * qS)) = w * (4_170_000 * qS) := by ac_rfl
            _ ≤ w * (3 * n) := hmul
            _ = 3 * n * w := by ac_rfl
        omega
      have hb_res : 2 ^ (w * qS) * sumProd 8 M (fun ω =>
          if 8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e then 1 else 0) ≤ 8 ^ M := by
        have h0 := cancel_pow_ratio 16 11 2 (e / 8) _ (8 ^ M) step_16_11 (by omega) (by omega) (by omega) htails.1
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hq_res)) h0
      have hb_sig : ∀ cnt : Nat, (2 * 834 + 1) ^ A * cnt ≤ 8 ^ M * (2 * 834) ^ A →
          2 ^ (w * qS) * cnt ≤ 8 ^ M := fun cnt hcnt =>
        cancel_succ_pow_to_two_pow (b := 2 * 834) (A := A) (q := w * qS) (by omega) hq_sig hcnt
      have hb1 := hb_sig _ htails.2.1
      have hb2 := hb_sig _ htails.2.2.1
      have hb3 := hb_sig _ htails.2.2.2.1
      have hb4 := hb_sig _ htails.2.2.2.2
      have htot := Nat.mul_le_mul_left (2 ^ (w * qS)) hsum5
      simp only [Nat.mul_add] at htot
      have h5 : 8 ^ M + 8 ^ M + 8 ^ M + 8 ^ M + 8 ^ M = 5 * 8 ^ M := by omega
      exact Nat.le_trans htot (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb_res hb1) hb2) hb3) hb4) (Nat.le_of_eq h5))
  -- Sum over code : Fin w → Fin n, then wIdx : Fin (7*n/100), then c : Fin 3:
  -- Swap sumProd 8 M inside sumFin 3, sumFin (7*n/100), sumProd n w!
  have hswap_all : sumProd 8 M (badHakSmallCount D P) =
      sumFin 3 (fun c =>
        sumFin (7 * n / 100) (fun wIdx =>
          sumProd n (wIdx.val + 1) (fun code =>
            sumProd 8 M (fun ω =>
              if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
                 badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)))) := by
    unfold badHakSmallCount
    rw [sumProd_sumFin]
    apply sumFin_congr; intro c
    rw [sumProd_sumFin]
    apply sumFin_congr; intro wIdx
    rw [sumProd_swap]
  rw [hswap_all]
  -- Bound each `(c, wIdx)` slice strictly: `24 * n^7 * slice < 8^M`.
  -- Since 120 * n^8 < 2^qS, for EVERY w ≥ 1:
  --   24 * n^7 * (5 * n^w) = 120 * n^7 * n^w < 2^(w * qS)!
  have hslice_lt : ∀ (c : Fin 3) (wIdx : Fin (7 * n / 100)),
      24 * n ^ 7 *
        sumProd n (wIdx.val + 1) (fun code =>
          sumProd 8 M (fun ω =>
            if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
               badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)) <
      8 ^ M := by
    intro c wIdx
    let w := wIdx.val + 1
    have hsum_code : 2 ^ (w * qS) *
        sumProd n w (fun code =>
          sumProd 8 M (fun ω =>
            if validSmallW P c w (decodeTuple code) &&
               badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)) ≤
        n ^ w * (5 * 8 ^ M) := by
      rw [← sumProd_mul_left]
      calc sumProd n w (fun code => 2 ^ (w * qS) * sumProd 8 M (fun ω =>
              if validSmallW P c w (decodeTuple code) &&
                 badHakSmallPred D P c (decodeTuple code) ω then 1 else 0))
          ≤ sumProd n w (fun _ => 5 * 8 ^ M) := sumProd_mono _ _ (fun code => hper_code c wIdx code)
        _ = n ^ w * (5 * 8 ^ M) := sumProd_const n w (5 * 8 ^ M)
    have hcoeff_lt : 24 * n ^ 7 * (5 * n ^ w) < 2 ^ (w * qS) := by
      have hw_split : w = 1 + wIdx.val := by omega
      have hnw : n ^ w = n * n ^ wIdx.val := by rw [hw_split, Nat.pow_add, Nat.pow_one]
      have h2w : 2 ^ (w * qS) = 2 ^ qS * (2 ^ qS) ^ wIdx.val := by
        rw [hw_split, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm wIdx.val qS, Nat.pow_mul]
      have hle_rest : n ^ wIdx.val ≤ (2 ^ qS) ^ wIdx.val := Nat.pow_le_pow_left (by omega) wIdx.val
      have hpos_rest : 0 < (2 ^ qS) ^ wIdx.val := Nat.pow_pos (Nat.pow_pos (by omega))
      have h8 : 24 * n ^ 7 * (5 * n) = 120 * n ^ 8 := by
        have : n ^ 7 * n = n ^ 8 := (Nat.pow_succ n 7).symm
        calc 24 * n ^ 7 * (5 * n) = (24 * 5) * (n ^ 7 * n) := by ac_rfl
          _ = 120 * n ^ 8 := by rw [this]
      rw [hnw, h2w]
      calc 24 * n ^ 7 * (5 * (n * n ^ wIdx.val))
          = (24 * n ^ 7 * (5 * n)) * n ^ wIdx.val := by ac_rfl
        _ = (120 * n ^ 8) * n ^ wIdx.val := by rw [h8]
        _ ≤ (120 * n ^ 8) * (2 ^ qS) ^ wIdx.val := Nat.mul_le_mul_left _ hle_rest
        _ < 2 ^ qS * (2 ^ qS) ^ wIdx.val := Nat.mul_lt_mul_of_pos_right hpoly hpos_rest
    have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
    have hmul : 2 ^ (w * qS) * (24 * n ^ 7 * sumProd n w (fun code =>
          sumProd 8 M (fun ω =>
            if validSmallW P c w (decodeTuple code) &&
               badHakSmallPred D P c (decodeTuple code) ω then 1 else 0))) <
        2 ^ (w * qS) * 8 ^ M := by
      calc 2 ^ (w * qS) * (24 * n ^ 7 * _)
          = 24 * n ^ 7 * (2 ^ (w * qS) * _) := by ac_rfl
        _ ≤ 24 * n ^ 7 * (n ^ w * (5 * 8 ^ M)) := Nat.mul_le_mul_left _ hsum_code
        _ = (24 * n ^ 7 * (5 * n ^ w)) * 8 ^ M := by ac_rfl
        _ < 2 ^ (w * qS) * 8 ^ M := Nat.mul_lt_mul_of_pos_right hcoeff_lt h8M_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Sum over wIdx (< 7*n/100) and c (< 3): 3 * (7*n/100) < n!
  have htot : 8 * n ^ 6 * sumFin 3 (fun c => sumFin (7 * n / 100) (fun wIdx =>
        sumProd n (wIdx.val + 1) (fun code => sumProd 8 M (fun ω =>
          if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
             badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)))) * (3 * n) <
      3 * (7 * n / 100) * 8 ^ M + 8 ^ M := by
    have h1 : sumFin 3 (fun c => sumFin (7 * n / 100) (fun wIdx =>
        24 * n ^ 7 * sumProd n (wIdx.val + 1) (fun code => sumProd 8 M (fun ω =>
          if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
             badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)))) ≤
        3 * (7 * n / 100) * 8 ^ M := by
      calc _ ≤ sumFin 3 (fun _ => sumFin (7 * n / 100) (fun _ => 8 ^ M)) :=
            sumFin_mono _ _ (fun c => sumFin_mono _ _ (fun wIdx => Nat.le_of_lt (hslice_lt c wIdx)))
        _ = 3 * (7 * n / 100) * 8 ^ M := by
            rw [sumFin_congr _ (fun _ => (7 * n / 100) * 8 ^ M) (fun _ => sumFin_const _ _),
                sumFin_const, Nat.mul_assoc]
    have hpull : sumFin 3 (fun c => sumFin (7 * n / 100) (fun wIdx =>
        24 * n ^ 7 * sumProd n (wIdx.val + 1) (fun code => sumProd 8 M (fun ω =>
          if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
             badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)))) =
        8 * n ^ 6 * sumFin 3 (fun c => sumFin (7 * n / 100) (fun wIdx =>
          sumProd n (wIdx.val + 1) (fun code => sumProd 8 M (fun ω =>
            if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
               badHakSmallPred D P c (decodeTuple code) ω then 1 else 0)))) * (3 * n) := by
      rw [sumFin_congr _ (fun c => 24 * n ^ 7 * sumFin (7 * n / 100) (fun wIdx =>
            sumProd n (wIdx.val + 1) (fun code => sumProd 8 M (fun ω =>
              if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
                 badHakSmallPred D P c (decodeTuple code) ω then 1 else 0))))
            (fun c => sumFin_mul_left (24 * n ^ 7) _)]
      rw [sumFin_mul_left]
      have h24 : 24 * n ^ 7 = 8 * n ^ 6 * (3 * n) := by
        have : n ^ 7 = n ^ 6 * n := Nat.pow_succ n 6
        have e24 : (24 : Nat) = 8 * 3 := rfl
        rw [this, e24]; ac_rfl
      rw [h24]; ac_rfl
    have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
    omega
  have h3n : 3 * (7 * n / 100) + 1 ≤ 3 * n := by unfold n0_threshold at hn; omega
  have hmul_rhs : 3 * (7 * n / 100) * 8 ^ M + 8 ^ M ≤ 8 ^ M * (3 * n) := by
    have e1 : 3 * (7 * n / 100) * 8 ^ M + 8 ^ M = (3 * (7 * n / 100) + 1) * 8 ^ M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e1, Nat.mul_comm (8 ^ M)]
    exact Nat.mul_le_mul_right _ h3n
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le htot hmul_rhs)

/-- **Bad Event 2 (`badHakLarge`):**
    Large subsets `W ⊆ U_c` (`7n ≤ 100|W|`, `2|W| ≤ |U_c|`) across all 3 clusters. -/
private def decodeBoolVec {n : Nat} (v : Fin n → Fin 2) : Fin n → Bool :=
  fun x => decide ((v x).val = 1)

private def validLargeW {n : Nat} (P : ClusterPartition n) (c : Fin 3) (W : Fin n → Bool) : Bool :=
  decide (c.val < P.r) &&
  decide (7 * n ≤ 100 * countFin W) &&
  decide (2 * countFin W ≤ countFin (partSet P c)) &&
  (List.finRange n).all (fun v => !W v || decide (P.part v = c))

private def badHakLargeCount {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Nat :=
  sumFin 3 (fun c =>
    sumProd 2 n (fun vec =>
      let W := decodeBoolVec vec
      if validLargeW P c W && badHakSmallPred D P c W ω then 1 else 0))

private theorem badHakLarge_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (hn : n0_threshold ≤ n)
    (hcross : crossEdgesG (digonGraph D) P ≤ (P.r - 1) * K_part * n)
    (hlarge : ∀ (c : Fin 3), c.val < P.r → ∀ W : Fin n → Bool,
      (∀ v, W v = true → P.part v = c) → 2 * countFin W ≤ countFin (partSet P c) →
      7 * n ≤ 100 * countFin W →
      K_part * n ≤ edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)) :
    8 * n ^ 6 * sumProd 8 (edgeListG (digonGraph D)).length (badHakLargeCount D P) <
    8 ^ (edgeListG (digonGraph D)).length := by
  let M := (edgeListG (digonGraph D)).length
  -- Swap sumProd 8 M inside sumFin 3 and sumProd 2 n:
  have hswap : sumProd 8 M (badHakLargeCount D P) =
      sumFin 3 (fun c =>
        sumProd 2 n (fun vec =>
          sumProd 8 M (fun ω =>
            if validLargeW P c (decodeBoolVec vec) &&
               badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0))) := by
    unfold badHakLargeCount
    rw [sumProd_sumFin]
    apply sumFin_congr; intro c
    rw [sumProd_swap]
  rw [hswap]
  -- Per-(c, vec) bound: 343^n * cnt ≤ 5 * 8^M * 125^n!
  have hper : ∀ (c : Fin 3) (vec : Fin n → Fin 2),
      343 ^ n * sumProd 8 M (fun ω =>
        if validLargeW P c (decodeBoolVec vec) &&
           badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0) ≤
      5 * 8 ^ M * 125 ^ n := by
    intro c vec
    let W := decodeBoolVec vec
    cases hv : validLargeW P c W
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumProd_const]; simp
    · simp only [Bool.true_and]
      unfold validLargeW at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hv
      obtain ⟨⟨⟨hc, hW7⟩, hWhalf⟩, hWU'⟩ := hv
      have hWU : ∀ v, W v = true → P.part v = c := fun v hv' => by
        rcases hWU' v (List.mem_finRange v) with hF | hEq
        · rw [hv'] at hF; exact Bool.noConfusion hF
        · exact hEq
      have he_lb := hlarge c hc W hWU hWhalf hW7
      let e := edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)
      let A := e / 25 + 1
      have hA_lb : 120 * n ≤ A := by
        unfold K_part at he_lb
        unfold A; omega
      have hcr_le_2e : edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) ≤ 2 * e := by
        have h1 : edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) ≤
            edgesBetweenG (digonGraph D) (partSet P c) (fun v => !partSet P c v) := by
          unfold edgesBetweenG
          apply sumFin_mono; intro u
          cases hw : W u
          · simp
          · simp [partSet, hWU u hw]
        have h2 := part_boundary_le_crossEdgesG (digonGraph D) P c
        have hr3 := P.hr3
        have h3 : (P.r - 1) * K_part * n ≤ 2 * K_part * n := by
          have : P.r - 1 ≤ 2 := by omega
          exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right K_part this)
        unfold K_part at he_lb h3 hcross
        omega
      have he_50 : e ≤ 50 * A := by unfold A; omega
      have hcr_50 : edgesBetweenG (digonGraph D) W (fun v => !partSet P c v) ≤ 50 * A := by unfold A; omega
      have htails := reg2_hakimi_set_tails D P c W hWU 50 (by omega) he_50 hcr_50
      have hsum5 := badHakSmallPred_sum_le D P c W
      -- Reservoir: 2^(e/16) * cnt_res ≤ 8^M, and 343^n ≤ 2^(2*n) * 125^n ≤ 2^(e/16) * 125^n!
      have hb_res : 343 ^ n * sumProd 8 M (fun ω =>
          if 8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e then 1 else 0) ≤
          8 ^ M * 125 ^ n := by
        let cnt := sumProd 8 M (fun ω =>
          if 8 * edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) < e then 1 else 0)
        have h0 : 2 ^ ((e / 8) / 2) * cnt ≤ 8 ^ M :=
          cancel_pow_ratio 16 11 2 (e / 8) cnt (8 ^ M) step_16_11 (by omega) (by omega) (by omega) htails.1
        have h343 : 343 ≤ 2 ^ 2 * 125 := by decide
        have hpow_le : 343 ^ n ≤ 2 ^ (2 * n) * 125 ^ n := by
          calc 343 ^ n ≤ (2 ^ 2 * 125) ^ n := Nat.pow_le_pow_left h343 n
            _ = (2 ^ 2) ^ n * 125 ^ n := Nat.mul_pow _ _ _
            _ = 2 ^ (2 * n) * 125 ^ n := by rw [← Nat.pow_mul]
        have h2n_le : 2 * n ≤ (e / 8) / 2 := by unfold K_part at he_lb; omega
        calc 343 ^ n * cnt ≤ (2 ^ (2 * n) * 125 ^ n) * cnt := Nat.mul_le_mul_right cnt hpow_le
          _ ≤ (2 ^ ((e / 8) / 2) * 125 ^ n) * cnt :=
              Nat.mul_le_mul_right cnt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h2n_le))
          _ = (2 ^ ((e / 8) / 2) * cnt) * 125 ^ n := by ac_rfl
          _ ≤ 8 ^ M * 125 ^ n := Nat.mul_le_mul_right _ h0
      have hb_sig : ∀ cnt : Nat, (2 * 50 + 1) ^ A * cnt ≤ 8 ^ M * (2 * 50) ^ A →
          343 ^ n * cnt ≤ 8 ^ M * 125 ^ n := by
        intro cnt hcnt
        have h120 : 101 ^ (120 * n) * cnt ≤ 8 ^ M * 100 ^ (120 * n) := by
          have h100_le : 100 ^ (A - 120 * n) ≤ 101 ^ (A - 120 * n) := Nat.pow_le_pow_left (by omega) _
          have h101_split : 101 ^ (120 * n) * 101 ^ (A - 120 * n) = 101 ^ A := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hA_lb]
          have h100_split : 100 ^ (120 * n) * 100 ^ (A - 120 * n) = 100 ^ A := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hA_lb]
          have hmul : 101 ^ (120 * n) * cnt * 100 ^ (A - 120 * n) ≤ 8 ^ M * 100 ^ (120 * n) * 100 ^ (A - 120 * n) := by
            calc 101 ^ (120 * n) * cnt * 100 ^ (A - 120 * n)
                ≤ 101 ^ (120 * n) * cnt * 101 ^ (A - 120 * n) := Nat.mul_le_mul_left _ h100_le
              _ = (101 ^ (120 * n) * 101 ^ (A - 120 * n)) * cnt := by ac_rfl
              _ = 101 ^ A * cnt := by rw [h101_split]
              _ ≤ 8 ^ M * 100 ^ A := hcnt
              _ = 8 ^ M * (100 ^ (120 * n) * 100 ^ (A - 120 * n)) := by rw [← h100_split]
              _ = 8 ^ M * 100 ^ (120 * n) * 100 ^ (A - 120 * n) := (Nat.mul_assoc _ _ _).symm
          exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
        have hpow_n := Nat.pow_le_pow_left pow_101_120_ge n
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_n
        have hmul2 : 343 ^ n * cnt * 100 ^ (120 * n) ≤ 8 ^ M * 125 ^ n * 100 ^ (120 * n) := by
          calc 343 ^ n * cnt * 100 ^ (120 * n)
              = (343 ^ n * 100 ^ (120 * n)) * cnt := by ac_rfl
            _ ≤ (125 ^ n * 101 ^ (120 * n)) * cnt := Nat.mul_le_mul_right cnt hpow_n
            _ = 125 ^ n * (101 ^ (120 * n) * cnt) := by ac_rfl
            _ ≤ 125 ^ n * (8 ^ M * 100 ^ (120 * n)) := Nat.mul_le_mul_left _ h120
            _ = 8 ^ M * 125 ^ n * 100 ^ (120 * n) := by ac_rfl
        exact Nat.le_of_mul_le_mul_right hmul2 (Nat.pow_pos (by omega))
      have hb1 := hb_sig _ htails.2.1
      have hb2 := hb_sig _ htails.2.2.1
      have hb3 := hb_sig _ htails.2.2.2.1
      have hb4 := hb_sig _ htails.2.2.2.2
      have htot := Nat.mul_le_mul_left (343 ^ n) hsum5
      simp only [Nat.mul_add] at htot
      have h5 : 8 ^ M * 125 ^ n + 8 ^ M * 125 ^ n + 8 ^ M * 125 ^ n + 8 ^ M * 125 ^ n + 8 ^ M * 125 ^ n =
          5 * 8 ^ M * 125 ^ n := by
        have e5 : (5 : Nat) * 8 ^ M * 125 ^ n = 5 * (8 ^ M * 125 ^ n) := Nat.mul_assoc 5 (8 ^ M) (125 ^ n)
        omega
      exact Nat.le_trans htot (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb_res hb1) hb2) hb3) hb4) (Nat.le_of_eq h5))
  -- Sum over vec : Fin n → Fin 2 (factor 2^n) and c : Fin 3 (factor 3):
  have hsum_all : 343 ^ n * sumFin 3 (fun c => sumProd 2 n (fun vec => sumProd 8 M (fun ω =>
        if validLargeW P c (decodeBoolVec vec) &&
           badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0))) ≤
      15 * 8 ^ M * 250 ^ n := by
    rw [← sumFin_mul_left]
    calc sumFin 3 (fun c => 343 ^ n * sumProd 2 n (fun vec => sumProd 8 M (fun ω =>
            if validLargeW P c (decodeBoolVec vec) &&
               badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0)))
        ≤ sumFin 3 (fun _ => 2 ^ n * (5 * 8 ^ M * 125 ^ n)) := by
          apply sumFin_mono; intro c
          rw [← sumProd_mul_left]
          calc _ ≤ sumProd 2 n (fun _ => 5 * 8 ^ M * 125 ^ n) := sumProd_mono _ _ (hper c)
            _ = 2 ^ n * (5 * 8 ^ M * 125 ^ n) := sumProd_const 2 n _
      _ = 3 * (2 ^ n * (5 * 8 ^ M * 125 ^ n)) := sumFin_const 3 _
      _ = 15 * 8 ^ M * (2 ^ n * 125 ^ n) := by
          have e15 : (15 : Nat) = 3 * 5 := rfl; rw [e15]; ac_rfl
      _ = 15 * 8 ^ M * 250 ^ n := by rw [← Nat.mul_pow]
  have hcancel := cancel_pow_ratio 343 250 3 n _ (15 * 8 ^ M) step_343_250 (by omega) (by omega) (by omega) hsum_all
  have hpoly : 120 * n ^ 6 < 2 ^ (n / 3) :=
    poly_n_lt_two_pow_div n n0_threshold 3 120 6 7 3 29
      (by omega) hn (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
      (by decide) (by decide) (by decide) (by unfold n0_threshold; omega)
  have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
  have hmul : 2 ^ (n / 3) * (8 * n ^ 6 * sumFin 3 (fun c => sumProd 2 n (fun vec => sumProd 8 M (fun ω =>
        if validLargeW P c (decodeBoolVec vec) &&
           badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0)))) <
      2 ^ (n / 3) * 8 ^ M := by
    calc 2 ^ (n / 3) * (8 * n ^ 6 * _)
        = 8 * n ^ 6 * (2 ^ (n / 3) * _) := by ac_rfl
      _ ≤ 8 * n ^ 6 * (15 * 8 ^ M) := Nat.mul_le_mul_left _ hcancel
      _ = (120 * n ^ 6) * 8 ^ M := by
          have e120 : (120 : Nat) = 8 * 15 := rfl; rw [e120]; ac_rfl
      _ < 2 ^ (n / 3) * 8 ^ M := Nat.mul_lt_mul_of_pos_right hpoly h8M_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Bad Event 3 (`badMid`):**
    All 3-partitions `(A, S, B)` with `4 * n ≤ e_D(A, B)` having `e_frozen(A, B) = 0`. -/
private def badMidCount {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Nat :=
  sumProd 3 n (fun p =>
    let A : Fin n → Bool := fun v => decide ((p v).val = 0)
    let B : Fin n → Bool := fun v => decide ((p v).val = 2)
    if decide (4 * n ≤ arcsBetween D A B) && decide (arcsBetween (frozenReg2 D P ω) A B = 0) then 1 else 0)

private theorem badMid_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (hn : n0_threshold ≤ n) :
    8 * n ^ 6 * sumProd 8 (edgeListG (digonGraph D)).length (badMidCount D P) <
    8 ^ (edgeListG (digonGraph D)).length := by
  let M := (edgeListG (digonGraph D)).length
  unfold badMidCount
  rw [sumProd_swap]
  have hper : ∀ p : Fin n → Fin 3,
      4096 ^ n * sumProd 8 M (fun ω =>
        let A : Fin n → Bool := fun v => decide ((p v).val = 0)
        let B : Fin n → Bool := fun v => decide ((p v).val = 2)
        if decide (4 * n ≤ arcsBetween D A B) && decide (arcsBetween (frozenReg2 D P ω) A B = 0) then 1 else 0) ≤
      8 ^ M * 625 ^ n := by
    intro p
    let A : Fin n → Bool := fun v => decide ((p v).val = 0)
    let B : Fin n → Bool := fun v => decide ((p v).val = 2)
    by_cases h4n : 4 * n ≤ arcsBetween D A B
    · have hdisj : ∀ v, ¬ (A v = true ∧ B v = true) := by
        intro v ⟨h1, h2⟩; simp [A, B] at h1 h2; omega
      have hfb := reg2_frozen_cut_bound D P A B hdisj
      have hrew : sumProd 8 M (fun ω =>
          if decide (4 * n ≤ arcsBetween D A B) && decide (arcsBetween (frozenReg2 D P ω) A B = 0) then 1 else 0) =
          sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0) :=
        sumProd_congr _ _ (fun ω => by simp [h4n])
      rw [hrew]
      let e := arcsBetween D A B
      let cnt := sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0)
      have h58 : 5 ^ (e - 4 * n) ≤ 8 ^ (e - 4 * n) := Nat.pow_le_pow_left (by omega) _
      have h8_split : 8 ^ (4 * n) * 8 ^ (e - 4 * n) = 8 ^ e := by
        rw [← Nat.pow_add, Nat.add_sub_of_le h4n]
      have h5_split : 5 ^ (4 * n) * 5 ^ (e - 4 * n) = 5 ^ e := by
        rw [← Nat.pow_add, Nat.add_sub_of_le h4n]
      have h4 : 8 ^ (4 * n) * cnt ≤ 8 ^ M * 5 ^ (4 * n) := by
        have hmul : 8 ^ (4 * n) * cnt * 5 ^ (e - 4 * n) ≤ 8 ^ M * 5 ^ (4 * n) * 5 ^ (e - 4 * n) := by
          calc 8 ^ (4 * n) * cnt * 5 ^ (e - 4 * n)
              ≤ 8 ^ (4 * n) * cnt * 8 ^ (e - 4 * n) := Nat.mul_le_mul_left _ h58
            _ = (8 ^ (4 * n) * 8 ^ (e - 4 * n)) * cnt := by ac_rfl
            _ = 8 ^ e * cnt := by rw [h8_split]
            _ ≤ 8 ^ M * 5 ^ e := hfb
            _ = 8 ^ M * (5 ^ (4 * n) * 5 ^ (e - 4 * n)) := by rw [← h5_split]
            _ = 8 ^ M * 5 ^ (4 * n) * 5 ^ (e - 4 * n) := (Nat.mul_assoc _ _ _).symm
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      have h84 : 8 ^ (4 * n) = 4096 ^ n := by rw [Nat.pow_mul]
      have h54 : 5 ^ (4 * n) = 625 ^ n := by rw [Nat.pow_mul]
      rw [h84, h54] at h4; exact h4
    · have hz : sumProd 8 M (fun ω =>
          if decide (4 * n ≤ arcsBetween D A B) && decide (arcsBetween (frozenReg2 D P ω) A B = 0) then 1 else 0) = 0 := by
        rw [sumProd_congr _ (fun _ => 0) (fun ω => by simp [h4n]), sumProd_const]; simp
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  let midS := sumProd 3 n (fun p => sumProd 8 M (fun ω =>
    let A : Fin n → Bool := fun v => decide ((p v).val = 0)
    let B : Fin n → Bool := fun v => decide ((p v).val = 2)
    if decide (4 * n ≤ arcsBetween D A B) && decide (arcsBetween (frozenReg2 D P ω) A B = 0) then 1 else 0))
  have hsum : 4096 ^ n * midS ≤ 8 ^ M * 1875 ^ n := by
    unfold midS; rw [← sumProd_mul_left]
    calc _ ≤ sumProd 3 n (fun _ => 8 ^ M * 625 ^ n) := sumProd_mono _ _ hper
      _ = 3 ^ n * (8 ^ M * 625 ^ n) := sumProd_const 3 n _
      _ = 8 ^ M * (3 ^ n * 625 ^ n) := by ac_rfl
      _ = 8 ^ M * 1875 ^ n := by rw [← Nat.mul_pow]
  have hcancel : 2 ^ n * midS ≤ 8 ^ M := by
    have h0 := cancel_pow_ratio 4096 1875 1 n midS (8 ^ M) step_4096_1875 (by omega) (by omega) (by omega) hsum
    simpa only [Nat.div_one] using h0
  have hpoly : 8 * n ^ 6 < 2 ^ n := by
    have h0 := poly_n_lt_two_pow_div n n0_threshold 1 8 6 4 2 30
      (by omega) hn (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
      (by decide) (by decide) (by decide) (by unfold n0_threshold; omega)
    simpa only [Nat.div_one] using h0
  have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
  have hmul : 2 ^ n * (8 * n ^ 6 * midS) < 2 ^ n * 8 ^ M := by
    calc 2 ^ n * (8 * n ^ 6 * midS)
        = 8 * n ^ 6 * (2 ^ n * midS) := by ac_rfl
      _ ≤ 8 * n ^ 6 * 8 ^ M := Nat.mul_le_mul_left _ hcancel
      _ < 2 ^ n * 8 ^ M := Nat.mul_lt_mul_of_pos_right hpoly h8M_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Bad Event 4 (`badLow`):**
    All Hard Lemma B coded low balanced cuts (`R_reg2 = 44`, `e_D(A, B) ≥ n / 3`) with `e_frozen(A, B) = 0`. -/
private def badLowPred {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (x0 y0 : Fin n) (cB cA : Fin R_reg2 → Fin (n + 1))
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Bool :=
  let A := symDiff (nonInNbr D y0) (decodePadded cA)
  let B := symDiff (nonOutNbr D x0) (decodePadded cB)
  (List.finRange n).all (fun v => !(A v && B v)) &&
  decide (n / 3 ≤ arcsBetween D A B) &&
  decide (arcsBetween (frozenReg2 D P ω) A B = 0)

private def badLowCount {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Nat :=
  sumFin n (fun x0 =>
    sumFin n (fun y0 =>
      sumProd (n + 1) R_reg2 (fun cB =>
        sumProd (n + 1) R_reg2 (fun cA =>
          if badLowPred D P x0 y0 cB cA ω then 1 else 0))))

private theorem badLow_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (hn : n0_threshold ≤ n) :
    8 * n ^ 6 * sumProd 8 (edgeListG (digonGraph D)).length (badLowCount D P) <
    8 ^ (edgeListG (digonGraph D)).length := by
  let M := (edgeListG (digonGraph D)).length
  have hswap : sumProd 8 M (badLowCount D P) =
      sumFin n (fun x0 =>
        sumFin n (fun y0 =>
          sumProd (n + 1) R_reg2 (fun cB =>
            sumProd (n + 1) R_reg2 (fun cA =>
              sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0))))) := by
    unfold badLowCount
    rw [sumProd_sumFin]; apply sumFin_congr; intro x0
    rw [sumProd_sumFin]; apply sumFin_congr; intro y0
    rw [sumProd_swap]; apply sumProd_congr; intro cB
    rw [sumProd_swap]
  rw [hswap]
  -- Per code: 2^(n / 6) * cnt ≤ 8^M!
  have hper : ∀ (x0 y0 : Fin n) (cB cA : Fin R_reg2 → Fin (n + 1)),
      2 ^ (n / 6) * sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0) ≤ 8 ^ M := by
    intro x0 y0 cB cA
    let A := symDiff (nonInNbr D y0) (decodePadded cA)
    let B := symDiff (nonOutNbr D x0) (decodePadded cB)
    by_cases hvalid : (List.finRange n).all (fun v => !(A v && B v)) = true ∧ n / 3 ≤ arcsBetween D A B
    · have hdisj : ∀ v, ¬ (A v = true ∧ B v = true) := by
        intro v ⟨h1, h2⟩
        have hv := (List.all_eq_true.mp hvalid.1) v (List.mem_finRange v)
        simp [h1, h2] at hv
      have hfb := reg2_frozen_cut_bound D P A B hdisj
      have hrew : sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0) =
          sumProd 8 M (fun ω => if arcsBetween (frozenReg2 D P ω) A B = 0 then 1 else 0) :=
        sumProd_congr _ _ (fun ω => by
          unfold badLowPred; dsimp only
          change (if ((List.finRange n).all (fun v => !(A v && B v)) &&
              decide (n / 3 ≤ arcsBetween D A B) &&
              decide (arcsBetween (frozenReg2 D P ω) A B = 0)) = true then 1 else 0) = _
          rw [hvalid.1]; simp [hvalid.2])
      rw [hrew]
      have h0 := cancel_pow_ratio 8 5 2 (arcsBetween D A B) _ (8 ^ M) step_8_5 (by omega) (by omega) (by omega) hfb
      have hdiv : n / 6 ≤ arcsBetween D A B / 2 := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdiv)) h0
    · have hz : sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0) = 0 := by
        rw [sumProd_congr _ (fun _ => 0) (fun ω => by
          unfold badLowPred; dsimp only
          change (if ((List.finRange n).all (fun v => !(A v && B v)) &&
              decide (n / 3 ≤ arcsBetween D A B) &&
              decide (arcsBetween (frozenReg2 D P ω) A B = 0)) = true then 1 else 0) = 0
          by_cases h1 : (List.finRange n).all (fun v => !(A v && B v)) = true
          · have h2 : ¬ (n / 3 ≤ arcsBetween D A B) := fun h => hvalid ⟨h1, h⟩
            rw [h1]; simp [h2]
          · have h1f : (List.finRange n).all (fun v => !(A v && B v)) = false := by
              cases h : (List.finRange n).all (fun v => !(A v && B v)); rfl; exact False.elim (h1 h)
            rw [h1f]; rfl), sumProd_const]
        simp
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  have hsum : 2 ^ (n / 6) * sumFin n (fun x0 => sumFin n (fun y0 =>
        sumProd (n + 1) R_reg2 (fun cB => sumProd (n + 1) R_reg2 (fun cA =>
          sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0))))) ≤
      n * (n * ((n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M))) := by
    rw [← sumFin_mul_left]
    calc sumFin n (fun x0 => 2 ^ (n / 6) * sumFin n (fun y0 =>
            sumProd (n + 1) R_reg2 (fun cB => sumProd (n + 1) R_reg2 (fun cA =>
              sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0)))))
        ≤ sumFin n (fun _ => n * ((n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M))) := by
          apply sumFin_mono; intro x0
          rw [← sumFin_mul_left]
          calc _ ≤ sumFin n (fun _ => (n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M)) := by
                apply sumFin_mono; intro y0
                rw [← sumProd_mul_left]
                calc _ ≤ sumProd (n + 1) R_reg2 (fun _ => (n + 1) ^ R_reg2 * 8 ^ M) := by
                      apply sumProd_mono; intro cB
                      rw [← sumProd_mul_left]
                      calc _ ≤ sumProd (n + 1) R_reg2 (fun _ => 8 ^ M) := sumProd_mono _ _ (hper x0 y0 cB)
                        _ = (n + 1) ^ R_reg2 * 8 ^ M := sumProd_const _ _ _
                  _ = (n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M) := sumProd_const _ _ _
            _ = n * ((n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M)) := sumFin_const _ _
      _ = n * (n * ((n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M))) := sumFin_const _ _
  have hn1 : n + 1 ≤ 2 * n := by unfold n0_threshold at hn; omega
  have h88 : (n + 1) ^ R_reg2 * (n + 1) ^ R_reg2 ≤ 2 ^ (R_reg2 + R_reg2) * n ^ (R_reg2 + R_reg2) := by
    rw [← Nat.pow_add]
    calc (n + 1) ^ (R_reg2 + R_reg2) ≤ (2 * n) ^ (R_reg2 + R_reg2) := Nat.pow_le_pow_left hn1 _
      _ = 2 ^ (R_reg2 + R_reg2) * n ^ (R_reg2 + R_reg2) := Nat.mul_pow 2 n _
  have hpoly96 : 1 * n ^ (8 + (R_reg2 + R_reg2)) < 2 ^ (n / 7) :=
    poly_n_lt_two_pow_div n n0_threshold 7 1 (8 + (R_reg2 + R_reg2)) 1 4 28
      (by omega) hn (by unfold n0_threshold; omega) (by unfold n0_threshold R_reg2; omega)
      (by decide) (by decide) (by decide) (by unfold n0_threshold R_reg2; omega)
  have h2_91 : 2 ^ (3 + (R_reg2 + R_reg2)) * n ^ (8 + (R_reg2 + R_reg2)) < 2 ^ (n / 6) := by
    have hexp : 3 + (R_reg2 + R_reg2) + n / 7 ≤ n / 6 := by
      unfold n0_threshold at hn; unfold R_reg2; omega
    calc 2 ^ (3 + (R_reg2 + R_reg2)) * n ^ (8 + (R_reg2 + R_reg2))
        = 2 ^ (3 + (R_reg2 + R_reg2)) * (1 * n ^ (8 + (R_reg2 + R_reg2))) := by rw [Nat.one_mul]
      _ < 2 ^ (3 + (R_reg2 + R_reg2)) * 2 ^ (n / 7) := Nat.mul_lt_mul_of_pos_left hpoly96 (Nat.pow_pos (by omega))
      _ = 2 ^ (3 + (R_reg2 + R_reg2) + n / 7) := (Nat.pow_add 2 _ (n / 7)).symm
      _ ≤ 2 ^ (n / 6) := Nat.pow_le_pow_right (by omega) hexp
  have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
  let lowS := sumFin n (fun x0 => sumFin n (fun y0 =>
    sumProd (n + 1) R_reg2 (fun cB => sumProd (n + 1) R_reg2 (fun cA =>
      sumProd 8 M (fun ω => if badLowPred D P x0 y0 cB cA ω then 1 else 0)))))
  have hmul : 2 ^ (n / 6) * (8 * n ^ 6 * lowS) < 2 ^ (n / 6) * 8 ^ M := by
    have hrearr1 : ∀ a b c e : Nat, a * (b * (b * (c * (c * e)))) = (a * b * b * (c * c)) * e :=
      fun _ _ _ _ => by ac_rfl
    have hrearr2 : ∀ a b c d : Nat, a * b * (c * d) = (a * c) * (b * d) :=
      fun _ _ _ _ => by ac_rfl
    calc 2 ^ (n / 6) * (8 * n ^ 6 * lowS)
        = 8 * n ^ 6 * (2 ^ (n / 6) * lowS) := Nat.mul_left_comm _ _ _
      _ ≤ 8 * n ^ 6 * (n * (n * ((n + 1) ^ R_reg2 * ((n + 1) ^ R_reg2 * 8 ^ M)))) :=
          Nat.mul_le_mul_left _ hsum
      _ = (8 * n ^ 6 * n * n * ((n + 1) ^ R_reg2 * (n + 1) ^ R_reg2)) * 8 ^ M :=
          hrearr1 (8 * n ^ 6) n ((n + 1) ^ R_reg2) (8 ^ M)
      _ ≤ (8 * n ^ 6 * n * n * (2 ^ (R_reg2 + R_reg2) * n ^ (R_reg2 + R_reg2))) * 8 ^ M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h88)
      _ = (2 ^ (3 + (R_reg2 + R_reg2)) * n ^ (8 + (R_reg2 + R_reg2))) * 8 ^ M := by
          have hn96 : n ^ 6 * n * n * n ^ (R_reg2 + R_reg2) = n ^ (8 + (R_reg2 + R_reg2)) := by
            have e1 : n ^ 6 * n = n ^ 7 := (Nat.pow_succ n 6).symm
            have e2 : n ^ 7 * n = n ^ 8 := (Nat.pow_succ n 7).symm
            rw [e1, e2, ← Nat.pow_add]
          have hpow3 : ∀ k : Nat, 8 * 2 ^ k = 2 ^ (3 + k) := fun k => by
            have e8 : (8 : Nat) = 2 ^ 3 := rfl
            rw [e8, ← Nat.pow_add]
          have h1 : 8 * n ^ 6 * n * n * (2 ^ (R_reg2 + R_reg2) * n ^ (R_reg2 + R_reg2)) =
              (8 * 2 ^ (R_reg2 + R_reg2)) * (n ^ 6 * n * n * n ^ (R_reg2 + R_reg2)) := by
            rw [Nat.mul_assoc 8 (n ^ 6) n, Nat.mul_assoc 8 (n ^ 6 * n) n]
            exact hrearr2 8 (n ^ 6 * n * n) (2 ^ (R_reg2 + R_reg2)) (n ^ (R_reg2 + R_reg2))
          rw [h1, hpow3 (R_reg2 + R_reg2), hn96]
      _ < 2 ^ (n / 6) * 8 ^ M := Nat.mul_lt_mul_of_pos_right h2_91 h8M_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Bad Event 5 (`badPair`):**
    Pairs `u ≠ v` with `|N_G(u) ∩ N_G(v)| ≥ n / 4` having `≤ 48` frozen disagreements. -/
private def badPairPred {n : Nat} (D : Digraph n) (P : ClusterPartition n) (u v : Fin n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Bool :=
  let G := digonGraph D
  decide (u ≠ v) &&
  decide (n ≤ 4 * countFin (fun w => G.adj u w && G.adj v w)) &&
  decide ((commonNeighborPairs G u v).countP (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤ T_disagree)

private def badPairCount {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Nat :=
  sumFin n (fun u => sumFin n (fun v => if badPairPred D P u v ω then 1 else 0))

private theorem badPair_bound {n : Nat} (D : Digraph n) (P : ClusterPartition n)
    (hn : n0_threshold ≤ n) :
    8 * n ^ 6 * sumProd 8 (edgeListG (digonGraph D)).length (badPairCount D P) <
    8 ^ (edgeListG (digonGraph D)).length := by
  let M := (edgeListG (digonGraph D)).length
  have hswap : sumProd 8 M (badPairCount D P) =
      sumFin n (fun u => sumFin n (fun v =>
        sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0))) := by
    unfold badPairCount
    rw [sumProd_sumFin]; apply sumFin_congr; intro u
    rw [sumProd_sumFin]
  rw [hswap]
  have hper : ∀ u v : Fin n,
      2 ^ (n / 20) * sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0) ≤
      2 ^ T_disagree * 8 ^ M := by
    intro u v
    by_cases hcond : u ≠ v ∧ n ≤ 4 * countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)
    · have hpb := reg2_pair_disagree_bound D P hcond.1
      dsimp only at hpb
      have hrew : sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0) =
          sumProd 8 M (fun ω =>
            if (commonNeighborPairs (digonGraph D) u v).countP
                (fun p => pairFrozenDisagree D P u v p (ω p.1) (ω p.2)) ≤ T_disagree then 1 else 0) :=
        sumProd_congr _ _ (fun ω => by unfold badPairPred; dsimp only; simp [hcond.1, hcond.2])
      rw [hrew]
      have h0 := cancel_pow_ratio 64 55 5
        (countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)) _
        (8 ^ M * 2 ^ T_disagree) step_64_55 (by omega) (by omega) (by omega) hpb
      have hdiv : n / 20 ≤ countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) / 5 := by omega
      calc 2 ^ (n / 20) * _
          ≤ 2 ^ (countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) / 5) * _ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdiv)
        _ ≤ 8 ^ M * 2 ^ T_disagree := h0
        _ = 2 ^ T_disagree * 8 ^ M := Nat.mul_comm _ _
    · have hz : sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0) = 0 := by
        rw [sumProd_congr _ (fun _ => 0) (fun ω => by
          unfold badPairPred; dsimp only
          by_cases huv : u ≠ v
          · have hL : ¬ (n ≤ 4 * countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w)) :=
              fun h => hcond ⟨huv, h⟩
            simp [huv, hL]
          · simp [huv]), sumProd_const]
        simp
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  have hsum : 2 ^ (n / 20) * sumFin n (fun u => sumFin n (fun v =>
        sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0))) ≤
      n * (n * (2 ^ T_disagree * 8 ^ M)) := by
    rw [← sumFin_mul_left]
    calc _ ≤ sumFin n (fun _ => n * (2 ^ T_disagree * 8 ^ M)) := by
          apply sumFin_mono; intro u
          rw [← sumFin_mul_left]
          calc _ ≤ sumFin n (fun _ => 2 ^ T_disagree * 8 ^ M) := sumFin_mono _ _ (hper u)
            _ = n * (2 ^ T_disagree * 8 ^ M) := sumFin_const _ _
      _ = n * (n * (2 ^ T_disagree * 8 ^ M)) := sumFin_const _ _
  have hpoly8 : 1 * n ^ 8 < 2 ^ (n / 21) :=
    poly_n_lt_two_pow_div n n0_threshold 21 1 8 1 6 26
      (by omega) hn (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
      (by decide) (by decide) (by decide) (by unfold n0_threshold; omega)
  have h2_51 : 2 ^ (3 + T_disagree) * n ^ 8 < 2 ^ (n / 20) := by
    have hexp : 3 + T_disagree + n / 21 ≤ n / 20 := by
      unfold n0_threshold at hn; unfold T_disagree; omega
    calc 2 ^ (3 + T_disagree) * n ^ 8
        = 2 ^ (3 + T_disagree) * (1 * n ^ 8) := by rw [Nat.one_mul]
      _ < 2 ^ (3 + T_disagree) * 2 ^ (n / 21) := Nat.mul_lt_mul_of_pos_left hpoly8 (Nat.pow_pos (by omega))
      _ = 2 ^ (3 + T_disagree + n / 21) := (Nat.pow_add 2 (3 + T_disagree) (n / 21)).symm
      _ ≤ 2 ^ (n / 20) := Nat.pow_le_pow_right (by omega) hexp
  have h8M_pos : 0 < 8 ^ M := Nat.pow_pos (by omega)
  have hmul : 2 ^ (n / 20) * (8 * n ^ 6 * sumFin n (fun u => sumFin n (fun v =>
        sumProd 8 M (fun ω => if badPairPred D P u v ω then 1 else 0)))) <
      2 ^ (n / 20) * 8 ^ M := by
    calc 2 ^ (n / 20) * (8 * n ^ 6 * _)
        = 8 * n ^ 6 * (2 ^ (n / 20) * _) := by ac_rfl
      _ ≤ 8 * n ^ 6 * (n * (n * (2 ^ T_disagree * 8 ^ M))) := Nat.mul_le_mul_left _ hsum
      _ = (2 ^ (3 + T_disagree) * n ^ 8) * 8 ^ M := by
          have hn8 : n ^ 6 * n * n = n ^ 8 := by
            rw [← Nat.pow_succ, ← Nat.pow_succ]
          have hpow3 : ∀ k : Nat, 8 * 2 ^ k = 2 ^ (3 + k) := fun k => by
            have e8 : (8 : Nat) = 2 ^ 3 := rfl
            rw [e8, ← Nat.pow_add]
          have h1 : 8 * n ^ 6 * (n * (n * (2 ^ T_disagree * 8 ^ M))) =
              ((8 * 2 ^ T_disagree) * (n ^ 6 * n * n)) * 8 ^ M := by
            have h2 : ∀ a b c d e f : Nat, a * b * (c * (d * (e * f))) = ((a * e) * (b * c * d)) * f :=
              fun _ _ _ _ _ _ => by ac_rfl
            exact h2 8 (n ^ 6) n n (2 ^ T_disagree) (8 ^ M)
          rw [h1, hpow3 T_disagree, hn8]
      _ < 2 ^ (n / 20) * 8 ^ M := Nat.mul_lt_mul_of_pos_right h2_51 h8M_pos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Regime 2 Deterministic Endgame -/

private theorem regime2_endgame {n k : Nat} (hn : n0_threshold ≤ n) (hk : 1 ≤ k)
    (h3k : 3 * k + 1 ≤ n) (hreg2 : 100 * (n - 3 * k) < n)
    (D : Digraph n) (hdeg : HasMinSemiDeg D ((n + k - 1) / 2)) (hdeg2k : HasMinSemiDeg D (2 * k))
    (P : ClusterPartition n) (ω : Fin (edgeListG (digonGraph D)).length → Fin 8)
    (O : Fin 3 → Digraph n) (hO : ∀ i : Fin 3, IsGraphOrientation (O i) (reservoirClusterG D P ω i))
    (hBal : IsBalancedOrientation (completeOrient D P ω O) D)
    (hB3 : badMidCount D P ω = 0) (hB4 : badLowCount D P ω = 0) (hB5 : badPairCount D P ω = 0) :
    IsKStrong (completeOrient D P ω O) k := by
  let T := completeOrient D P ω O
  apply Classical.byContradiction; intro hnot
  obtain ⟨A, S, B, hp, hS, hzero⟩ := exists_separating_cut T hk (by unfold n0_threshold at hn; omega) hnot
  have hTdeg : HasMinSemiDeg T k := fun v => by
    have ho := balanced_outDeg_ge hBal hdeg2k v
    have hi := balanced_inDeg_ge hBal hdeg2k v
    change k ≤ outDeg (completeOrient D P ω O) v ∧ k ≤ inDeg (completeOrient D P ω O) v
    omega
  have hmin3 := min_deg_rules_out_small_1_2 T hk hBal.1.1 hTdeg hp hS hzero
  have hfrozen0 : arcsBetween (frozenReg2 D P ω) A B = 0 := by
    have hle := completeOrient_arcsBetween_ge_frozen D P ω O A B
    change arcsBetween (frozenReg2 D P ω) A B ≤ arcsBetween T A B at hle
    omega
  let a := min (countFin A) (countFin B)
  let h := (n - k + 1) / 2
  rcases Nat.lt_or_ge C_reg2 a with ha_gt13 | ha13
  · rcases Nat.lt_or_ge (arcsBetween D A B) (4 * n) with he_lt4n | he4n
    · have hcut_lb := cut_size_lower_bound D hk (by unfold n0_threshold at hn; omega) hdeg hp hS
      change a * (h + 1) ≤ arcsBetween D A B + a * a at hcut_lb
      have hAB_sum : countFin A + countFin B = n - k + 1 := by
        have htot := isCutPartition_sum hp; omega
      have ha_le_h : a ≤ h := by unfold a h; omega
      have hsub_cut : a * (h + 1 - a) ≤ arcsBetween D A B := by
        have h1 : a * (h + 1) = a * (h + 1 - a) + a * a := by
          have : h + 1 = (h + 1 - a) + a := by omega
          conv => lhs; arg 2; rw [this]
          exact Nat.mul_add a (h + 1 - a) a
        omega
      have hbal : (n - k + 1) / 2 + 1 ≤ a + C_reg2 := by
        rcases Nat.lt_or_ge h (a + C_reg2) with hlt | hle
        · unfold h at hlt; omega
        · exfalso
          have hconc := cut_concavity a C_reg2 h (by unfold C_reg2 at *; omega) hle
          have h4n_le : 4 * n ≤ C_reg2 * (h + 1 - C_reg2) := by
            unfold n0_threshold at hn; unfold C_reg2 h; omega
          omega
      have hn3_le : n / 3 ≤ arcsBetween D A B := by
        have hge_h : h ≤ a * (h + 1 - a) := by
          by_cases hah : a = h
          · rw [hah]
            have h1 : h + 1 - h = 1 := by omega
            rw [h1, Nat.mul_one]; exact Nat.le_refl h
          · have hconc := cut_concavity a 1 h (by unfold C_reg2 at ha_gt13; omega) (by omega)
            have h1h : 1 * (h + 1 - 1) = h := by unfold n0_threshold at hn; unfold h; omega
            omega
        have hn3_h : n / 3 ≤ h := by unfold h; omega
        omega
      obtain ⟨x0, y0, cB, cA, hcB, hcA⟩ :=
        hard_lemma_b_code_exists (C := C_reg2) (Λ := Lambda_reg2) D hk h3k
          (by unfold C_reg2; omega)
          (by unfold n0_threshold at hn; omega)
          (by unfold n0_threshold at hn; unfold C_reg2; omega)
          hdeg hp hbal (by unfold Lambda_reg2; exact he_lt4n)
      have hAeq : symDiff (nonInNbr D y0) (decodePadded (R := R_reg2) cA) = A := funext hcA
      have hBeq : symDiff (nonOutNbr D x0) (decodePadded (R := R_reg2) cB) = B := funext hcB
      have hle1 : sumFin n (fun y => sumProd (n + 1) R_reg2 (fun b => sumProd (n + 1) R_reg2 (fun a' =>
          if badLowPred D P x0 y b a' ω then 1 else 0))) ≤ badLowCount D P ω := by
        unfold badLowCount
        exact sumFin_le_of_elem (fun x => sumFin n (fun y => sumProd (n + 1) R_reg2 (fun b =>
          sumProd (n + 1) R_reg2 (fun a' => if badLowPred D P x y b a' ω then 1 else 0)))) x0
      have hle2 : sumProd (n + 1) R_reg2 (fun b => sumProd (n + 1) R_reg2 (fun a' =>
          if badLowPred D P x0 y0 b a' ω then 1 else 0)) ≤
          sumFin n (fun y => sumProd (n + 1) R_reg2 (fun b => sumProd (n + 1) R_reg2 (fun a' =>
            if badLowPred D P x0 y b a' ω then 1 else 0))) :=
        sumFin_le_of_elem (fun y => sumProd (n + 1) R_reg2 (fun b =>
          sumProd (n + 1) R_reg2 (fun a' => if badLowPred D P x0 y b a' ω then 1 else 0))) y0
      have hle3 : sumProd (n + 1) R_reg2 (fun a' => if badLowPred D P x0 y0 cB a' ω then 1 else 0) ≤
          sumProd (n + 1) R_reg2 (fun b => sumProd (n + 1) R_reg2 (fun a' =>
            if badLowPred D P x0 y0 b a' ω then 1 else 0)) :=
        sumProd_le_of_elem (fun b => sumProd (n + 1) R_reg2 (fun a' =>
          if badLowPred D P x0 y0 b a' ω then 1 else 0)) cB
      have hle4 : (if badLowPred D P x0 y0 cB cA ω then 1 else 0) ≤
          sumProd (n + 1) R_reg2 (fun a' => if badLowPred D P x0 y0 cB a' ω then 1 else 0) :=
        sumProd_le_of_elem (fun a' => if badLowPred D P x0 y0 cB a' ω then 1 else 0) cA
      have hle := Nat.le_trans hle4 (Nat.le_trans hle3 (Nat.le_trans hle2 hle1))
      have hpredT : badLowPred D P x0 y0 cB cA ω = true := by
        unfold badLowPred; dsimp only
        rw [hAeq, hBeq]
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨fun v _ => ?_, hn3_le⟩, hfrozen0⟩
        cases hAv : A v
        · simp
        · have hBf : B v = false := by cases h : B v; rfl; exact False.elim (hp.disjAB v ⟨hAv, h⟩)
          simp [hBf]
      rw [hpredT] at hle; simp at hle; omega
    · let p : Fin n → Fin 3 := fun v =>
        if A v then ⟨0, by omega⟩ else if S v then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hpA : (fun v => decide ((p v).val = 0)) = A := by
        funext v; unfold p
        cases hAv : A v
        · cases hSv : S v <;> simp
        · simp
      have hpB : (fun v => decide ((p v).val = 2)) = B := by
        funext v; unfold p
        rcases hp.cover v with hAv | hSv | hBv
        · have hBf : B v = false := by cases h : B v; rfl; exact False.elim (hp.disjAB v ⟨hAv, h⟩)
          simp [hAv, hBf]
        · have hAf : A v = false := by cases h : A v; rfl; exact False.elim (hp.disjAS v ⟨h, hSv⟩)
          have hBf : B v = false := by cases h : B v; rfl; exact False.elim (hp.disjSB v ⟨hSv, h⟩)
          simp [hAf, hSv, hBf]
        · have hAf : A v = false := by cases h : A v; rfl; exact False.elim (hp.disjAB v ⟨h, hBv⟩)
          have hSf : S v = false := by cases h : S v; rfl; exact False.elim (hp.disjSB v ⟨h, hBv⟩)
          simp [hAf, hSf, hBv]
      have hle := sumProd_le_of_elem (fun q : Fin n → Fin 3 =>
        let A' : Fin n → Bool := fun v => decide ((q v).val = 0)
        let B' : Fin n → Bool := fun v => decide ((q v).val = 2)
        if decide (4 * n ≤ arcsBetween D A' B') && decide (arcsBetween (frozenReg2 D P ω) A' B' = 0) then 1 else 0) p
      change _ ≤ badMidCount D P ω at hle
      dsimp only at hle
      rw [hpA, hpB] at hle
      simp [he4n, hfrozen0] at hle
      omega
  · obtain ⟨u, v, huv, hW_lb, hdis_ub⟩ :=
      small_side_disagreements D T hk hBal hdeg2k hp hS hzero hmin3 ha13
    have hW_n4 : n ≤ 4 * countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w) := by
      unfold C_reg2 at hW_lb; unfold n0_threshold at hn; omega
    have hpair_le : (if badPairPred D P u v ω then 1 else 0) ≤ badPairCount D P ω := by
      have h1 : sumFin n (fun v' => if badPairPred D P u v' ω then 1 else 0) ≤ badPairCount D P ω := by
        unfold badPairCount
        exact sumFin_le_of_elem (fun u' => sumFin n (fun v' => if badPairPred D P u' v' ω then 1 else 0)) u
      have h2 : (if badPairPred D P u v ω then 1 else 0) ≤
          sumFin n (fun v' => if badPairPred D P u v' ω then 1 else 0) :=
        sumFin_le_of_elem (fun v' => if badPairPred D P u v' ω then 1 else 0) v
      exact Nat.le_trans h2 h1
    have hpair_false : badPairPred D P u v ω = false := by
      cases hb : badPairPred D P u v ω
      · rfl
      · rw [hb] at hpair_le; simp at hpair_le; omega
    unfold badPairPred at hpair_false; dsimp only at hpair_false
    simp only [huv, ne_eq, not_false_eq_true, hW_n4, decide_true, Bool.true_and, decide_eq_false_iff_not] at hpair_false
    have hpers := frozen_disagreements_le_complete D P ω O hO (u := u) (v := v)
    change _ ≤ countFin (fun w => (digonGraph D).adj u w && (digonGraph D).adj v w && (T.arc u w != T.arc v w)) at hpers
    unfold C_reg2 at hdis_ub; unfold T_disagree at hpair_false
    omega

/-! ### Complete End-to-End Regime 2 Existence Theorem -/

/-- **Regime 2 Main Theorem:**
    For every `n ≥ 10^9`, `k ≥ 1`, `3 * k + 1 ≤ n`, and `100 * (n - 3 * k) < n`,
    every `n`-vertex digraph `D` with `δ⁰(D) ≥ ⌊(n + k - 1) / 2⌋` admits a `k`-strong orientation! -/
theorem regime2_existence {n k : Nat} (hn : n0_threshold ≤ n) (hk : 1 ≤ k)
    (h3k : 3 * k + 1 ≤ n) (hreg2 : 100 * (n - 3 * k) < n)
    (D : Digraph n) (hdeg : HasMinSemiDeg D ((n + k - 1) / 2)) :
    ∃ T : Digraph n, IsOrientation T D ∧ IsKStrong T k := by
  -- Step 1: Deduce δ⁰(D) ≥ 2k and min digon degree ≥ 0.32 n:
  have hdeg2k : HasMinSemiDeg D (2 * k) := fun v => by
    have hv := hdeg v; exact ⟨by omega, by omega⟩
  have hminG : ∀ v : Fin n, 32 * n ≤ 100 * gDeg (digonGraph D) v := by
    intro v
    have h4k : outDeg D v + inDeg D v ≤ gDeg (digonGraph D) v + n := by
      unfold outDeg inDeg gDeg digonGraph; dsimp only
      have h1 := countFin_disjoint_add
        (fun w => D.arc v w && D.arc w v) (fun w => D.arc v w && !D.arc w v)
        (fun w ⟨a, b⟩ => by simp at a b; rw [a.2] at b; exact Bool.noConfusion b.2)
      have h2 : countFin (fun w => D.arc v w && D.arc w v || D.arc v w && !D.arc w v) =
                countFin (fun w => D.arc v w) :=
        countFin_congr _ _ (fun w => by cases D.arc v w <;> cases D.arc w v <;> rfl)
      have h3 := countFin_disjoint_add
        (fun w => D.arc v w && !D.arc w v) (fun w => D.arc w v)
        (fun w ⟨a, b⟩ => by simp at a b; rw [b] at a; exact Bool.noConfusion a.2)
      have h4 : countFin (fun w => D.arc v w && !D.arc w v || D.arc w v) ≤ n := countFin_le_n _
      omega
    have hv := hdeg2k v
    omega
  -- Step 2: Apply Partition Lemma to G = digonGraph D:
  obtain ⟨P, hinv, _hdeg_in, hcut_all⟩ :=
    partition_lemma (digonGraph D) (by unfold n0_threshold at hn; omega) hminG
  have hcross := hinv.1
  have hsmall : ∀ (c : Fin 3), c.val < P.r → ∀ W : Fin n → Bool,
      (∀ v, W v = true → P.part v = c) → 2 * countFin W ≤ countFin (partSet P c) →
      100 * countFin W < 7 * n →
      3 * n * countFin W ≤ 100 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by
    intro c hc W hWU hWhalf h7
    by_cases hW0 : countFin W = 0
    · rw [hW0]; simp
    · exact (hcut_all c hc W hWU (by omega) hWhalf).1 h7
  have hlarge : ∀ (c : Fin 3), c.val < P.r → ∀ W : Fin n → Bool,
      (∀ v, W v = true → P.part v = c) → 2 * countFin W ≤ countFin (partSet P c) →
      7 * n ≤ 100 * countFin W →
      K_part * n ≤ edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by
    intro c hc W hWU hWhalf h7
    have hW1 : 1 ≤ countFin W := by unfold n0_threshold at hn; omega
    exact (hcut_all c hc W hWU hW1 hWhalf).2 h7
  -- Step 3: Set up Event H targets on the 3 cross-edge pools and vertex parity targets τ:
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let M := (edgeListG (digonGraph D)).length
  let m01 := countFin (poolEdge D P c0 c1)
  let m02 := countFin (poolEdge D P c0 c2)
  let m12 := countFin (poolEdge D P c1 c2)
  let σ := chooseCrossSigns m01 m02 m12
  have hσ := chooseCrossSigns_spec m01 m02 m12
  dsimp only at hσ
  obtain ⟨hσ1, hσ2, hσ3, hp01, hp02, hp12, hz01, hz02, hz12, hSval, hS0, hS1, hS2⟩ := hσ
  let t01 := ((m01 : Int) + σ.1).toNat / 2
  let t02 := ((m02 : Int) + σ.2.1).toNat / 2
  let t12 := ((m12 : Int) + σ.2.2).toNat / 2
  have ht_spec : ∀ (m : Nat) (s : Int), (s = -1 ∨ s = 0 ∨ s = 1) →
      ((m : Int) + s) % 2 = 0 → (m = 0 → s = 0) →
      let t := ((m : Int) + s).toNat / 2
      (t = m / 2 ∨ t = (m + 1) / 2) ∧ 2 * (t : Int) - (m : Int) = s := by
    intro m s hs hp hz
    rcases hs with rfl | rfl | rfl
    · have hm : 1 ≤ m := by
        cases m with
        | zero => have := hz rfl; omega
        | succ _ => omega
      exact ⟨by left; omega, by omega⟩
    · exact ⟨by left; omega, by omega⟩
    · exact ⟨by right; omega, by omega⟩
  have ht01 := ht_spec m01 σ.1 hσ1 hp01 hz01
  have ht02 := ht_spec m02 σ.2.1 hσ2 hp02 hz02
  have ht12 := ht_spec m12 σ.2.2 hσ3 hp12 hz12
  -- Construct vertex targets τ on each cluster using odd_count_parity_cluster:
  let isOdd : Fin n → Bool := fun v => decide (gDeg (digonGraph D) v % 2 = 1)
  have hbd := cluster_boundary_eq_pools D P
  dsimp only at hbd
  have hpar_c : ∀ (c : Fin 3),
      ((countFin (fun v => partSet P c v && isOdd v) : Nat) : Int) % 2 =
      (if clusterNetSum σ c = 0 then 0 else 1) := by
    intro c
    have ho := odd_count_parity_cluster (digonGraph D) (partSet P c)
    have hval := hSval c
    have hc3 : c = c0 ∨ c = c1 ∨ c = c2 := by
      rcases c with ⟨cv, hcv⟩
      have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    unfold isOdd
    rcases hc3 with rfl | rfl | rfl
    · rw [hbd.1] at ho
      have hoZ : ((countFin (fun v => partSet P c0 v && decide (gDeg (digonGraph D) v % 2 = 1)) : Nat) : Int) % 2 =
          ((m01 + m02 : Nat) : Int) % 2 := by
        change (countFin (fun v => partSet P c0 v && decide (gDeg (digonGraph D) v % 2 = 1))) % 2 = (m01 + m02) % 2 at ho
        omega
      rcases hval with h | h | h
      · rw [h] at hS0 ⊢; simp only [show (-1 : Int) ≠ 0 by omega, ite_false]; omega
      · rw [h] at hS0 ⊢; simp only [ite_true]; omega
      · rw [h] at hS0 ⊢; simp only [show (1 : Int) ≠ 0 by omega, ite_false]; omega
    · rw [hbd.2.1] at ho
      have hoZ : ((countFin (fun v => partSet P c1 v && decide (gDeg (digonGraph D) v % 2 = 1)) : Nat) : Int) % 2 =
          ((m01 + m12 : Nat) : Int) % 2 := by
        change (countFin (fun v => partSet P c1 v && decide (gDeg (digonGraph D) v % 2 = 1))) % 2 = (m01 + m12) % 2 at ho
        omega
      rcases hval with h | h | h
      · rw [h] at hS1 ⊢; simp only [show (-1 : Int) ≠ 0 by omega, ite_false]; omega
      · rw [h] at hS1 ⊢; simp only [ite_true]; omega
      · rw [h] at hS1 ⊢; simp only [show (1 : Int) ≠ 0 by omega, ite_false]; omega
    · rw [hbd.2.2] at ho
      have hoZ : ((countFin (fun v => partSet P c2 v && decide (gDeg (digonGraph D) v % 2 = 1)) : Nat) : Int) % 2 =
          ((m02 + m12 : Nat) : Int) % 2 := by
        change (countFin (fun v => partSet P c2 v && decide (gDeg (digonGraph D) v % 2 = 1))) % 2 = (m02 + m12) % 2 at ho
        omega
      rcases hval with h | h | h
      · rw [h] at hS2 ⊢; simp only [show (-1 : Int) ≠ 0 by omega, ite_false]; omega
      · rw [h] at hS2 ⊢; simp only [ite_true]; omega
      · rw [h] at hS2 ⊢; simp only [show (1 : Int) ≠ 0 by omega, ite_false]; omega
  obtain ⟨τ0, hτ0_out, hτ0_ev, hτ0_od, hτ0_sum⟩ :=
    exists_vertex_targets_on_cluster (partSet P c0) isOdd (clusterNetSum σ c0) (hSval c0) (hpar_c c0)
  obtain ⟨τ1, hτ1_out, hτ1_ev, hτ1_od, hτ1_sum⟩ :=
    exists_vertex_targets_on_cluster (partSet P c1) isOdd (clusterNetSum σ c1) (hSval c1) (hpar_c c1)
  obtain ⟨τ2, hτ2_out, hτ2_ev, hτ2_od, hτ2_sum⟩ :=
    exists_vertex_targets_on_cluster (partSet P c2) isOdd (clusterNetSum σ c2) (hSval c2) (hpar_c c2)
  let τ : Fin n → Int := fun v => τ0 v + τ1 v + τ2 v
  have hτ_on : ∀ v : Fin n,
      (P.part v = c0 → τ v = τ0 v) ∧
      (P.part v = c1 → τ v = τ1 v) ∧
      (P.part v = c2 → τ v = τ2 v) := by
    intro v
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 : τ1 v = 0 := hτ1_out v (by simp [partSet, h, c0, c1])
      have h2 : τ2 v = 0 := hτ2_out v (by simp [partSet, h, c0, c2])
      unfold τ; omega
    · have h0 : τ0 v = 0 := hτ0_out v (by simp [partSet, h, c0, c1])
      have h2 : τ2 v = 0 := hτ2_out v (by simp [partSet, h, c1, c2])
      unfold τ; omega
    · have h0 : τ0 v = 0 := hτ0_out v (by simp [partSet, h, c0, c2])
      have h1 : τ1 v = 0 := hτ1_out v (by simp [partSet, h, c1, c2])
      unfold τ; omega
  have hτ_val : ∀ v : Fin n, τ v = -1 ∨ τ v = 0 ∨ τ v = 1 := by
    intro v
    have hc3 : P.part v = c0 ∨ P.part v = c1 ∨ P.part v = c2 := by
      rcases h : P.part v with ⟨cv, hcv⟩
      have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hc3 with h | h | h
    · rw [(hτ_on v).1 h]
      cases hod : isOdd v
      · exact Or.inr (Or.inl (hτ0_ev v (by simp [partSet, h]) hod))
      · rcases hτ0_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht]
    · rw [(hτ_on v).2.1 h]
      cases hod : isOdd v
      · exact Or.inr (Or.inl (hτ1_ev v (by simp [partSet, h]) hod))
      · rcases hτ1_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht]
    · rw [(hτ_on v).2.2 h]
      cases hod : isOdd v
      · exact Or.inr (Or.inl (hτ2_ev v (by simp [partSet, h]) hod))
      · rcases hτ2_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht]
  have hτ_par : ∀ v : Fin n, ((gDeg (digonGraph D) v : Nat) : Int) % 2 = (if τ v = 0 then 0 else 1) := by
    intro v
    have hc3 : P.part v = c0 ∨ P.part v = c1 ∨ P.part v = c2 := by
      rcases h : P.part v with ⟨cv, hcv⟩
      have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hc3 with h | h | h
    · rw [(hτ_on v).1 h]
      cases hod : isOdd v
      · have hev : gDeg (digonGraph D) v % 2 = 0 := by unfold isOdd at hod; simp at hod; omega
        rw [hτ0_ev v (by simp [partSet, h]) hod]; simp; omega
      · have h1 : gDeg (digonGraph D) v % 2 = 1 := by unfold isOdd at hod; simp at hod; exact hod
        rcases hτ0_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht] <;> omega
    · rw [(hτ_on v).2.1 h]
      cases hod : isOdd v
      · have hev : gDeg (digonGraph D) v % 2 = 0 := by unfold isOdd at hod; simp at hod; omega
        rw [hτ1_ev v (by simp [partSet, h]) hod]; simp; omega
      · have h1 : gDeg (digonGraph D) v % 2 = 1 := by unfold isOdd at hod; simp at hod; exact hod
        rcases hτ1_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht] <;> omega
    · rw [(hτ_on v).2.2 h]
      cases hod : isOdd v
      · have hev : gDeg (digonGraph D) v % 2 = 0 := by unfold isOdd at hod; simp at hod; omega
        rw [hτ2_ev v (by simp [partSet, h]) hod]; simp; omega
      · have h1 : gDeg (digonGraph D) v % 2 = 1 := by unfold isOdd at hod; simp at hod; exact hod
        rcases hτ2_od v (by simp [partSet, h]) hod with ht | ht <;> simp [ht] <;> omega
  have hτ_cluster_sum : ∀ c : Fin 3, sumFinInt n (fun v => if partSet P c v then τ v else 0) = clusterNetSum σ c := by
    intro c
    have hc3 : c = c0 ∨ c = c1 ∨ c = c2 := by
      rcases c with ⟨cv, hcv⟩
      have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hc3 with rfl | rfl | rfl
    · rw [sumFinInt_congr _ (fun v => if partSet P c0 v then τ0 v else 0)
            (fun v => by cases h : partSet P c0 v; simp; simp [(hτ_on v).1 (by simp [partSet] at h; exact h)])]
      exact hτ0_sum
    · rw [sumFinInt_congr _ (fun v => if partSet P c1 v then τ1 v else 0)
            (fun v => by cases h : partSet P c1 v; simp; simp [(hτ_on v).2.1 (by simp [partSet] at h; exact h)])]
      exact hτ1_sum
    · rw [sumFinInt_congr _ (fun v => if partSet P c2 v then τ2 v else 0)
            (fun v => by cases h : partSet P c2 v; simp; simp [(hτ_on v).2.2 (by simp [partSet] at h; exact h)])]
      exact hτ2_sum
  -- Step 4: Event H lower bound `8^M ≤ n^6 * #H`:
  let inH : (Fin M → Fin 8) → Bool := fun ω =>
    decide (countFin (fun i => poolEdge D P c0 c1 i && crossFwdBool D P i (ω i)) = t01) &&
    decide (countFin (fun i => poolEdge D P c0 c2 i && crossFwdBool D P i (ω i)) = t02) &&
    decide (countFin (fun i => poolEdge D P c1 c2 i && crossFwdBool D P i (ω i)) = t12)
  have hH_lb : 8 ^ M ≤ n ^ 6 * sumProd 8 M (fun ω => if inH ω then 1 else 0) := by
    have hdisj := pool_counts_disjoint D P
    have hev := eventH_count_lower (crossFwdBool D P) (crossFwdBool_fair D P)
      (poolEdge D P c0 c1) (poolEdge D P c0 c2) (poolEdge D P c1 c2)
      hdisj.1 hdisj.2.1 hdisj.2.2 t01 t02 t12 ht01.1 ht02.1 ht12.1
    have hmp : ∀ a b : Fin 3, a ≠ b → countFin (poolEdge D P a b) + 1 ≤ n ^ 2 := by
      intro a b hab
      have h1 := pool_size_le_crossEdgesG D P a b hab
      have hr3 := P.hr3
      have h2 : (P.r - 1) * K_part * n ≤ 2 * K_part * n := by
        have : P.r - 1 ≤ 2 := by omega
        exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right K_part this)
      have h3 : 6000 * n + 1 ≤ n * n := by
        have h6 : 6001 ≤ n := by unfold n0_threshold at hn; omega
        have hm := Nat.mul_le_mul_right n h6
        unfold n0_threshold at hn; omega
      have hsq : n * n = n ^ 2 := (Nat.pow_two n).symm
      unfold K_part at hcross h2; omega
    have hprod_n6 : (m01 + 1) * (m02 + 1) * (m12 + 1) ≤ n ^ 6 := by
      have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
      have hc02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c0, c2] at this
      have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
      have h1 := hmp c0 c1 hc01
      have h2 := hmp c0 c2 hc02
      have h3 := hmp c1 c2 hc12
      have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have h6 : n ^ 2 * n ^ 2 * n ^ 2 = n ^ 6 := by rw [← Nat.pow_add, ← Nat.pow_add]
      rw [h6] at hm; exact hm
    exact Nat.le_trans hev (Nat.mul_le_mul_right _ hprod_n6)
  -- Step 5: Combine all 5 bad-event bounds and extract good ω ∈ H!
  let totalBad : (Fin M → Fin 8) → Nat := fun ω =>
    badHakSmallCount D P ω + badHakLargeCount D P ω + badMidCount D P ω +
    badLowCount D P ω + badPairCount D P ω
  have hb1 : 8 * n ^ 6 * sumProd 8 M (badHakSmallCount D P) < 8 ^ M := badHakSmall_bound D P hn hsmall
  have hb2 : 8 * n ^ 6 * sumProd 8 M (badHakLargeCount D P) < 8 ^ M := badHakLarge_bound D P hn hcross hlarge
  have hb3 : 8 * n ^ 6 * sumProd 8 M (badMidCount D P) < 8 ^ M := badMid_bound D P hn
  have hb4 : 8 * n ^ 6 * sumProd 8 M (badLowCount D P) < 8 ^ M := badLow_bound D P hn
  have hb5 : 8 * n ^ 6 * sumProd 8 M (badPairCount D P) < 8 ^ M := badPair_bound D P hn
  have hsum_bad_lt : sumProd 8 M (fun ω => if decide (totalBad ω ≠ 0) then 1 else 0) <
      sumProd 8 M (fun ω => if inH ω then 1 else 0) := by
    have hle_tot : sumProd 8 M (fun ω => if decide (totalBad ω ≠ 0) then 1 else 0) ≤ sumProd 8 M totalBad :=
      sumProd_mono _ _ (fun ω => by by_cases h : totalBad ω = 0 <;> simp [h] <;> omega)
    have hsum_eq : sumProd 8 M totalBad =
        sumProd 8 M (badHakSmallCount D P) + sumProd 8 M (badHakLargeCount D P) +
        sumProd 8 M (badMidCount D P) + sumProd 8 M (badLowCount D P) +
        sumProd 8 M (badPairCount D P) := by
      unfold totalBad; rw [sumProd_add, sumProd_add, sumProd_add, sumProd_add]
    have hmul_lt : n ^ 6 * sumProd 8 M totalBad < n ^ 6 * sumProd 8 M (fun ω => if inH ω then 1 else 0) := by
      have h5 : 8 * (n ^ 6 * sumProd 8 M totalBad) < 8 * 8 ^ M := by
        rw [hsum_eq]
        have heq : 8 * (n ^ 6 * (sumProd 8 M (badHakSmallCount D P) + sumProd 8 M (badHakLargeCount D P) +
            sumProd 8 M (badMidCount D P) + sumProd 8 M (badLowCount D P) + sumProd 8 M (badPairCount D P))) =
            8 * n ^ 6 * sumProd 8 M (badHakSmallCount D P) + 8 * n ^ 6 * sumProd 8 M (badHakLargeCount D P) +
            8 * n ^ 6 * sumProd 8 M (badMidCount D P) + 8 * n ^ 6 * sumProd 8 M (badLowCount D P) +
            8 * n ^ 6 * sumProd 8 M (badPairCount D P) := by
          simp only [Nat.mul_add, ← Nat.mul_assoc]
        omega
      have hlt8 : n ^ 6 * sumProd 8 M totalBad < 8 ^ M := Nat.lt_of_mul_lt_mul_left h5
      omega
    have hlt_tot : sumProd 8 M totalBad < sumProd 8 M (fun ω => if inH ω then 1 else 0) :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    omega
  obtain ⟨ω, hωH, hωBad_bool⟩ := exists_good_in_H inH (fun ω => decide (totalBad ω ≠ 0)) hsum_bad_lt
  have hωBad : totalBad ω = 0 := by simp at hωBad_bool; exact hωBad_bool
  -- Unpack totalBad ω = 0 into the 5 individual zero properties!
  have hB1 : badHakSmallCount D P ω = 0 := by unfold totalBad at hωBad; omega
  have hB2 : badHakLargeCount D P ω = 0 := by unfold totalBad at hωBad; omega
  have hB3 : badMidCount D P ω = 0 := by unfold totalBad at hωBad; omega
  have hB4 : badLowCount D P ω = 0 := by unfold totalBad at hωBad; omega
  have hB5 : badPairCount D P ω = 0 := by unfold totalBad at hωBad; omega
  -- Unpack Event H on ω:
  have hH_pools :
      2 * (countFin (fun i => poolEdge D P c0 c1 i && crossFwdBool D P i (ω i)) : Int) - (m01 : Int) = σ.1 ∧
      2 * (countFin (fun i => poolEdge D P c0 c2 i && crossFwdBool D P i (ω i)) : Int) - (m02 : Int) = σ.2.1 ∧
      2 * (countFin (fun i => poolEdge D P c1 c2 i && crossFwdBool D P i (ω i)) : Int) - (m12 : Int) = σ.2.2 := by
    unfold inH at hωH
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hωH
    rw [hωH.1.1, hωH.1.2, hωH.2]
    exact ⟨ht01.2, ht02.2, ht12.2⟩
  -- Step 6: Repair all 3 clusters via `hakimi_cluster_repair`!
  have hrepair_cluster : ∀ c : Fin 3,
      ∃ Oc : Digraph n, IsGraphOrientation Oc (reservoirClusterG D P ω c) ∧
        ∀ v : Fin n, P.part v = c →
          2 * (outDeg Oc v : Int) = (gDeg (reservoirClusterG D P ω c) v : Int) - (frozenDigonImb D P ω v - τ v) := by
    intro c
    let g : Fin n → Int := fun v => if partSet P c v then frozenDigonImb D P ω v - τ v else 0
    have hH2_in : ∀ u v : Fin n, (reservoirClusterG D P ω c).adj u v = true →
        partSet P c u = true ∧ partSet P c v = true := by
      intro u v h; unfold reservoirClusterG at h; dsimp only at h
      simp only [Bool.and_eq_true] at h; exact h.1
    have hg_sum : sumFinInt n g = 0 := by
      unfold g
      have h1 : sumFinInt n (fun v => if partSet P c v then frozenDigonImb D P ω v - τ v else 0) =
          sumFinInt n (fun v => if partSet P c v then delta1Vert D P ω v else 0) +
          sumFinInt n (fun v => if partSet P c v then deltaCrossVert D P ω v else 0) -
          sumFinInt n (fun v => if partSet P c v then τ v else 0) := by
        rw [← sumFinInt_add, ← sumFinInt_sub]
        apply sumFinInt_congr; intro v
        cases partSet P c v
        · simp
        · simp only [ite_true, frozenDigonImb_eq_add]
      rw [h1, sum_delta1_cluster_zero D P c ω,
          sum_deltaCross_cluster_of_eventH D P σ t01 t02 t12 ω hH_pools.1 hH_pools.2.1 hH_pools.2.2 ⟨rfl, rfl, rfl⟩ c,
          hτ_cluster_sum c]
      omega
    have hg_par : ∀ v : Fin n, ((gDeg (reservoirClusterG D P ω c) v : Int) - g v) % 2 = 0 := by
      intro v
      unfold g
      cases hvc : partSet P c v
      · simp only [Bool.false_eq_true, ite_false, Int.sub_zero]
        have hdeg0 : gDeg (reservoirClusterG D P ω c) v = 0 := by
          unfold gDeg; rw [← countFin_false n]; apply countFin_congr; intro w
          unfold reservoirClusterG; dsimp only; simp [hvc]
        rw [hdeg0]; rfl
      · simp only [ite_true]
        have hpc : P.part v = c := by simp [partSet] at hvc; exact hvc
        exact frozen_reservoir_parity D P ω c v hpc (τ v) (hτ_par v) (hτ_val v)
    have hg_cut : ∀ W : Fin n → Bool, (∀ v, W v = true → partSet P c v = true) →
        1 ≤ countFin W → 2 * countFin W ≤ countFin (partSet P c) →
        -(edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) : Int) ≤
          sumFinInt n (fun v => if W v then g v else 0) ∧
        sumFinInt n (fun v => if W v then g v else 0) ≤
          (edgesBetweenG (reservoirClusterG D P ω c) W (fun v => partSet P c v && !W v) : Int) := by
      intro W hWU hW1 hWhalf
      have hWUc : ∀ v, W v = true → P.part v = c := fun v hv => by
        have := hWU v hv; simp [partSet] at this; exact this
      -- If c.val ≥ P.r, then partSet P c is empty, contradicting 1 ≤ |W| ≤ |U_c|/2!
      have hc_lt : c.val < P.r := by
        apply Classical.byContradiction; intro hge
        have hemp : countFin (partSet P c) = 0 := by
          rw [← countFin_false n]; apply countFin_congr; intro v
          unfold partSet; simp only [decide_eq_false_iff_not]
          intro h; have := P.hvalid v; rw [h] at this; omega
        omega
      -- Show badHakSmallPred D P c W ω = false (split on 100 * |W| < 7 * n vs ≥)!
      have hpred_false : badHakSmallPred D P c W ω = false := by
        rcases Nat.lt_or_ge (100 * countFin W) (7 * n) with hlt7 | hge7
        · -- Small W: extract from hB1 = 0 using exists_decodeTuple_of_countFin_le!
          have hw_lt : countFin W - 1 < 7 * n / 100 := by omega
          let wIdx : Fin (7 * n / 100) := ⟨countFin W - 1, hw_lt⟩
          have hw_eq : wIdx.val + 1 = countFin W := by simp [wIdx]; omega
          obtain ⟨code, hcode⟩ := exists_decodeTuple_of_countFin_le W hW1 (by omega : countFin W ≤ wIdx.val + 1)
          have hdec_eq : decodeTuple code = W := funext hcode
          have hle1 : sumFin (7 * n / 100) (fun wI =>
              sumProd n (wI.val + 1) (fun cd =>
                if validSmallW P c (wI.val + 1) (decodeTuple cd) &&
                   badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0)) ≤ badHakSmallCount D P ω := by
            unfold badHakSmallCount; dsimp only
            exact sumFin_le_of_elem (fun c' => sumFin (7 * n / 100) (fun wI =>
              sumProd n (wI.val + 1) (fun cd =>
                if validSmallW P c' (wI.val + 1) (decodeTuple cd) &&
                   badHakSmallPred D P c' (decodeTuple cd) ω then 1 else 0))) c
          have hle2 : sumProd n (wIdx.val + 1) (fun cd =>
              if validSmallW P c (wIdx.val + 1) (decodeTuple cd) &&
                 badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0) ≤
              sumFin (7 * n / 100) (fun wI =>
                sumProd n (wI.val + 1) (fun cd =>
                  if validSmallW P c (wI.val + 1) (decodeTuple cd) &&
                     badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0)) :=
            sumFin_le_of_elem (fun wI => sumProd n (wI.val + 1) (fun cd =>
              if validSmallW P c (wI.val + 1) (decodeTuple cd) &&
                 badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0)) wIdx
          have hle3 : (if validSmallW P c (wIdx.val + 1) (decodeTuple code) &&
                badHakSmallPred D P c (decodeTuple code) ω then 1 else 0) ≤
              sumProd n (wIdx.val + 1) (fun cd =>
                if validSmallW P c (wIdx.val + 1) (decodeTuple cd) &&
                   badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0) :=
            sumProd_le_of_elem (fun cd =>
              if validSmallW P c (wIdx.val + 1) (decodeTuple cd) &&
                 badHakSmallPred D P c (decodeTuple cd) ω then 1 else 0) code
          have hval_true : validSmallW P c (wIdx.val + 1) W = true := by
            unfold validSmallW
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
            refine ⟨⟨⟨⟨hc_lt, hw_eq.symm⟩, by omega⟩, by omega⟩, fun v _ => ?_⟩
            cases hwv : W v
            · exact Or.inl rfl
            · exact Or.inr (hWUc v hwv)
          have hle := Nat.le_trans hle3 (Nat.le_trans hle2 hle1)
          rw [hdec_eq, hval_true, Bool.true_and] at hle
          cases hb : badHakSmallPred D P c W ω
          · rfl
          · rw [hb] at hle; simp at hle; omega
        · -- Large W: extract from hB2 = 0 using vec : Fin n → Fin 2!
          let vec : Fin n → Fin 2 := fun v => if W v then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hdec_eq : decodeBoolVec vec = W := by
            funext v; unfold decodeBoolVec vec; cases W v <;> rfl
          have hle1 : sumProd 2 n (fun vc =>
              if validLargeW P c (decodeBoolVec vc) &&
                 badHakSmallPred D P c (decodeBoolVec vc) ω then 1 else 0) ≤ badHakLargeCount D P ω := by
            unfold badHakLargeCount; dsimp only
            exact sumFin_le_of_elem (fun c' => sumProd 2 n (fun vc =>
              if validLargeW P c' (decodeBoolVec vc) &&
                 badHakSmallPred D P c' (decodeBoolVec vc) ω then 1 else 0)) c
          have hle2 : (if validLargeW P c (decodeBoolVec vec) &&
                badHakSmallPred D P c (decodeBoolVec vec) ω then 1 else 0) ≤
              sumProd 2 n (fun vc =>
                if validLargeW P c (decodeBoolVec vc) &&
                   badHakSmallPred D P c (decodeBoolVec vc) ω then 1 else 0) :=
            sumProd_le_of_elem (fun vc =>
              if validLargeW P c (decodeBoolVec vc) &&
                 badHakSmallPred D P c (decodeBoolVec vc) ω then 1 else 0) vec
          have hval_true : validLargeW P c W = true := by
            unfold validLargeW
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
            refine ⟨⟨⟨hc_lt, hge7⟩, hWhalf⟩, fun v _ => ?_⟩
            cases hwv : W v
            · exact Or.inl rfl
            · exact Or.inr (hWUc v hwv)
          have hle := Nat.le_trans hle2 hle1
          rw [hdec_eq, hval_true, Bool.true_and] at hle
          cases hb : badHakSmallPred D P c W ω
          · rfl
          · rw [hb] at hle; simp at hle; omega
      -- Deduce the 5 inequalities from hpred_false and combine with 200 * |W| ≤ 9 * e!
      unfold badHakSmallPred at hpred_false; dsimp only at hpred_false
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpred_false
      obtain ⟨⟨⟨⟨hres_ok, hd1_up⟩, hd1_dn⟩, hcr_up⟩, hcr_dn⟩ := hpred_false
      have h9e : 200 * countFin W ≤ 9 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by
        rcases Nat.lt_or_ge (100 * countFin W) (7 * n) with hlt7 | hge7
        · have he := hsmall c hc_lt W hWUc hWhalf hlt7
          unfold n0_threshold at hn
          have h200 : 20000 * countFin W ≤ 27 * n * countFin W := by
            have : 20000 ≤ 27 * n := by omega
            exact Nat.mul_le_mul_right _ this
          have h27 : 27 * n * countFin W ≤ 900 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by
            have h9 := Nat.mul_le_mul_left 9 he
            have e27 : (27 : Nat) = 9 * 3 := rfl
            have e900 : (900 : Nat) = 9 * 100 := rfl
            calc 27 * n * countFin W = 9 * (3 * n * countFin W) := by rw [e27]; ac_rfl
              _ ≤ 9 * (100 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v)) := h9
              _ = 900 * edgesBetweenG (digonGraph D) W (fun v => partSet P c v && !W v) := by rw [e900]; ac_rfl
          omega
        · have he := hlarge c hc_lt W hWUc hWhalf hge7
          have hWn : countFin W ≤ n := countFin_le_n W
          unfold K_part at he; omega
      -- Bound |∑_W τ| ≤ |W|:
      have hτ_W : -(countFin W : Int) ≤ sumFinInt n (fun v => if W v then τ v else 0) ∧
          sumFinInt n (fun v => if W v then τ v else 0) ≤ (countFin W : Int) := by
        have haux : ∀ (l : List (Fin n)),
            -(l.countP W : Int) ≤ sumListInt l (fun v => if W v then τ v else 0) ∧
            sumListInt l (fun v => if W v then τ v else 0) ≤ (l.countP W : Int) := by
          intro l; induction l with
          | nil => simp [sumListInt]
          | cons a t ih =>
            simp only [sumListInt, List.countP_cons]
            cases W a
            · simp; omega
            · rcases hτ_val a with h | h | h <;> simp [h] <;> omega
        exact haux (List.finRange n)
      -- Split ∑_W g = ∑_W Δ_1 + ∑_W Δ_cross - ∑_W τ:
      have hg_split : sumFinInt n (fun v => if W v then g v else 0) =
          sumFinInt n (fun v => if W v then delta1Vert D P ω v else 0) +
          sumFinInt n (fun v => if W v then deltaCrossVert D P ω v else 0) -
          sumFinInt n (fun v => if W v then τ v else 0) := by
        rw [← sumFinInt_add, ← sumFinInt_sub]
        apply sumFinInt_congr; intro v
        cases hw : W v
        · simp
        · simp only [g, hWU v hw, ite_true, frozenDigonImb_eq_add]
      rw [hg_split]
      omega
    obtain ⟨Oc, hOc, hOf⟩ := hakimi_cluster_repair (reservoirClusterG D P ω c) (partSet P c)
      hH2_in g (fun v hv => by simp [g, hv]) hg_sum hg_par hg_cut
    exact ⟨Oc, hOc, fun v hv => by have := hOf v; simp [g, partSet, hv] at this; exact this⟩
  obtain ⟨O0, hO0, hrep0⟩ := hrepair_cluster c0
  obtain ⟨O1, hO1, hrep1⟩ := hrepair_cluster c1
  obtain ⟨O2, hO2, hrep2⟩ := hrepair_cluster c2
  let O : Fin 3 → Digraph n := fun i =>
    if i = c0 then O0 else if i = c1 then O1 else O2
  have hO : ∀ i : Fin 3, IsGraphOrientation (O i) (reservoirClusterG D P ω i) := by
    intro i
    have hi3 : i = c0 ∨ i = c1 ∨ i = c2 := by
      rcases i with ⟨iv, hiv⟩
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hi3 with rfl | rfl | rfl
    · simp only [O, ite_true]; exact hO0
    · have hne : c1 ≠ c0 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
      simp only [O, hne, ite_false, ite_true]; exact hO1
    · have hne0 : c2 ≠ c0 := fun h => by have := congrArg Fin.val h; simp [c0, c2] at this
      have hne1 : c2 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
      simp only [O, hne0, hne1, ite_false]; exact hO2
  have hrep : ∀ (i : Fin 3) (v : Fin n), P.part v = i →
      2 * (outDeg (O i) v : Int) = (gDeg (reservoirClusterG D P ω i) v : Int) - (frozenDigonImb D P ω v - τ v) := by
    intro i v hv
    have hi3 : i = c0 ∨ i = c1 ∨ i = c2 := by
      rcases i with ⟨iv, hiv⟩
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hi3 with rfl | rfl | rfl
    · simp [O]; exact hrep0 v hv
    · simp [O, c0, c1]; exact hrep1 v hv
    · simp [O, c0, c1, c2]; exact hrep2 v hv
  -- Assemble T = completeOrient D P ω O and prove it is balanced and k-strong!
  let T := completeOrient D P ω O
  have hBal : IsBalancedOrientation T D := completeOrient_isBalanced D P ω O hO τ hτ_val hrep
  exact ⟨T, hBal.1, regime2_endgame hn hk h3k hreg2 D hdeg hdeg2k P ω O hO hBal hB3 hB4 hB5⟩

end KStrongThresholdCert
