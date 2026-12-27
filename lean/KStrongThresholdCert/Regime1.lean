/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Regime 1 Existence Theorem:
  For n >= 1_000_000_000, k >= 1, and 100 * (n - 3 * k) >= n (equivalently 100 * k <= 33 * n):
  Independent uniform orientation of all digons in Fin M -> Fin 8 (< 4 vs >= 4)
  succeeds with positive probability (total bad count < 8^M), yielding a k-strong orientation.
  Three bad events:
    1. Small side (a <= 8): some vertex has outDeg or inDeg <= k + 6 (2n pairs, rate (500/501)^A)
    2. Middle cuts (e_D(A, B) >= 2n, covering 9 <= a <= h - 8): 3^n * (1/2)^(2n) = (3/4)^n
    3. Low balanced cuts (a > h - 8, e_D(A, B) < 2n): Hard Lemma B (C = 8, Lambda = 2, R = 23),
       at most n^2 * (n + 1)^46 codes, each failing with prob <= 2^(-(n/3 - 8)).
-/
import KStrongThresholdCert.HardLemmaB
import KStrongThresholdCert.EdgeIndex

namespace KStrongThresholdCert

/-- Explicit threshold constant `n0 = 10^9`. -/
def n0_threshold : Nat := 1000000000

/-- Regime 1 cut-size parameter `C_reg1 = 8`. -/
def C_reg1 : Nat := 8

/-- Regime 1 low-cut density parameter `Λ_reg1 = 2`. -/
def Lambda_reg1 : Nat := 2

/-- Regime 1 Hard Lemma B radius `R_reg1 = (8 - 1) + 8 * 2 = 23`. -/
def R_reg1 : Nat := 23

/-- Independent uniform digon orientation from outcome `ω : Fin M → Fin 8` (`< 4` = low→high, `≥ 4` = high→low). -/
def orientReg1 {n : Nat} (D : Digraph n) (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) : Digraph n where
  arc u v :=
    if D.arc u v && !D.arc v u then true
    else if D.arc u v && D.arc v u then
      match findEdgeIdx (digonGraph D) u v with
      | some idx => if u.val < v.val then decide ((ω idx).val < 4) else decide (4 ≤ (ω idx).val)
      | none => false
    else false
  loopless v := by simp [D.loopless v]

theorem orientReg1_isOrientation {n : Nat} (D : Digraph n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) :
    IsOrientation (orientReg1 D ω) D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v ⟨h1, h2⟩
    unfold orientReg1 at h1 h2; dsimp only at h1 h2
    cases huv : D.arc u v <;> cases hvu : D.arc v u <;> simp [huv, hvu] at h1 h2
    have hadj : (digonGraph D).adj u v = true := by simp [digonGraph, huv, hvu]
    obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hadj
    have hidx' : findEdgeIdx (digonGraph D) v u = some idx := by rw [findEdgeIdx_symm]; exact hidx
    rw [hidx] at h1; rw [hidx'] at h2
    have hne : u ≠ v := fun h => by subst h; rw [D.loopless u] at huv; exact Bool.noConfusion huv
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have hnot : ¬ (v.val < u.val) := by omega
      simp [hlt, hnot] at h1 h2; omega
    · have hnot : ¬ (u.val < v.val) := by omega
      simp [hgt, hnot] at h1 h2; omega
  · intro u v h
    unfold orientReg1 at h; dsimp only at h
    cases huv : D.arc u v <;> simp [huv] at h
    rfl
  · intro u v huv hvu
    unfold orientReg1; dsimp only; simp [huv, hvu]
  · intro u v huv hvu
    unfold orientReg1; dsimp only; simp only [huv, hvu, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false, Bool.and_self, ite_true]
    have hadj : (digonGraph D).adj u v = true := by simp [digonGraph, huv, hvu]
    obtain ⟨idx, hidx, _⟩ := findEdgeIdx_some_of_adj (digonGraph D) hadj
    have hidx' : findEdgeIdx (digonGraph D) v u = some idx := by rw [findEdgeIdx_symm]; exact hidx
    rw [hidx, hidx']
    have hne : u ≠ v := fun h => by subst h; rw [D.loopless u] at huv; exact Bool.noConfusion huv
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have hnot : ¬ (v.val < u.val) := by omega
      simp only [hlt, hnot, ite_true, ite_false, decide_eq_true_eq]; omega
    · have hnot : ¬ (u.val < v.val) := by omega
      simp only [hgt, hnot, ite_true, ite_false, decide_eq_true_eq]; omega

/-- Signed imbalance `d_G^-(v) - d_G^+(v)` at vertex `v` in `orientReg1 D ω` as a sum over incident digon indices. -/
def reg1OutDeficitSign {n : Nat} (D : Digraph n) (v : Fin n)
    (i : Fin (edgeListG (digonGraph D)).length) (x : Fin 8) : Int :=
  if (edgeAt (digonGraph D) i).1 = v then
    if x.val < 4 then -1 else 1
  else if (edgeAt (digonGraph D) i).2 = v then
    if x.val < 4 then 1 else -1
  else 0

theorem reg1_outDeg_signed_sum {n : Nat} (D : Digraph n)
    (ω : Fin (edgeListG (digonGraph D)).length → Fin 8) (v : Fin n) :
    let M := (edgeListG (digonGraph D)).length
    let inc : Fin M → Bool := fun i => decide ((edgeAt (digonGraph D) i).1 = v) || decide ((edgeAt (digonGraph D) i).2 = v)
    2 * (digonOutDeg D (orientReg1 D ω) v : Int) +
      sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) =
    (gDeg (digonGraph D) v : Int) := by
  intro M inc
  have hsum_deg := digonDeg_eq_out_add_in (orientReg1_isOrientation D ω) v
  let outEdge : Fin M → Bool := fun i =>
    (decide ((edgeAt (digonGraph D) i).1 = v) && decide ((ω i).val < 4)) ||
    (decide ((edgeAt (digonGraph D) i).2 = v) && decide (4 ≤ (ω i).val))
  let inEdge : Fin M → Bool := fun i =>
    (decide ((edgeAt (digonGraph D) i).1 = v) && decide (4 ≤ (ω i).val)) ||
    (decide ((edgeAt (digonGraph D) i).2 = v) && decide ((ω i).val < 4))
  have hsum_split : sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) =
      (countFin inEdge : Int) - (countFin outEdge : Int) := by
    have h1 : sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) =
        sumFinInt M (fun i => (if inEdge i then (1 : Int) else 0) - (if outEdge i then (1 : Int) else 0)) := by
      apply sumFinInt_congr; intro i
      have hlt := (edgeAt_spec (digonGraph D) i).1
      unfold inc reg1OutDeficitSign inEdge outEdge
      by_cases h1 : (edgeAt (digonGraph D) i).1 = v
      · have h2 : (edgeAt (digonGraph D) i).2 ≠ v := fun h => by rw [h1, h] at hlt; omega
        by_cases hx : (ω i).val < 4
        · have hx' : ¬ (4 ≤ (ω i).val) := by omega
          simp [h1, h2, hx, hx']
        · have hx' : 4 ≤ (ω i).val := by omega
          simp [h1, h2, hx, hx']
      · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
        · by_cases hx : (ω i).val < 4
          · have hx' : ¬ (4 ≤ (ω i).val) := by omega
            simp [h1, h2, hx, hx']
          · have hx' : 4 ≤ (ω i).val := by omega
            simp [h1, h2, hx, hx']
        · simp [h1, h2]
    rw [h1, sumFinInt_sub]
    have hc : ∀ p : Fin M → Bool, sumFinInt M (fun i => if p i then (1 : Int) else 0) = (countFin p : Int) := by
      intro p; rw [← sumFin_eq_countFin p, ← sumFinInt_ofNat]
      apply sumFinInt_congr; intro i; cases p i <;> rfl
    rw [hc, hc]
  have hout_eq : countFin outEdge = digonOutDeg D (orientReg1 D ω) v := by
    rw [← sumFin_eq_countFin]
    have h2 : sumFin M (fun i => if outEdge i then 1 else 0) =
        sumFin M (fun i => if (decide ((edgeAt (digonGraph D) i).1 = v) && (orientReg1 D ω).arc (edgeAt (digonGraph D) i).1 (edgeAt (digonGraph D) i).2) ||
                              (decide ((edgeAt (digonGraph D) i).2 = v) && (orientReg1 D ω).arc (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1)
                           then 1 else 0) := by
      apply sumFin_congr; intro i
      have hsp := edgeAt_spec (digonGraph D) i
      have hD1 : D.arc (edgeAt (digonGraph D) i).1 (edgeAt (digonGraph D) i).2 = true := by simp [digonGraph] at hsp; exact hsp.2.1
      have hD2 : D.arc (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = true := by simp [digonGraph] at hsp; exact hsp.2.2
      have hidx := findEdgeIdx_edgeAt (digonGraph D) i
      have hidx' : findEdgeIdx (digonGraph D) (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = some i := by
        rw [findEdgeIdx_symm]; exact hidx
      have hnot : ¬ ((edgeAt (digonGraph D) i).2.val < (edgeAt (digonGraph D) i).1.val) := by omega
      have ha1 : (orientReg1 D ω).arc (edgeAt (digonGraph D) i).1 (edgeAt (digonGraph D) i).2 = decide ((ω i).val < 4) := by
        unfold orientReg1; dsimp only; simp [hD1, hD2, hidx, hsp.1]
      have ha2 : (orientReg1 D ω).arc (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = decide (4 ≤ (ω i).val) := by
        unfold orientReg1; dsimp only; simp [hD1, hD2, hidx', hnot]
      rw [ha1, ha2]
    rw [h2, sumFin_edgeListG_eq_sumPairs (digonGraph D) (fun a b =>
      if (decide (a = v) && (orientReg1 D ω).arc a b) || (decide (b = v) && (orientReg1 D ω).arc b a) then 1 else 0)]
    have hsplit : sumFin n (fun a => sumFin n (fun b =>
        if decide (a.val < b.val) && (digonGraph D).adj a b then
          (if (decide (a = v) && (orientReg1 D ω).arc a b) || (decide (b = v) && (orientReg1 D ω).arc b a) then 1 else 0)
        else 0)) =
        countFin (fun b => decide (v.val < b.val) && (digonGraph D).adj v b && (orientReg1 D ω).arc v b) +
        countFin (fun a => decide (a.val < v.val) && (digonGraph D).adj v a && (orientReg1 D ω).arc v a) := by
      have hper : ∀ a : Fin n,
          sumFin n (fun b => if decide (a.val < b.val) && (digonGraph D).adj a b then
            (if (decide (a = v) && (orientReg1 D ω).arc a b) || (decide (b = v) && (orientReg1 D ω).arc b a) then 1 else 0)
          else 0) =
          (if a = v then countFin (fun b => decide (v.val < b.val) && (digonGraph D).adj v b && (orientReg1 D ω).arc v b) else 0) +
          (if decide (a.val < v.val) && (digonGraph D).adj v a && (orientReg1 D ω).arc v a then 1 else 0) := by
        intro a
        by_cases hav : a = v
        · subst hav
          simp only [ite_true, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [← sumFin_eq_countFin]
          apply sumFin_congr; intro b
          by_cases hba : b = a
          · subst hba; simp [(digonGraph D).loopless b]
          · cases decide (a.val < b.val) <;> cases (digonGraph D).adj a b <;> cases (orientReg1 D ω).arc a b <;> simp [hba]
        · have hrew : sumFin n (fun b => if decide (a.val < b.val) && (digonGraph D).adj a b then
              (if (decide (a = v) && (orientReg1 D ω).arc a b) || (decide (b = v) && (orientReg1 D ω).arc b a) then 1 else 0)
            else 0) =
            sumFin n (fun b => if b = v then (if decide (a.val < b.val) && (digonGraph D).adj a b && (orientReg1 D ω).arc b a then 1 else 0) else 0) := by
            apply sumFin_congr; intro b
            by_cases hbv : b = v
            · subst hbv; cases decide (a.val < b.val) <;> cases (digonGraph D).adj a b <;> cases (orientReg1 D ω).arc b a <;> simp [hav]
            · simp [hav, hbv]
          rw [hrew, sumFin_single v, (digonGraph D).symm a v]
          simp [hav]
      rw [sumFin_congr _ _ hper, sumFin_add, sumFin_single v, sumFin_eq_countFin]
    rw [hsplit]
    unfold digonOutDeg
    rw [countFin_disjoint_add]
    · apply countFin_congr; intro w
      by_cases hwv : w = v
      · subst hwv; simp [(digonGraph D).loopless w]
      · have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · have h2' : ¬ (v.val < w.val) := by omega
          simp [h1, h2']
        · have h1' : ¬ (w.val < v.val) := by omega
          simp [h1', h2]
    · intro w ⟨a, b⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at a b; omega
  have hin_eq : countFin inEdge = digonInDeg D (orientReg1 D ω) v := by
    have htot : countFin outEdge + countFin inEdge = countFin inc := by
      rw [countFin_disjoint_add]
      · apply countFin_congr; intro i
        have hlt := (edgeAt_spec (digonGraph D) i).1
        unfold outEdge inEdge inc
        by_cases h1 : (edgeAt (digonGraph D) i).1 = v
        · have h2 : (edgeAt (digonGraph D) i).2 ≠ v := fun h => by rw [h1, h] at hlt; omega
          by_cases hx : (ω i).val < 4
          · have hx' : ¬ (4 ≤ (ω i).val) := by omega
            simp [h1, h2, hx, hx']
          · have hx' : 4 ≤ (ω i).val := by omega
            simp [h1, h2, hx, hx']
        · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
          · by_cases hx : (ω i).val < 4
            · have hx' : ¬ (4 ≤ (ω i).val) := by omega
              simp [h1, h2, hx, hx']
            · have hx' : 4 ≤ (ω i).val := by omega
              simp [h1, h2, hx, hx']
          · simp [h1, h2]
      · intro i ⟨a, b⟩
        have hlt := (edgeAt_spec (digonGraph D) i).1
        simp only [outEdge, inEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at a b
        rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · omega
        · rw [a1, b1] at hlt; omega
        · rw [b1, a1] at hlt; omega
        · omega
    have hinc_eq : countFin inc = gDeg (digonGraph D) v := countFin_edges_incident_eq_gDeg (digonGraph D) v
    omega
  omega

/-- Single-vertex Regime 1 out-degree tail. -/
theorem reg1_vertex_outDeg_tail {n k : Nat} (D : Digraph n)
    (hn : n0_threshold ≤ n) (_hk : 1 ≤ k) (hr1 : n ≤ 100 * (n - 3 * k))
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2)) (v : Fin n) :
    let M := (edgeListG (digonGraph D)).length
    2 ^ (n / 125000) *
      sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
    8 ^ M := by
  intro M
  let inc : Fin M → Bool := fun i => decide ((edgeAt (digonGraph D) i).1 = v) || decide ((edgeAt (digonGraph D) i).2 = v)
  have hinc_card : countFin inc = gDeg (digonGraph D) v := countFin_edges_incident_eq_gDeg (digonGraph D) v
  have hinc_le_n : countFin inc ≤ n := by rw [hinc_card]; exact countFin_le _
  let A := (n + 249) / 250
  have hq_le : countFin inc ≤ 250 * A := by unfold A; omega
  have himp : ∀ ω : Fin M → Fin 8,
      outDeg (orientReg1 D ω) v ≤ k + 6 →
      (A : Int) ≤ sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) := by
    intro ω hle
    have h1 := reg1_outDeg_signed_sum D ω v
    change 2 * (digonOutDeg D (orientReg1 D ω) v : Int) +
      sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) =
      (gDeg (digonGraph D) v : Int) at h1
    have h2 := outDeg_decomp_D D v
    have h3 := outDeg_decomp_T (orientReg1_isOrientation D ω) v
    have h4 := (hdeg v).1
    unfold n0_threshold at hn; unfold A
    omega
  have hmono : sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
      sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) then 1 else 0) := by
    apply sumProd_mono; intro ω
    by_cases h : outDeg (orientReg1 D ω) v ≤ k + 6
    · simp only [h, ite_true, himp ω h]; exact Nat.le_refl 1
    · simp only [h, ite_false]; exact Nat.zero_le _
  have hmgf_blk := mgf_signed_block inc (reg1OutDeficitSign D v) 250 A (by omega) hq_le
    (fun i x hi => by
      unfold reg1OutDeficitSign
      by_cases h1 : (edgeAt (digonGraph D) i).1 = v
      · by_cases hx : x.val < 4 <;> simp [h1, hx]
      · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
        · by_cases hx : x.val < 4 <;> simp [h1, h2, hx]
        · simp [inc, h1, h2] at hi)
    (fun i hi => by
      unfold reg1OutDeficitSign
      by_cases h1 : (edgeAt (digonGraph D) i).1 = v
      · have heq : sumFin 8 (fun x => if (if x.val < 4 then (-1 : Int) else 1) = 1 then 251 * 251
            else if (if x.val < 4 then (-1 : Int) else 1) = 0 then 251 * 250 else 250 * 250) =
            4 * (251 * 251 + 250 * 250) := by decide
        have hc : sumFin 8 (fun x =>
            if (if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 1 then 251 * 251
            else if (if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 0 then 251 * 250
            else 250 * 250) =
            sumFin 8 (fun x => if (if x.val < 4 then (-1 : Int) else 1) = 1 then 251 * 251
            else if (if x.val < 4 then (-1 : Int) else 1) = 0 then 251 * 250 else 250 * 250) :=
          sumFin_congr _ _ (fun x => by simp [h1])
        rw [hc, heq]; exact Nat.le_refl _
      · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
        · have heq : sumFin 8 (fun x => if (if x.val < 4 then (1 : Int) else -1) = 1 then 251 * 251
              else if (if x.val < 4 then (1 : Int) else -1) = 0 then 251 * 250 else 250 * 250) =
              4 * (251 * 251 + 250 * 250) := by decide
          have hc : sumFin 8 (fun x =>
              if (if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                  else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 1 then 251 * 251
              else if (if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                  else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 0 then 251 * 250
              else 250 * 250) =
              sumFin 8 (fun x => if (if x.val < 4 then (1 : Int) else -1) = 1 then 251 * 251
              else if (if x.val < 4 then (1 : Int) else -1) = 0 then 251 * 250 else 250 * 250) :=
            sumFin_congr _ _ (fun x => by simp [h1, h2])
          rw [hc, heq]; exact Nat.le_refl _
        · simp [inc, h1, h2] at hi)
  have h501 : (500 + 1) ^ A * sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
      8 ^ M * 500 ^ A :=
    Nat.le_trans (Nat.mul_le_mul_left _ hmono) hmgf_blk
  exact cancel_succ_pow_to_two_pow (b := 500) (A := A) (q := n / 125000) (by omega) (by unfold A; omega) h501

/-- Symmetric single-vertex Regime 1 in-degree tail. -/
theorem reg1_vertex_inDeg_tail {n k : Nat} (D : Digraph n)
    (hn : n0_threshold ≤ n) (_hk : 1 ≤ k) (hr1 : n ≤ 100 * (n - 3 * k))
    (hdeg : HasMinSemiDeg D ((n + k - 1) / 2)) (v : Fin n) :
    let M := (edgeListG (digonGraph D)).length
    2 ^ (n / 125000) *
      sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
    8 ^ M := by
  intro M
  let inc : Fin M → Bool := fun i => decide ((edgeAt (digonGraph D) i).1 = v) || decide ((edgeAt (digonGraph D) i).2 = v)
  let inSign : Fin M → Fin 8 → Int := fun i x => -reg1OutDeficitSign D v i x
  have hinc_card : countFin inc = gDeg (digonGraph D) v := countFin_edges_incident_eq_gDeg (digonGraph D) v
  have hinc_le_n : countFin inc ≤ n := by rw [hinc_card]; exact countFin_le _
  let A := (n + 249) / 250
  have hq_le : countFin inc ≤ 250 * A := by unfold A; omega
  have himp : ∀ ω : Fin M → Fin 8,
      inDeg (orientReg1 D ω) v ≤ k + 6 →
      (A : Int) ≤ sumFinInt M (fun i => if inc i then inSign i (ω i) else 0) := by
    intro ω hle
    have h1 := reg1_outDeg_signed_sum D ω v
    change 2 * (digonOutDeg D (orientReg1 D ω) v : Int) +
      sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) =
      (gDeg (digonGraph D) v : Int) at h1
    have h2 : inDeg D v = gDeg (digonGraph D) v + singleInDeg D v := by
      have := outDeg_decomp_D (revDigraph D) v
      have hG : gDeg (digonGraph (revDigraph D)) v = gDeg (digonGraph D) v := by
        unfold gDeg digonGraph revDigraph; apply countFin_congr; intro w; exact Bool.and_comm _ _
      rw [hG] at this; exact this
    have h3 : inDeg (orientReg1 D ω) v = digonInDeg D (orientReg1 D ω) v + singleInDeg D v := by
      have := outDeg_decomp_T (isOrientation_rev (orientReg1_isOrientation D ω)) v
      have hI : digonOutDeg (revDigraph D) (revDigraph (orientReg1 D ω)) v = digonInDeg D (orientReg1 D ω) v := by
        unfold digonOutDeg digonInDeg digonGraph revDigraph; apply countFin_congr; intro w; simp [Bool.and_comm]
      rw [hI] at this; exact this
    have h4 := (hdeg v).2
    have h5 := digonDeg_eq_out_add_in (orientReg1_isOrientation D ω) v
    have hneg : sumFinInt M (fun i => if inc i then inSign i (ω i) else 0) =
        -sumFinInt M (fun i => if inc i then reg1OutDeficitSign D v i (ω i) else 0) := by
      rw [← sumFinInt_neg]; apply sumFinInt_congr; intro i; unfold inSign; cases inc i <;> simp
    unfold n0_threshold at hn; unfold A
    omega
  have hmono : sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
      sumProd 8 M (fun ω => if (A : Int) ≤ sumFinInt M (fun i => if inc i then inSign i (ω i) else 0) then 1 else 0) := by
    apply sumProd_mono; intro ω
    by_cases h : inDeg (orientReg1 D ω) v ≤ k + 6
    · simp only [h, ite_true, himp ω h]; exact Nat.le_refl 1
    · simp only [h, ite_false]; exact Nat.zero_le _
  have hmgf_blk := mgf_signed_block inc inSign 250 A (by omega) hq_le
    (fun i x hi => by
      unfold inSign reg1OutDeficitSign
      by_cases h1 : (edgeAt (digonGraph D) i).1 = v
      · by_cases hx : x.val < 4 <;> simp [h1, hx]
      · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
        · by_cases hx : x.val < 4 <;> simp [h1, h2, hx]
        · simp [inc, h1, h2] at hi)
    (fun i hi => by
      unfold inSign reg1OutDeficitSign
      by_cases h1 : (edgeAt (digonGraph D) i).1 = v
      · have heq : sumFin 8 (fun x => if -(if x.val < 4 then (-1 : Int) else 1) = 1 then 251 * 251
            else if -(if x.val < 4 then (-1 : Int) else 1) = 0 then 251 * 250 else 250 * 250) =
            4 * (251 * 251 + 250 * 250) := by decide
        have hc : sumFin 8 (fun x =>
            if -(if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 1 then 251 * 251
            else if -(if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 0 then 251 * 250
            else 250 * 250) =
            sumFin 8 (fun x => if -(if x.val < 4 then (-1 : Int) else 1) = 1 then 251 * 251
            else if -(if x.val < 4 then (-1 : Int) else 1) = 0 then 251 * 250 else 250 * 250) :=
          sumFin_congr _ _ (fun x => by simp [h1])
        rw [hc, heq]; exact Nat.le_refl _
      · by_cases h2 : (edgeAt (digonGraph D) i).2 = v
        · have heq : sumFin 8 (fun x => if -(if x.val < 4 then (1 : Int) else -1) = 1 then 251 * 251
              else if -(if x.val < 4 then (1 : Int) else -1) = 0 then 251 * 250 else 250 * 250) =
              4 * (251 * 251 + 250 * 250) := by decide
          have hc : sumFin 8 (fun x =>
              if -(if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                  else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 1 then 251 * 251
              else if -(if (edgeAt (digonGraph D) i).1 = v then (if x.val < 4 then (-1 : Int) else 1)
                  else if (edgeAt (digonGraph D) i).2 = v then (if x.val < 4 then 1 else -1) else 0) = 0 then 251 * 250
              else 250 * 250) =
              sumFin 8 (fun x => if -(if x.val < 4 then (1 : Int) else -1) = 1 then 251 * 251
              else if -(if x.val < 4 then (1 : Int) else -1) = 0 then 251 * 250 else 250 * 250) :=
            sumFin_congr _ _ (fun x => by simp [h1, h2])
          rw [hc, heq]; exact Nat.le_refl _
        · simp [inc, h1, h2] at hi)
  have h501 : (500 + 1) ^ A * sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤
      8 ^ M * 500 ^ A :=
    Nat.le_trans (Nat.mul_le_mul_left _ hmono) hmgf_blk
  exact cancel_succ_pow_to_two_pow (b := 500) (A := A) (q := n / 125000) (by omega) (by unfold A; omega) h501

/-- Fixed-cut failure count in Regime 1. -/
theorem reg1_cut_bound {n : Nat} (D : Digraph n) (A B : Fin n → Bool)
    (hdisj : ∀ v, ¬ (A v = true ∧ B v = true)) :
    let M := (edgeListG (digonGraph D)).length
    2 ^ arcsBetween D A B *
      sumProd 8 M (fun ω => if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0) ≤
    8 ^ M := by
  intro M
  by_cases hsingle : ∃ u v : Fin n, A u = true ∧ B v = true ∧ D.arc u v = true ∧ D.arc v u = false
  · obtain ⟨u, v, hu, hv, huv, hvu⟩ := hsingle
    have hz : sumProd 8 M (fun ω => if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0) = 0 := by
      rw [sumProd_congr _ (fun _ => 0) (fun ω => by
        have hT := (orientReg1_isOrientation D ω).2.2.1 u v huv hvu
        have hnz : arcsBetween (orientReg1 D ω) A B ≠ 0 := fun h0 => by
          have := no_arc_of_arcsBetween_zero h0 hu hv
          rw [hT] at this; exact Bool.noConfusion this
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
      if A (edgeAt (digonGraph D) i).1 && B (edgeAt (digonGraph D) i).2 then decide (4 ≤ x.val) else decide (x.val < 4)
    have hmono : sumProd 8 M (fun ω => if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0) ≤
        sumProd 8 M (fun ω => if (List.finRange M).all (fun i => !active i || bad i (ω i)) then 1 else 0) := by
      apply sumProd_mono; intro ω
      by_cases h0 : arcsBetween (orientReg1 D ω) A B = 0
      · simp only [h0, ite_true]
        have hall : (List.finRange M).all (fun i => !active i || bad i (ω i)) = true := by
          rw [List.all_eq_true]
          intro i _
          cases ha : active i
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            have hsp := edgeAt_spec (digonGraph D) i
            have hD1 : D.arc (edgeAt (digonGraph D) i).1 (edgeAt (digonGraph D) i).2 = true := by simp [digonGraph] at hsp; exact hsp.2.1
            have hD2 : D.arc (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = true := by simp [digonGraph] at hsp; exact hsp.2.2
            have hidx := findEdgeIdx_edgeAt (digonGraph D) i
            have hidx' : findEdgeIdx (digonGraph D) (edgeAt (digonGraph D) i).2 (edgeAt (digonGraph D) i).1 = some i := by
              rw [findEdgeIdx_symm]; exact hidx
            unfold active at ha
            simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
            rcases ha with ⟨hA1, hB2⟩ | ⟨hB1, hA2⟩
            · have hno := no_arc_of_arcsBetween_zero h0 hA1 hB2
              unfold orientReg1 at hno; dsimp only at hno
              simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
                Bool.and_self, ite_true, hidx, hsp.1] at hno
              simp only [bad, hA1, hB2, Bool.and_self, ite_true, decide_eq_true_eq]
              simp only [decide_eq_false_iff_not] at hno; omega
            · have hno := no_arc_of_arcsBetween_zero h0 hA2 hB1
              unfold orientReg1 at hno; dsimp only at hno
              have hnotlt : ¬ ((edgeAt (digonGraph D) i).2.val < (edgeAt (digonGraph D) i).1.val) := by omega
              simp only [hD1, hD2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
                Bool.and_self, ite_true, hidx', hnotlt] at hno
              have hA1F : A (edgeAt (digonGraph D) i).1 = false := by
                cases h : A (edgeAt (digonGraph D) i).1; rfl; exact False.elim (hdisj _ ⟨h, hB1⟩)
              simp only [bad, hA1F, Bool.false_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
              simp only [decide_eq_false_iff_not] at hno; omega
        simp [hall]
      · simp only [h0, ite_false]; exact Nat.zero_le _
    have hfb := frozen_cut_bound active bad 4 (fun i _ => by
      unfold bad; split <;> decide)
    rw [hact_cnt] at hfb
    have h1 := Nat.le_trans (Nat.mul_le_mul_left _ hmono) hfb
    have h8e : 8 ^ arcsBetween D A B = 4 ^ arcsBetween D A B * 2 ^ arcsBetween D A B := by
      rw [← Nat.mul_pow]
    rw [h8e, Nat.mul_assoc] at h1
    rw [Nat.mul_comm (8 ^ M)] at h1
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))

/-- **Regime 1 Existence Theorem (`100 * (n - 3 * k) ≥ n`, `n ≥ 10^9`):** -/
theorem regime1_existence {n k : Nat} (hn : n0_threshold ≤ n) (hk : 1 ≤ k)
    (h3k : 3 * k + 1 ≤ n) (hr1 : n ≤ 100 * (n - 3 * k))
    (D : Digraph n) (hdeg : HasMinSemiDeg D ((n + k - 1) / 2)) :
    ∃ T : Digraph n, IsOrientation T D ∧ IsKStrong T k := by
  let M := (edgeListG (digonGraph D)).length
  let badSmall : (Fin M → Fin 8) → Nat := fun ω =>
    sumFin n (fun v => (if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) +
                       (if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0))
  let badMid : (Fin M → Fin 8) → Nat := fun ω =>
    sumProd 3 n (fun p =>
      let A : Fin n → Bool := fun v => decide ((p v).val = 0)
      let B : Fin n → Bool := fun v => decide ((p v).val = 2)
      if 2 * n ≤ arcsBetween D A B then
        (if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0)
      else 0)
  let badLow : (Fin M → Fin 8) → Nat := fun ω =>
    sumFin n (fun x0 => sumFin n (fun y0 =>
      sumProd (n + 1) R_reg1 (fun cB => sumProd (n + 1) R_reg1 (fun cA =>
        let A := symDiff (nonInNbr D y0) (decodePadded cA)
        let B := symDiff (nonOutNbr D x0) (decodePadded cB)
        if (∀ v, ¬ (A v = true ∧ B v = true)) ∧ n / 3 ≤ arcsBetween D A B + C_reg1 then
          (if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0)
        else 0))))
  -- Bound 1: 4 * sumProd 8 M badSmall < 8^M
  have hbSmall : 4 * sumProd 8 M badSmall < 8 ^ M := by
    have hswap : sumProd 8 M badSmall =
        sumFin n (fun v => sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) +
                           sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0)) := by
      unfold badSmall
      rw [sumProd_sumFin_swap]
      apply sumFin_congr; intro v; exact sumProd_add _ _
    have hmul : 2 ^ (n / 125000) * sumProd 8 M badSmall ≤ 2 * n * 8 ^ M := by
      rw [hswap, ← sumFin_mul_left]
      calc sumFin n (fun v => 2 ^ (n / 125000) *
              (sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) +
               sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0)))
          ≤ sumFin n (fun _ => 2 * 8 ^ M) := by
            apply sumFin_mono; intro v
            rw [Nat.mul_add]
            have h1 := reg1_vertex_outDeg_tail D hn hk hr1 hdeg v
            have h2 := reg1_vertex_inDeg_tail D hn hk hr1 hdeg v
            dsimp only at h1 h2
            change 2 ^ (n / 125000) * sumProd 8 M (fun ω => if outDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤ 8 ^ M at h1
            change 2 ^ (n / 125000) * sumProd 8 M (fun ω => if inDeg (orientReg1 D ω) v ≤ k + 6 then 1 else 0) ≤ 8 ^ M at h2
            omega
        _ = n * (2 * 8 ^ M) := sumFin_const n _
        _ = 2 * n * 8 ^ M := by ac_rfl
    have hpoly : 8 * n ^ 1 < 2 ^ (n / 125000) := by
      apply poly_n_lt_two_pow_div n n0_threshold 125000 8 1 4 19 13 (by omega) hn
        (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
        (by omega) (by omega) (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
    rw [Nat.pow_one] at hpoly
    have hpos : 0 < 8 ^ M := Nat.pow_pos (by omega)
    have hlt : 2 ^ (n / 125000) * (4 * sumProd 8 M badSmall) < 2 ^ (n / 125000) * 8 ^ M := by
      calc 2 ^ (n / 125000) * (4 * sumProd 8 M badSmall)
          = 4 * (2 ^ (n / 125000) * sumProd 8 M badSmall) := Nat.mul_left_comm _ _ _
        _ ≤ 4 * (2 * n * 8 ^ M) := Nat.mul_le_mul_left 4 hmul
        _ = (8 * n) * 8 ^ M := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        _ < 2 ^ (n / 125000) * 8 ^ M := Nat.mul_lt_mul_of_pos_right hpoly hpos
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Bound 2: 4 * sumProd 8 M badMid < 8^M
  have hbMid : 4 * sumProd 8 M badMid < 8 ^ M := by
    have hswap : sumProd 8 M badMid =
        sumProd 3 n (fun p =>
          let A : Fin n → Bool := fun v => decide ((p v).val = 0)
          let B : Fin n → Bool := fun v => decide ((p v).val = 2)
          if 2 * n ≤ arcsBetween D A B then
            sumProd 8 M (fun ω => if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0)
          else 0) := by
      unfold badMid
      rw [sumProd_swap]
      apply sumProd_congr; intro p
      by_cases h2n : 2 * n ≤ arcsBetween D (fun v => decide ((p v).val = 0)) (fun v => decide ((p v).val = 2))
      · simp only [h2n, ite_true]
      · simp only [h2n, ite_false]; rw [sumProd_const]; simp
    have hmul : 4 ^ n * sumProd 8 M badMid ≤ 3 ^ n * 8 ^ M := by
      rw [hswap, ← sumProd_mul_left]
      calc sumProd 3 n (fun p => 4 ^ n * _)
          ≤ sumProd 3 n (fun _ => 8 ^ M) := by
            apply sumProd_mono; intro p
            by_cases h2n : 2 * n ≤ arcsBetween D (fun v => decide ((p v).val = 0)) (fun v => decide ((p v).val = 2))
            · simp only [h2n, ite_true]
              have hdisj : ∀ v : Fin n, ¬ (decide ((p v).val = 0) = true ∧ decide ((p v).val = 2) = true) := by
                intro v ⟨a, b⟩; simp at a b; omega
              have hcb := reg1_cut_bound D _ _ hdisj
              have h4le : 4 ^ n ≤ 2 ^ arcsBetween D (fun v => decide ((p v).val = 0)) (fun v => decide ((p v).val = 2)) := by
                calc 4 ^ n = 2 ^ (2 * n) := by rw [Nat.pow_mul]
                  _ ≤ _ := Nat.pow_le_pow_right (by omega) h2n
              exact Nat.le_trans (Nat.mul_le_mul_right _ h4le) hcb
            · simp only [h2n, ite_false, Nat.mul_zero]; exact Nat.zero_le _
        _ = 3 ^ n * 8 ^ M := sumProd_const 3 n _
    have h34 : 4 * 3 ^ n < 4 ^ n := by
      have h6 : 4 * 3 ^ 6 < 4 ^ 6 := by decide
      have hn6 : 6 ≤ n := by unfold n0_threshold at hn; omega
      have hrem : 3 ^ (n - 6) ≤ 4 ^ (n - 6) := Nat.pow_le_pow_left (by omega) _
      calc 4 * 3 ^ n = (4 * 3 ^ 6) * 3 ^ (n - 6) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hn6]
        _ < 4 ^ 6 * 3 ^ (n - 6) := Nat.mul_lt_mul_of_pos_right h6 (Nat.pow_pos (by omega))
        _ ≤ 4 ^ 6 * 4 ^ (n - 6) := Nat.mul_le_mul_left _ hrem
        _ = 4 ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le hn6]
    have hpos : 0 < 8 ^ M := Nat.pow_pos (by omega)
    have hlt : 4 ^ n * (4 * sumProd 8 M badMid) < 4 ^ n * 8 ^ M := by
      calc 4 ^ n * (4 * sumProd 8 M badMid)
          = 4 * (4 ^ n * sumProd 8 M badMid) := Nat.mul_left_comm _ _ _
        _ ≤ 4 * (3 ^ n * 8 ^ M) := Nat.mul_le_mul_left 4 hmul
        _ = (4 * 3 ^ n) * 8 ^ M := by ac_rfl
        _ < 4 ^ n * 8 ^ M := Nat.mul_lt_mul_of_pos_right h34 hpos
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Bound 3: 4 * sumProd 8 M badLow < 8^M
  have hbLow : 4 * sumProd 8 M badLow < 8 ^ M := by
    let eMin := n / 3 - C_reg1
    have hswap : sumProd 8 M badLow =
        sumFin n (fun x0 => sumFin n (fun y0 =>
          sumProd (n + 1) R_reg1 (fun cB => sumProd (n + 1) R_reg1 (fun cA =>
            let A := symDiff (nonInNbr D y0) (decodePadded cA)
            let B := symDiff (nonOutNbr D x0) (decodePadded cB)
            if (∀ v, ¬ (A v = true ∧ B v = true)) ∧ n / 3 ≤ arcsBetween D A B + C_reg1 then
              sumProd 8 M (fun ω => if arcsBetween (orientReg1 D ω) A B = 0 then 1 else 0)
            else 0)))) := by
      unfold badLow
      rw [sumProd_sumFin_swap]; apply sumFin_congr; intro x0
      rw [sumProd_sumFin_swap]; apply sumFin_congr; intro y0
      rw [sumProd_swap]; apply sumProd_congr; intro cB
      rw [sumProd_swap]; apply sumProd_congr; intro cA
      by_cases hc : (∀ v, ¬ (symDiff (nonInNbr D y0) (decodePadded cA) v = true ∧
                             symDiff (nonOutNbr D x0) (decodePadded cB) v = true)) ∧
                    n / 3 ≤ arcsBetween D (symDiff (nonInNbr D y0) (decodePadded cA))
                                          (symDiff (nonOutNbr D x0) (decodePadded cB)) + C_reg1
      · dsimp only; rw [ite_eq_left hc]
        apply sumProd_congr; intro ω; rw [ite_eq_left hc]
      · dsimp only; rw [ite_eq_right hc]
        rw [sumProd_congr _ (fun _ => 0) (fun ω => ite_eq_right hc), sumProd_const]; simp
    have hmul : 2 ^ eMin * sumProd 8 M badLow ≤ n * n * (n + 1) ^ R_reg1 * (n + 1) ^ R_reg1 * 8 ^ M := by
      rw [hswap, ← sumFin_mul_left]
      calc sumFin n (fun x0 => 2 ^ eMin * _)
          ≤ sumFin n (fun _ => sumFin n (fun _ => sumProd (n + 1) R_reg1 (fun _ => sumProd (n + 1) R_reg1 (fun _ => 8 ^ M)))) := by
            apply sumFin_mono; intro x0
            rw [← sumFin_mul_left]; apply sumFin_mono; intro y0
            rw [← sumProd_mul_left]; apply sumProd_mono; intro cB
            rw [← sumProd_mul_left]; apply sumProd_mono; intro cA
            dsimp only
            let A := symDiff (nonInNbr D y0) (decodePadded cA)
            let B := symDiff (nonOutNbr D x0) (decodePadded cB)
            by_cases hc : (∀ v, ¬ (A v = true ∧ B v = true)) ∧ n / 3 ≤ arcsBetween D A B + C_reg1
            · rw [ite_eq_left hc]
              have hcb := reg1_cut_bound D A B hc.1
              dsimp only at hcb
              have hpow : 2 ^ eMin ≤ 2 ^ arcsBetween D A B :=
                Nat.pow_le_pow_right (by omega) (by unfold eMin; omega)
              exact Nat.le_trans (Nat.mul_le_mul_right _ hpow) hcb
            · rw [ite_eq_right hc, Nat.mul_zero]; exact Nat.zero_le _
        _ = sumFin n (fun _ => sumFin n (fun _ => sumProd (n + 1) R_reg1 (fun _ => (n + 1) ^ R_reg1 * 8 ^ M))) := by
            apply sumFin_congr; intro _; apply sumFin_congr; intro _; apply sumProd_congr; intro _; exact sumProd_const _ _ _
        _ = sumFin n (fun _ => sumFin n (fun _ => (n + 1) ^ R_reg1 * ((n + 1) ^ R_reg1 * 8 ^ M))) := by
            apply sumFin_congr; intro _; apply sumFin_congr; intro _; exact sumProd_const _ _ _
        _ = sumFin n (fun _ => n * ((n + 1) ^ R_reg1 * ((n + 1) ^ R_reg1 * 8 ^ M))) := by
            apply sumFin_congr; intro _; exact sumFin_const _ _
        _ = n * (n * ((n + 1) ^ R_reg1 * ((n + 1) ^ R_reg1 * 8 ^ M))) := sumFin_const _ _
        _ = n * n * (n + 1) ^ R_reg1 * (n + 1) ^ R_reg1 * 8 ^ M := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hn1_le : (n + 1) ^ R_reg1 ≤ 2 ^ R_reg1 * n ^ R_reg1 := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by unfold n0_threshold at hn; omega) R_reg1
    have hpoly : 2 ^ 56 * n ^ 48 < 2 ^ (n / 3) := by
      have hB : 2 ^ 56 < 2 ^ 57 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hac : 2 * 100000 < 2 ^ 18 := by show 200000 < 262144; omega
      have haq : n0_threshold / 100000 < 2 ^ 14 := by show 10000 < 16384; omega
      have h1 := poly_n_lt_two_pow_div n n0_threshold 100000 (2 ^ 56) 48 57 18 14 (by omega) hn
        (by unfold n0_threshold; omega) (by unfold n0_threshold; omega)
        hB hac haq (by unfold n0_threshold; omega)
      have h2 : 2 ^ (n / 100000) ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.lt_of_lt_of_le h1 h2
    have hpos : 0 < 8 ^ M := Nat.pow_pos (by omega)
    have hlt : 2 ^ (n / 3) * (4 * sumProd 8 M badLow) < 2 ^ (n / 3) * 8 ^ M := by
      have he_eq : n / 3 = eMin + C_reg1 := by unfold eMin C_reg1 n0_threshold at *; omega
      calc 2 ^ (n / 3) * (4 * sumProd 8 M badLow)
          = (4 * 2 ^ C_reg1) * (2 ^ eMin * sumProd 8 M badLow) := by
            rw [he_eq, Nat.pow_add]; ac_rfl
        _ ≤ (4 * 2 ^ C_reg1) * (n * n * (n + 1) ^ R_reg1 * (n + 1) ^ R_reg1 * 8 ^ M) :=
            Nat.mul_le_mul_left _ hmul
        _ ≤ (4 * 2 ^ C_reg1) * (n * n * (2 ^ R_reg1 * n ^ R_reg1) * (2 ^ R_reg1 * n ^ R_reg1) * 8 ^ M) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hn1_le) hn1_le
        _ = (2 ^ 56 * n ^ 48) * 8 ^ M := by
            have h56 : 4 * 2 ^ C_reg1 * 2 ^ R_reg1 * 2 ^ R_reg1 = 2 ^ 56 := by
              unfold C_reg1 R_reg1
              calc 4 * 2 ^ 8 * 2 ^ 23 * 2 ^ 23 = 2 ^ 2 * 2 ^ 8 * 2 ^ 23 * 2 ^ 23 := rfl
                _ = 2 ^ (2 + 8 + 23 + 23) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
                _ = 2 ^ 56 := rfl
            have h48 : n * n * n ^ R_reg1 * n ^ R_reg1 = n ^ 48 := by
              unfold R_reg1
              calc n * n * n ^ 23 * n ^ 23 = n ^ 2 * n ^ 23 * n ^ 23 := by rw [Nat.pow_two]
                _ = n ^ (2 + 23 + 23) := by rw [Nat.pow_add, Nat.pow_add]
                _ = n ^ 48 := rfl
            calc (4 * 2 ^ C_reg1) * (n * n * (2 ^ R_reg1 * n ^ R_reg1) * (2 ^ R_reg1 * n ^ R_reg1) * 8 ^ M)
                = (4 * 2 ^ C_reg1 * 2 ^ R_reg1 * 2 ^ R_reg1) * (n * n * n ^ R_reg1 * n ^ R_reg1) * 8 ^ M := by ac_rfl
              _ = (2 ^ 56 * n ^ 48) * 8 ^ M := by rw [h56, h48]
        _ < 2 ^ (n / 3) * 8 ^ M := Nat.mul_lt_mul_of_pos_right hpoly hpos
    exact Nat.lt_of_mul_lt_mul_left hlt
  -- Combine all 3 bad events: sumProd 8 M (badSmall + badMid + badLow) < 8^M!
  have htot : sumProd 8 M (fun ω => badSmall ω + badMid ω + badLow ω) < 8 ^ M := by
    rw [sumProd_add, sumProd_add]
    omega
  obtain ⟨ω, hω0⟩ := exists_zero_of_sumProd_lt _ htot
  have hS0 : badSmall ω = 0 := by omega
  have hM0 : badMid ω = 0 := by omega
  have hL0 : badLow ω = 0 := by omega
  let T := orientReg1 D ω
  refine ⟨T, orientReg1_isOrientation D ω, ?_⟩
  apply Classical.byContradiction
  intro hnot
  obtain ⟨A, S, B, hp, hS_card, hzero⟩ := exists_separating_cut T hk (by omega) hnot
  let a := min (countFin A) (countFin B)
  let h := (n - k + 1) / 2
  by_cases ha8 : a ≤ C_reg1
  · rcases Nat.le_total (countFin A) (countFin B) with hAB | hBA
    · have haA : countFin A ≤ 8 := by unfold a C_reg1 at *; omega
      obtain ⟨u, huA⟩ := exists_mem_of_countFin_pos A hp.nonemptyA
      have hcut := outDeg_le_cut_parts T hp huA
      have hB0 : countFin (fun v => B v && T.arc u v) = 0 := by
        rw [← countFin_false n]; apply countFin_congr; intro v
        cases hv : B v
        · simp
        · simp [no_arc_of_arcsBetween_zero hzero huA hv]
      have hout : outDeg T u ≤ k + 6 := by omega
      have hle := sumFin_le_of_elem (fun v => (if outDeg T v ≤ k + 6 then 1 else 0) +
                                               (if inDeg T v ≤ k + 6 then 1 else 0)) u
      change _ ≤ badSmall ω at hle
      simp [hout] at hle; omega
    · have haB : countFin B ≤ 8 := by unfold a C_reg1 at *; omega
      obtain ⟨v, hvB⟩ := exists_mem_of_countFin_pos B hp.nonemptyB
      have hcut := outDeg_le_cut_parts (revDigraph T) (isCutPartition_rev hp) hvB
      have hA0 : countFin (fun u => A u && (revDigraph T).arc v u) = 0 := by
        rw [← countFin_false n]; apply countFin_congr; intro u
        cases hu : A u
        · simp
        · simp [revDigraph, no_arc_of_arcsBetween_zero hzero hu hvB]
      have hin : inDeg T v ≤ k + 6 := by
        change outDeg (revDigraph T) v ≤ k + 6; omega
      have hle := sumFin_le_of_elem (fun u => (if outDeg T u ≤ k + 6 then 1 else 0) +
                                               (if inDeg T u ≤ k + 6 then 1 else 0)) v
      change _ ≤ badSmall ω at hle
      simp [hin] at hle; omega
  · by_cases hmid : 2 * n ≤ arcsBetween D A B
    · let p : Fin n → Fin 3 := fun v =>
        if A v then ⟨0, by omega⟩ else if S v then ⟨1, by omega⟩ else ⟨2, by omega⟩
      have hA_eq : (fun v => decide ((p v).val = 0)) = A := by
        funext v; unfold p
        cases hAv : A v
        · cases hSv : S v <;> simp
        · simp
      have hB_eq : (fun v => decide ((p v).val = 2)) = B := by
        funext v; unfold p
        cases hAv : A v
        · cases hSv : S v
          · rcases hp.cover v with h1 | h2 | h3
            · rw [h1] at hAv; exact Bool.noConfusion hAv
            · rw [h2] at hSv; exact Bool.noConfusion hSv
            · simp [h3]
          · have hBv : B v = false := by cases h : B v; rfl; exact False.elim (hp.disjSB v ⟨hSv, h⟩)
            simp [hBv]
        · have hBv : B v = false := by cases h : B v; rfl; exact False.elim (hp.disjAB v ⟨hAv, h⟩)
          simp [hBv]
      have hge1 : 1 ≤ badMid ω := by
        have h1 := sumProd_le_of_elem (fun q : Fin n → Fin 3 =>
          let A' : Fin n → Bool := fun v => decide ((q v).val = 0)
          let B' : Fin n → Bool := fun v => decide ((q v).val = 2)
          if 2 * n ≤ arcsBetween D A' B' then (if arcsBetween T A' B' = 0 then 1 else 0) else 0) p
        dsimp only at h1
        rw [hA_eq, hB_eq] at h1
        simp only [hmid, hzero, ite_true] at h1
        exact h1
      omega
    · have hbal : h + 1 ≤ a + C_reg1 := by
        rcases Nat.lt_or_ge h (a + C_reg1) with hlt | hle
        · omega
        · exfalso
          have hconc := cut_concavity a C_reg1 h (by unfold C_reg1 at *; omega) hle
          have hcut := cut_size_lower_bound D hk (by omega) hdeg hp hS_card
          change a * (h + 1) ≤ arcsBetween D A B + a * a at hcut
          have hsub_cut : a * (h + 1 - a) ≤ arcsBetween D A B := by
            have ha_le_h : a ≤ h := by omega
            have h1 : a * (h + 1) = a * (h + 1 - a) + a * a := by
              have : h + 1 = (h + 1 - a) + a := by omega
              conv => lhs; arg 2; rw [this]
              exact Nat.mul_add a (h + 1 - a) a
            omega
          have h8_big : 2 * n ≤ C_reg1 * (h + 1 - C_reg1) := by
            unfold C_reg1 h n0_threshold at *; omega
          omega
      have hlow : arcsBetween D A B < Lambda_reg1 * n := by unfold Lambda_reg1; omega
      obtain ⟨x0, y0, cB, cA, hcB, hcA⟩ := hard_lemma_b_code_exists D hk h3k (by unfold C_reg1; omega)
        (by unfold n0_threshold at hn; omega) (by unfold C_reg1 n0_threshold at *; omega) hdeg hp hbal hlow
      have hB_eq : symDiff (nonOutNbr D x0) (decodePadded (R := R_reg1) cB) = B := funext hcB
      have hA_eq : symDiff (nonInNbr D y0) (decodePadded (R := R_reg1) cA) = A := funext hcA
      have he_ge : n / 3 ≤ arcsBetween D A B + C_reg1 := by
        have hgea := cut_size_ge_a D hk (by omega) hdeg hp hS_card
        have : n / 3 ≤ h := by unfold h; omega
        omega
      let fLow : Fin n → Fin n → (Fin R_reg1 → Fin (n + 1)) → (Fin R_reg1 → Fin (n + 1)) → Nat :=
        fun x y cB' cA' =>
          let A' := symDiff (nonInNbr D y) (decodePadded cA')
          let B' := symDiff (nonOutNbr D x) (decodePadded cB')
          if (∀ v, ¬ (A' v = true ∧ B' v = true)) ∧ n / 3 ≤ arcsBetween D A' B' + C_reg1 then
            (if arcsBetween T A' B' = 0 then 1 else 0)
          else 0
      have h1 := sumFin_le_of_elem (fun x => sumFin n (fun y =>
        sumProd (n + 1) R_reg1 (fun cB' => sumProd (n + 1) R_reg1 (fun cA' => fLow x y cB' cA')))) x0
      have h2 := sumFin_le_of_elem (fun y =>
        sumProd (n + 1) R_reg1 (fun cB' => sumProd (n + 1) R_reg1 (fun cA' => fLow x0 y cB' cA'))) y0
      have h3 := sumProd_le_of_elem (fun cB' => sumProd (n + 1) R_reg1 (fun cA' => fLow x0 y0 cB' cA')) cB
      have h4 := sumProd_le_of_elem (fun cA' => fLow x0 y0 cB cA') cA
      have hval : fLow x0 y0 cB cA = 1 := by
        unfold fLow; dsimp only
        rw [hA_eq, hB_eq]
        have hcond : (∀ v, ¬ (A v = true ∧ B v = true)) ∧ n / 3 ≤ arcsBetween D A B + C_reg1 :=
          ⟨hp.disjAB, he_ge⟩
        rw [ite_eq_left hcond, ite_eq_left hzero]
      change _ ≤ badLow ω at h1
      omega

end KStrongThresholdCert
