/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Pure-Nat finite product probability & exact rational-cleared MGF counting:
  1. Universal finite product sum `sumProd b m` (reused for outcome space Fin M -> Fin 8,
     3-partitions Fin n -> Fin 3, subsets Fin n -> Fin 2, tuples Fin w -> Fin n,
     and Hard Lemma B codes Fin R -> Fin (n + 1)).
  2. Coordinate/pair independence lemmas (`sumProd_indep_coord`, `sumProd_indep_pair`),
     product factorization (`sumProd_prod`), and interchange (`sumProd_swap`).
  3. Exact central binomial lower bound and Event-H product lower bound ((m01+1)(m02+1)(m12+1) * #H >= 8^M).
  4. Symbolic Nat MGF tail bounds (zero real analysis, zero large kernel exponentiation):
       - Signed sum tail (M = 50, 250, 834 via universal algebraic cancellation)
       - Reservoir lower tail (Bin(e, 1/4) below e/8)
       - Disjoint-pair disagreement lower tail (threshold 48, rate 55/64)
       - Frozen cut survival bound (rate 5/8 and 1/2)
  5. Elementary exponential-beats-polynomial lemma (`poly_lt_two_pow`).
-/
import KStrongThresholdCert.Digraph

namespace KStrongThresholdCert

/-! ### Finite product summation `sumProd` and product `prodFin` -/

/-- Cons an element onto a `Fin m → α` vector to form `Fin (m + 1) → α`. -/
def finCons {α : Type} {m : Nat} (x : α) (g : Fin m → α) : Fin (m + 1) → α :=
  fun i => match i with
    | ⟨0, _⟩ => x
    | ⟨k + 1, hk⟩ => g ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Update coordinate `idx` of a vector `ω : Fin m → α` to `x`. -/
def finUpdate {α : Type} {m : Nat} (ω : Fin m → α) (idx : Fin m) (x : α) : Fin m → α :=
  fun i => if i = idx then x else ω i

/-- Sum of `f : (Fin m → Fin b) → Nat` over all `b^m` outcomes. -/
def sumProd (b : Nat) : (m : Nat) → ((Fin m → Fin b) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | m + 1, f => sumFin b (fun x => sumProd b m (fun g => f (finCons x g)))

/-- Product of `f : Fin m → Nat`. -/
def prodFin : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ * prodFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem sumProd_const (b m c : Nat) :
    sumProd b m (fun _ => c) = b ^ m * c := by
  induction m with
  | zero => simp [sumProd]
  | succ m ih =>
    simp only [sumProd, ih]
    rw [sumFin_const, Nat.pow_succ, Nat.mul_comm (b ^ m) b, Nat.mul_assoc]

theorem sumProd_add {b m : Nat} (f g : (Fin m → Fin b) → Nat) :
    sumProd b m (fun ω => f ω + g ω) = sumProd b m f + sumProd b m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProd]
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    exact ih (fun h => f (finCons x h)) (fun h => g (finCons x h))

theorem sumProd_mul_left {b m : Nat} (c : Nat) (f : (Fin m → Fin b) → Nat) :
    sumProd b m (fun ω => c * f ω) = c * sumProd b m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProd]
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro x
    exact ih (fun h => f (finCons x h))

theorem sumProd_mul_right {b m : Nat} (c : Nat) (f : (Fin m → Fin b) → Nat) :
    sumProd b m (fun ω => f ω * c) = sumProd b m f * c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProd]
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro x
    exact ih (fun h => f (finCons x h))

theorem sumProd_mono {b m : Nat} (f g : (Fin m → Fin b) → Nat) (h : ∀ ω, f ω ≤ g ω) :
    sumProd b m f ≤ sumProd b m g := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    simp only [sumProd]
    apply sumFin_mono; intro x
    exact ih _ _ (fun ω => h (finCons x ω))

theorem sumProd_congr {b m : Nat} (f g : (Fin m → Fin b) → Nat) (h : ∀ ω, f ω = g ω) :
    sumProd b m f = sumProd b m g := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    simp only [sumProd]
    apply sumFin_congr; intro x
    exact ih _ _ (fun ω => h (finCons x ω))

theorem sumProd_sumFin_swap {b m k : Nat} (f : (Fin m → Fin b) → Fin k → Nat) :
    sumProd b m (fun ω => sumFin k (fun j => f ω j)) =
    sumFin k (fun j => sumProd b m (fun ω => f ω j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProd]
    rw [sumFin_congr _ _ (fun x => ih (fun g j => f (finCons x g) j)), sumFin_comm]

theorem sumProd_swap {b1 m1 b2 m2 : Nat} (f : (Fin m1 → Fin b1) → (Fin m2 → Fin b2) → Nat) :
    sumProd b1 m1 (fun ω1 => sumProd b2 m2 (fun ω2 => f ω1 ω2)) =
    sumProd b2 m2 (fun ω2 => sumProd b1 m1 (fun ω1 => f ω1 ω2)) := by
  induction m1 with
  | zero => rfl
  | succ m1 ih =>
    simp only [sumProd]
    rw [sumFin_congr _ _ (fun x => ih (fun g ω2 => f (finCons x g) ω2))]
    rw [← sumProd_sumFin_swap]

/-- Existence from strict count inequality: if `sumProd b m f < b^m`, then `∃ ω, f ω = 0`. -/
theorem exists_zero_of_sumProd_lt {b m : Nat} (f : (Fin m → Fin b) → Nat)
    (hlt : sumProd b m f < b ^ m) : ∃ ω : Fin m → Fin b, f ω = 0 := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ ω, 1 ≤ f ω := fun ω => by
    have : f ω ≠ 0 := fun h => hno ⟨ω, h⟩
    omega
  have hm := sumProd_mono (fun _ => 1) f hge
  rw [sumProd_const, Nat.mul_one] at hm
  omega

/-- Existence in `H \ Bad`: if `count(Bad) < count(H)`, then `∃ ω, H ω = true ∧ Bad ω = false`. -/
theorem exists_good_in_H {b m : Nat} (H Bad : (Fin m → Fin b) → Bool)
    (hlt : sumProd b m (fun ω => if Bad ω then 1 else 0) <
           sumProd b m (fun ω => if H ω then 1 else 0)) :
    ∃ ω : Fin m → Fin b, H ω = true ∧ Bad ω = false := by
  apply Classical.byContradiction
  intro hno
  have hle : ∀ ω, (if H ω then 1 else 0) ≤ (if Bad ω then 1 else 0) := by
    intro ω
    cases hH : H ω
    · simp
    · cases hB : Bad ω
      · exfalso; exact hno ⟨ω, hH, hB⟩
      · simp
  have hm := sumProd_mono _ _ hle
  omega

/-- Product factorization over `sumProd`:
    `∑_ω ∏_i w i (ω i) = ∏_i (∑_x w i x)`. -/
theorem sumProd_prod {b m : Nat} (w : Fin m → Fin b → Nat) :
    sumProd b m (fun ω => prodFin m (fun i => w i (ω i))) =
    prodFin m (fun i => sumFin b (w i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumProd, prodFin]
    have hstep : ∀ x : Fin b,
        sumProd b m (fun g => w ⟨0, Nat.zero_lt_succ m⟩ (finCons x g ⟨0, Nat.zero_lt_succ m⟩) *
          prodFin m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (finCons x g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
        w ⟨0, Nat.zero_lt_succ m⟩ x * prodFin m (fun i => sumFin b (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      intro x
      change sumProd b m (fun g => w ⟨0, Nat.zero_lt_succ m⟩ x *
          prodFin m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (g i))) = _
      rw [sumProd_mul_left]
      congr 1
      exact ih (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [sumFin_congr _ _ hstep, sumFin_mul_right]

/-- `prodFin` congruence and monotonicity. -/
theorem prodFin_congr {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i = g i) :
    prodFin m f = prodFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, h ⟨0, Nat.zero_lt_succ m⟩]
    congr 1
    exact ih _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prodFin_mono {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) :
    prodFin m f ≤ prodFin m g := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodFin]
    exact Nat.mul_le_mul (h ⟨0, Nat.zero_lt_succ m⟩) (ih _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem prodFin_const (m c : Nat) : prodFin m (fun _ => c) = c ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, ih, Nat.pow_succ, Nat.mul_comm]

theorem prodFin_mul {m : Nat} (f g : Fin m → Nat) :
    prodFin m (fun i => f i * g i) = prodFin m f * prodFin m g := by
  induction m with
  | zero => simp [prodFin]
  | succ m ih =>
    simp only [prodFin, ih]
    -- (a * b) * (c * d) = (a * c) * (b * d)
    rw [Nat.mul_assoc, ← Nat.mul_assoc (g ⟨0, _⟩), Nat.mul_comm (g ⟨0, _⟩), Nat.mul_assoc, ← Nat.mul_assoc]

/-- Product of `if p i then c else d` equals `c^(countFin p) * d^(m - countFin p)`! -/
theorem prodFin_ite_const {m : Nat} (p : Fin m → Bool) (c d : Nat) :
    prodFin m (fun i => if p i then c else d) = c ^ countFin p * d ^ (m - countFin p) := by
  induction m with
  | zero =>
    have hc : countFin p = 0 := countFin_le p |> Nat.eq_zero_of_le_zero
    simp [prodFin, hc]
  | succ m ih =>
    simp only [prodFin]
    let p' : Fin m → Bool := fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hsplit : countFin p = (if p ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + countFin p' := by
      unfold countFin
      have hfr : List.finRange (m + 1) = ⟨0, Nat.zero_lt_succ m⟩ :: (List.finRange m).map Fin.succ :=
        List.finRange_succ
      rw [hfr, List.countP_cons, List.countP_map]
      have hcomp : p ∘ Fin.succ = p' := rfl
      rw [hcomp]
      cases p ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega
    have hle' : countFin p' ≤ m := countFin_le p'
    rw [ih p']
    cases h0 : p ⟨0, Nat.zero_lt_succ m⟩
    · rw [h0] at hsplit
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hsplit
      simp only [Bool.false_eq_true, ite_false]
      rw [hsplit]
      have hsub : m + 1 - countFin p' = (m - countFin p') + 1 := by omega
      rw [hsub, Nat.pow_succ]; ac_rfl
    · rw [h0] at hsplit
      simp only [ite_true] at hsplit ⊢
      rw [hsplit]
      have hsub : m + 1 - (1 + countFin p') = m - countFin p' := by omega
      rw [hsub, Nat.add_comm 1, Nat.pow_succ]; ac_rfl

/-! ### Coordinate and pair independence lemmas -/

/-- If `F : (Fin m → Fin b) → Nat` does not depend on coordinate `idx`, then
    `b * sumProd b m (fun ω => w (ω idx) * F ω) = (sumFin b w) * sumProd b m F`. -/
theorem sumProd_indep_coord {b m : Nat} (idx : Fin m) (w : Fin b → Nat) (F : (Fin m → Fin b) → Nat)
    (hindep : ∀ ω x, F (finUpdate ω idx x) = F ω) :
    b * sumProd b m (fun ω => w (ω idx) * F ω) = sumFin b w * sumProd b m F := by
  induction m with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    rcases idx with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      simp only [sumProd]
      -- For any x, y : Fin b and g : Fin m → Fin b, F (finCons x g) = F (finCons y g)!
      have hconst_F : ∀ x y : Fin b, ∀ g : Fin m → Fin b, F (finCons x g) = F (finCons y g) := by
        intro x y g
        have hupd : finUpdate (finCons y g) ⟨0, Nat.zero_lt_succ m⟩ x = finCons x g := by
          funext i
          rcases i with ⟨k, hk⟩
          cases k with
          | zero => simp [finUpdate, finCons]
          | succ k => simp [finUpdate, finCons]
        rw [← hupd]
        exact hindep (finCons y g) x
      by_cases hb0 : b = 0
      · subst hb0
        have hz : ∀ h : Fin 0 → Nat, sumFin 0 h = 0 := fun _ => rfl
        rw [hz, hz]; simp
      · let x0 : Fin b := ⟨0, by omega⟩
        have h1 : sumFin b (fun x => sumProd b m (fun g => w (finCons x g ⟨0, Nat.zero_lt_succ m⟩) * F (finCons x g))) =
                  sumFin b w * sumProd b m (fun g => F (finCons x0 g)) := by
          have heq : ∀ x : Fin b,
              sumProd b m (fun g => w (finCons x g ⟨0, Nat.zero_lt_succ m⟩) * F (finCons x g)) =
              w x * sumProd b m (fun g => F (finCons x0 g)) := by
            intro x
            change sumProd b m (fun g => w x * F (finCons x g)) = _
            rw [sumProd_mul_left]
            congr 1
            exact sumProd_congr _ _ (fun g => hconst_F x x0 g)
          rw [sumFin_congr _ _ heq, sumFin_mul_right]
        have h2 : sumFin b (fun x => sumProd b m (fun g => F (finCons x g))) =
                  b * sumProd b m (fun g => F (finCons x0 g)) := by
          rw [sumFin_congr _ (fun _ => sumProd b m (fun g => F (finCons x0 g)))
            (fun x => sumProd_congr _ _ (fun g => hconst_F x x0 g)), sumFin_const]
        rw [h1, h2, ← Nat.mul_assoc, Nat.mul_comm b (sumFin b w), Nat.mul_assoc]
    | succ k =>
      simp only [sumProd]
      rw [← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_congr; intro x
      let idx' : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
      have hindep' : ∀ g y, F (finCons x (finUpdate g idx' y)) = F (finCons x g) := by
        intro g y
        have hupd : finUpdate (finCons x g) ⟨k + 1, hiv⟩ y = finCons x (finUpdate g idx' y) := by
          funext i
          rcases i with ⟨j, hj⟩
          cases j with
          | zero => simp [finUpdate, finCons]
          | succ j =>
            by_cases hjk : j = k
            · subst hjk; simp [finUpdate, finCons, idx']
            · have hne1 : (⟨j + 1, hj⟩ : Fin (m + 1)) ≠ ⟨k + 1, hiv⟩ := fun h => hjk (Nat.succ.inj (congrArg Fin.val h))
              have hne2 : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin m) ≠ idx' := fun h => hjk (congrArg Fin.val h)
              simp [finUpdate, finCons, hne1, hne2]
        rw [← hupd]
        exact hindep (finCons x g) y
      exact ih idx' (fun g => F (finCons x g)) hindep'

/-- Two-coordinate independence lemma for distinct `i ≠ j`:
    `b^2 * sumProd b m (fun ω => w2 (ω i) (ω j) * F ω) = (∑_{x,y} w2 x y) * sumProd b m F`. -/
theorem sumProd_indep_pair {b m : Nat} {i j : Fin m} (hij : i ≠ j)
    (w2 : Fin b → Fin b → Nat) (F : (Fin m → Fin b) → Nat)
    (hi : ∀ ω x, F (finUpdate ω i x) = F ω)
    (hj : ∀ ω y, F (finUpdate ω j y) = F ω) :
    b * b * sumProd b m (fun ω => w2 (ω i) (ω j) * F ω) =
    sumFin b (fun x => sumFin b (fun y => w2 x y)) * sumProd b m F := by
  -- Rewrite w2 (ω i) (ω j) * F ω = sumFin b (fun x => (if ω i = x then 1 else 0) * (w2 x (ω j) * F ω))
  have hrew : ∀ ω : Fin m → Fin b,
      w2 (ω i) (ω j) * F ω =
      sumFin b (fun x => (if ω i = x then 1 else 0) * (w2 x (ω j) * F ω)) := by
    intro ω
    have h1 := sumFin_single (ω i) (fun x => w2 x (ω j) * F ω)
    rw [← h1]
    apply sumFin_congr; intro x
    by_cases h : x = ω i
    · subst h; simp
    · have h' : ω i ≠ x := Ne.symm h
      simp [h, h']
  rw [sumProd_congr _ _ hrew, sumProd_sumFin_swap, ← sumFin_mul_left]
  have hstep : ∀ x : Fin b,
      b * b * sumProd b m (fun ω => (if ω i = x then 1 else 0) * (w2 x (ω j) * F ω)) =
      sumFin b (fun y => w2 x y) * sumProd b m F := by
    intro x
    have hi' : ∀ ω z, w2 x (finUpdate ω i z j) * F (finUpdate ω i z) = w2 x (ω j) * F ω := by
      intro ω z; rw [hi ω z]; simp [finUpdate, Ne.symm hij]
    have h1 := sumProd_indep_coord i (fun z => if z = x then 1 else 0)
      (fun ω => w2 x (ω j) * F ω) hi'
    have hsum1 : sumFin b (fun z => if z = x then 1 else 0) = 1 := by
      rw [sumFin_single x (fun _ => 1)]
    rw [hsum1, Nat.one_mul] at h1
    have h2 := sumProd_indep_coord j (w2 x) F hj
    -- b * (b * sumProd) = b * sumProd(w2 x (ω j) * F) = sumFin b (w2 x) * sumProd F
    rw [Nat.mul_assoc, h1, h2]
  rw [sumFin_congr _ _ hstep, sumFin_mul_right]

/-! ### Exact Central Binomial Lower Bound & Event-H Count Lower Bound -/

/-- Pure Core-Lean binomial coefficient `binom m j`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, j + 1 => binom m j + binom m (j + 1)

theorem binom_zero_right (m : Nat) : binom m 0 = 1 := by
  cases m <;> rfl

theorem binom_eq_zero_of_lt {m j : Nat} (h : m < j) : binom m j = 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih (j := j) (by omega), ih (j := j + 1) (by omega)]

theorem binom_self (m : Nat) : binom m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_eq_zero_of_lt (Nat.lt_succ_self m)]

theorem binom_symm {m j : Nat} (hj : j ≤ m) : binom m (m - j) = binom m j := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases j with
    | zero => simp [binom_self, binom_zero_right]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm; simp [binom_self, binom_zero_right]
      · have hlt : j < m := by omega
        have hsub : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : binom m (m - (j + 1)) = binom m (j + 1) := ih (by omega)
        have h2 : binom m (m - (j + 1) + 1) = binom m j := by
          have : m - (j + 1) + 1 = m - j := by omega
          rw [this]; exact ih (by omega)
        rw [h1, h2, Nat.add_comm]

theorem choose_step_eq (m j : Nat) (hj : j < m) :
    (j + 1) * binom m (j + 1) = (m - j) * binom m j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      simp only [binom, binom_zero_right, Nat.sub_zero, Nat.mul_one]
      have h1 : ∀ k, binom k 1 = k := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp only [binom, binom_zero_right, ihk]; omega
      have h2 := h1 m
      change 1 * (1 + binom m 1) = m + 1
      omega
    | succ j =>
      simp only [binom, Nat.mul_add]
      have h1 := ih j (by omega)
      by_cases hjm : j + 1 < m
      · have h2' := ih (j + 1) hjm
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        rw [hsub1]
        have e1 : (j + 1 + 1) * binom m (j + 1) = (j + 1) * binom m (j + 1) + binom m (j + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have e2 : (m - j) * binom m (j + 1) = (m - (j + 1)) * binom m (j + 1) + binom m (j + 1) := by
          conv => lhs; arg 1; rw [hsub2]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hjeq : j + 1 = m := by omega
        subst hjeq
        have hc0 : binom (j + 1) (j + 2) = 0 := binom_eq_zero_of_lt (by omega)
        have hc1 : binom (j + 1) (j + 1) = 1 := binom_self (j + 1)
        have hsub : j + 1 + 1 - (j + 1) = 1 := by omega
        rw [hc0, hc1, hsub]
        have h1' : (j + 1) * 1 = 1 * binom (j + 1) j := by
          have := ih j (by omega)
          rw [hc1] at this
          have hm : j + 1 - j = 1 := by omega
          rw [hm] at this
          exact this
        omega

theorem choose_mono_left (m : Nat) :
    ∀ j, j < m / 2 → binom m j ≤ binom m (j + 1) := by
  intro j hj
  have h := choose_step_eq m j (by omega)
  have hle : j + 1 ≤ m - j := by omega
  have hmul : (j + 1) * binom m j ≤ (j + 1) * binom m (j + 1) := by
    rw [h]; exact Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem choose_anti_right (m : Nat) :
    ∀ j, m / 2 ≤ j → j < m → binom m (j + 1) ≤ binom m j := by
  intro j hge hlt
  have h := choose_step_eq m j hlt
  have hle : m - j ≤ j + 1 := by omega
  have hmul : (j + 1) * binom m (j + 1) ≤ (j + 1) * binom m j := by
    rw [h]; exact Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem choose_le_central (m j : Nat) :
    binom m j ≤ binom m (m / 2) := by
  rcases Nat.lt_or_ge j (m / 2) with hlt | hge
  · suffices ∀ d, j + d ≤ m / 2 → binom m j ≤ binom m (j + d) by
      have := this (m / 2 - j) (by omega)
      have heq : j + (m / 2 - j) = m / 2 := by omega
      rw [heq] at this; exact this
    intro d
    induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro hd
      exact Nat.le_trans (ih (by omega)) (choose_mono_left m (j + d) (by omega))
  · rcases Nat.lt_or_ge m j with hgt | hle
    · rw [binom_eq_zero_of_lt hgt]; exact Nat.zero_le _
    · suffices ∀ d, m / 2 + d ≤ m → binom m (m / 2 + d) ≤ binom m (m / 2) by
        have := this (j - m / 2) (by omega)
        have heq : m / 2 + (j - m / 2) = j := by omega
        rw [heq] at this; exact this
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        exact Nat.le_trans (choose_anti_right m (m / 2 + d) (by omega) (by omega)) (ih (by omega))

theorem choose_central_symm (m : Nat) :
    binom m ((m + 1) / 2) = binom m (m / 2) := by
  have hsub : m - m / 2 = (m + 1) / 2 := by omega
  rw [← hsub]
  exact binom_symm (by omega)

theorem sum_choose_eq_two_pow (m : Nat) :
    sumFin (m + 1) (fun j => binom m j.val) = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hsplit : ∀ (k : Nat) (f : Fin (k + 1) → Nat),
        sumFin (k + 1) f = f ⟨0, Nat.zero_lt_succ k⟩ + sumFin k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro k f
      unfold sumFin
      rw [List.finRange_succ]
      simp only [sumList]
      congr 1
      have hmap : ∀ (l : List (Fin k)), sumList (l.map Fin.succ) f = sumList l (fun i => f i.succ) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih' => simp [sumList, ih']
      exact hmap (List.finRange k)
    rw [hsplit (m + 1)]
    simp only [binom]
    rw [sumFin_add]
    have hlast : sumFin (m + 1) (fun i => binom m (i.val + 1)) + 1 =
        sumFin (m + 1) (fun i => binom m i.val) := by
      have h1 := hsplit m (fun j => binom m j.val)
      have h2 : sumFin (m + 1) (fun i => binom m (i.val + 1)) =
                sumFin m (fun i => binom m (i.val + 1)) := by
        have hlast_split : ∀ (k : Nat) (g : Fin (k + 1) → Nat),
            sumFin (k + 1) g = sumFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩ := by
          intro k g
          unfold sumFin
          rw [List.finRange_succ_last, sumList_append]
          simp only [sumList, Nat.add_zero]
          congr 1
          have hmap : ∀ (l : List (Fin k)), sumList (l.map Fin.castSucc) g = sumList l (fun i => g i.castSucc) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih' => simp [sumList, ih']
          exact hmap (List.finRange k)
        rw [hlast_split m (fun i => binom m (i.val + 1))]
        simp [binom_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp only [binom_zero_right] at h1
      omega
    rw [ih] at hlast ⊢
    rw [Nat.pow_succ]
    omega

/-- **Central Binomial Lower Bound:**
    For any `m` and `t ∈ {⌊m/2⌋, ⌈m/2⌉}`, `2^m ≤ (m + 1) * binom m t`. -/
theorem central_binom_lower (m t : Nat) (ht : t = m / 2 ∨ t = (m + 1) / 2) :
    2 ^ m ≤ (m + 1) * binom m t := by
  have heq : binom m t = binom m (m / 2) := by
    rcases ht with rfl | rfl
    · rfl
    · exact choose_central_symm m
  rw [heq, ← sum_choose_eq_two_pow m, ← sumFin_const (m + 1) (binom m (m / 2))]
  exact sumFin_mono _ _ (fun j => choose_le_central m j.val)

/-- Exact pool-count identity in `Fin M → Fin 8` using `sumProd_indep_coord`:
    `2^(countFin P) * sumProd 8 M (fun ω => if countFin (fun i => P i && s i (ω i)) = t then F ω else 0)
      = binom (countFin P) t * sumProd 8 M F`. -/
theorem sumProd_exact_pool_count {M : Nat} (s : Fin M → Fin 8 → Bool)
    (hfair : ∀ i : Fin M, sumFin 8 (fun x => if s i x then 1 else 0) = 4)
    (P : Fin M → Bool) (F : (Fin M → Fin 8) → Nat)
    (hindep : ∀ i : Fin M, P i = true → ∀ ω x, F (finUpdate ω i x) = F ω)
    (t : Nat) :
    2 ^ countFin P *
      sumProd 8 M (fun ω => if countFin (fun i => P i && s i (ω i)) = t then F ω else 0) =
    binom (countFin P) t * sumProd 8 M F := by
  suffices h : ∀ k : Nat, ∀ P : Fin M → Bool, countFin P = k →
      (∀ i, P i = true → ∀ ω x, F (finUpdate ω i x) = F ω) → ∀ t : Nat,
      2 ^ k * sumProd 8 M (fun ω => if countFin (fun i => P i && s i (ω i)) = t then F ω else 0) =
      binom k t * sumProd 8 M F by
    exact h (countFin P) P rfl hindep t
  intro k
  induction k with
  | zero =>
    intro P hP _ t
    have hallF : ∀ i, P i = false := fun i => by
      cases h : P i; rfl
      have := sumFin_le_of_elem (fun j => if P j then 1 else 0) i
      rw [sumFin_eq_countFin] at this; simp [h] at this; omega
    have hcnt0 : ∀ ω : Fin M → Fin 8, countFin (fun i => P i && s i (ω i)) = 0 := by
      intro ω
      calc _ = countFin (fun _ : Fin M => false) := countFin_congr _ _ (fun i => by simp [hallF i])
        _ = 0 := countFin_false M
    rw [sumProd_congr _ (fun ω => if 0 = t then F ω else 0) (fun ω => by rw [hcnt0 ω])]
    cases t with
    | zero => simp [binom]
    | succ t =>
      simp only [binom, Nat.zero_mul]
      have hz : sumProd 8 M (fun _ => 0) = 0 := by rw [sumProd_const]; simp
      simp [hz]
  | succ k ih =>
    intro P hP hind t
    obtain ⟨idx, hidx⟩ := exists_mem_of_countFin_pos P (by omega)
    let P' : Fin M → Bool := fun i => P i && decide (i ≠ idx)
    have hP'_cnt : countFin P' = k := by
      have h1 := countFin_erase_single P idx hidx
      change countFin P' + 1 = countFin P at h1
      omega
    have hind' : ∀ i, P' i = true → ∀ ω x, F (finUpdate ω i x) = F ω := fun i hi =>
      hind i (by simp [P'] at hi; exact hi.1)
    have hsplit : ∀ ω : Fin M → Fin 8, countFin (fun i => P i && s i (ω i)) =
        (if s idx (ω idx) then 1 else 0) + countFin (fun i => P' i && s i (ω i)) := by
      intro ω
      cases hs : s idx (ω idx)
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        apply countFin_congr; intro i
        by_cases hi : i = idx
        · subst hi; simp [P', hs]
        · simp [P', hi]
      · simp only [ite_true]
        have he := countFin_erase_single (fun i => P i && s i (ω i)) idx (by simp [hidx, hs])
        have hcongr : countFin (fun i => (P i && s i (ω i)) && decide (i ≠ idx)) =
                      countFin (fun i => P' i && s i (ω i)) :=
          countFin_congr _ _ (fun i => by unfold P'; cases P i <;> cases s i (ω i) <;> cases decide (i ≠ idx) <;> rfl)
        omega
    have hfair_false : sumFin 8 (fun x => if !s idx x then 1 else 0) = 4 := by
      have h1 := countFin_add_compl (s idx)
      rw [← sumFin_eq_countFin, ← sumFin_eq_countFin] at h1
      have h2 := hfair idx
      omega
    have hindep_P' : ∀ (t' : Nat) (ω : Fin M → Fin 8) (x : Fin 8),
        (if countFin (fun i => P' i && s i (finUpdate ω idx x i)) = t' then F (finUpdate ω idx x) else 0) =
        (if countFin (fun i => P' i && s i (ω i)) = t' then F ω else 0) := by
      intro t' ω x
      rw [hind idx hidx ω x]
      have hcnt : countFin (fun i => P' i && s i (finUpdate ω idx x i)) =
                  countFin (fun i => P' i && s i (ω i)) := by
        apply countFin_congr; intro i
        by_cases hi : i = idx
        · subst hi; simp [P']
        · simp [finUpdate, hi]
      rw [hcnt]
    cases t with
    | zero =>
      have hrew : ∀ ω : Fin M → Fin 8, (if countFin (fun i => P i && s i (ω i)) = 0 then F ω else 0) =
          (if !s idx (ω idx) then 1 else 0) *
          (if countFin (fun i => P' i && s i (ω i)) = 0 then F ω else 0) := by
        intro ω; rw [hsplit ω]
        cases s idx (ω idx) <;> simp
      rw [sumProd_congr _ _ hrew]
      have hc := sumProd_indep_coord idx (fun x => if !s idx x then 1 else 0)
        (fun ω => if countFin (fun i => P' i && s i (ω i)) = 0 then F ω else 0) (hindep_P' 0)
      rw [hfair_false] at hc
      have hih0 := ih P' hP'_cnt hind' 0
      have h2S : 2 * sumProd 8 M (fun ω => (if !s idx (ω idx) then 1 else 0) *
          (if countFin (fun i => P' i && s i (ω i)) = 0 then F ω else 0)) =
          sumProd 8 M (fun ω => if countFin (fun i => P' i && s i (ω i)) = 0 then F ω else 0) := by omega
      rw [Nat.pow_succ, Nat.mul_assoc, h2S, hih0]
      simp [binom]
    | succ t =>
      have hrew : ∀ ω : Fin M → Fin 8, (if countFin (fun i => P i && s i (ω i)) = t + 1 then F ω else 0) =
          (if s idx (ω idx) then 1 else 0) *
            (if countFin (fun i => P' i && s i (ω i)) = t then F ω else 0) +
          (if !s idx (ω idx) then 1 else 0) *
            (if countFin (fun i => P' i && s i (ω i)) = t + 1 then F ω else 0) := by
        intro ω; rw [hsplit ω]
        cases s idx (ω idx)
        · simp
        · simp only [ite_true, Nat.one_mul, Bool.not_true, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero]
          by_cases h : countFin (fun i => P' i && s i (ω i)) = t
          · have h' : 1 + countFin (fun i => P' i && s i (ω i)) = t + 1 := by omega
            rw [ite_eq_left h', ite_eq_left h]
          · have h' : ¬ (1 + countFin (fun i => P' i && s i (ω i)) = t + 1) := by omega
            rw [ite_eq_right h', ite_eq_right h]
      rw [sumProd_congr _ _ hrew, sumProd_add]
      have hc1 := sumProd_indep_coord idx (fun x => if s idx x then 1 else 0)
        (fun ω => if countFin (fun i => P' i && s i (ω i)) = t then F ω else 0) (hindep_P' t)
      have hc2 := sumProd_indep_coord idx (fun x => if !s idx x then 1 else 0)
        (fun ω => if countFin (fun i => P' i && s i (ω i)) = t + 1 then F ω else 0) (hindep_P' (t + 1))
      rw [hfair idx] at hc1
      rw [hfair_false] at hc2
      have hih1 := ih P' hP'_cnt hind' t
      have hih2 := ih P' hP'_cnt hind' (t + 1)
      have h2S : 2 * (sumProd 8 M (fun ω => (if s idx (ω idx) then 1 else 0) *
            (if countFin (fun i => P' i && s i (ω i)) = t then F ω else 0)) +
          sumProd 8 M (fun ω => (if !s idx (ω idx) then 1 else 0) *
            (if countFin (fun i => P' i && s i (ω i)) = t + 1 then F ω else 0))) =
          sumProd 8 M (fun ω => if countFin (fun i => P' i && s i (ω i)) = t then F ω else 0) +
          sumProd 8 M (fun ω => if countFin (fun i => P' i && s i (ω i)) = t + 1 then F ω else 0) := by omega
      rw [Nat.pow_succ, Nat.mul_assoc, h2S, Nat.mul_add, hih1, hih2, ← Nat.add_mul]
      rfl

/-- **Event-H Count Lower Bound (`(m01+1)(m02+1)(m12+1) * #H ≥ 8^M`):** -/
theorem eventH_count_lower {M : Nat} (s : Fin M → Fin 8 → Bool)
    (hfair : ∀ i : Fin M, sumFin 8 (fun x => if s i x then 1 else 0) = 4)
    (P0 P1 P2 : Fin M → Bool)
    (h01 : ∀ i, ¬ (P0 i = true ∧ P1 i = true))
    (h02 : ∀ i, ¬ (P0 i = true ∧ P2 i = true))
    (h12 : ∀ i, ¬ (P1 i = true ∧ P2 i = true))
    (t0 t1 t2 : Nat)
    (ht0 : t0 = countFin P0 / 2 ∨ t0 = (countFin P0 + 1) / 2)
    (ht1 : t1 = countFin P1 / 2 ∨ t1 = (countFin P1 + 1) / 2)
    (ht2 : t2 = countFin P2 / 2 ∨ t2 = (countFin P2 + 1) / 2) :
    8 ^ M ≤
      (countFin P0 + 1) * (countFin P1 + 1) * (countFin P2 + 1) *
      sumProd 8 M (fun ω =>
        if decide (countFin (fun i => P0 i && s i (ω i)) = t0) &&
           decide (countFin (fun i => P1 i && s i (ω i)) = t1) &&
           decide (countFin (fun i => P2 i && s i (ω i)) = t2) then 1 else 0) := by
  let F2 : (Fin M → Fin 8) → Nat := fun ω =>
    if countFin (fun i => P2 i && s i (ω i)) = t2 then 1 else 0
  let F12 : (Fin M → Fin 8) → Nat := fun ω =>
    if countFin (fun i => P1 i && s i (ω i)) = t1 then F2 ω else 0
  have hrew : ∀ ω,
      (if decide (countFin (fun i => P0 i && s i (ω i)) = t0) &&
          decide (countFin (fun i => P1 i && s i (ω i)) = t1) &&
          decide (countFin (fun i => P2 i && s i (ω i)) = t2) then 1 else 0) =
      (if countFin (fun i => P0 i && s i (ω i)) = t0 then F12 ω else 0) := by
    intro ω
    unfold F12 F2
    by_cases h0 : countFin (fun i => P0 i && s i (ω i)) = t0 <;>
    by_cases h1 : countFin (fun i => P1 i && s i (ω i)) = t1 <;>
    by_cases h2 : countFin (fun i => P2 i && s i (ω i)) = t2 <;> simp [h0, h1, h2]
  rw [sumProd_congr _ _ hrew]
  have hind2 : ∀ i : Fin M, P2 i = true → ∀ (_ω : Fin M → Fin 8) (_x : Fin 8), (1 : Nat) = 1 :=
    fun _ _ _ _ => rfl
  have hc2 := sumProd_exact_pool_count s hfair P2 (fun _ => 1) hind2 t2
  rw [sumProd_const, Nat.mul_one] at hc2
  have hind1 : ∀ i, P1 i = true → ∀ ω x, F2 (finUpdate ω i x) = F2 ω := by
    intro i hi ω x
    unfold F2
    have hcnt : countFin (fun j => P2 j && s j (finUpdate ω i x j)) = countFin (fun j => P2 j && s j (ω j)) := by
      apply countFin_congr; intro j
      by_cases hji : j = i
      · subst hji
        have hP2 : P2 j = false := by cases h : P2 j; rfl; exact False.elim (h12 j ⟨hi, h⟩)
        simp [hP2]
      · simp [finUpdate, hji]
    rw [hcnt]
  have hc1 := sumProd_exact_pool_count s hfair P1 F2 hind1 t1
  have hind0 : ∀ i, P0 i = true → ∀ ω x, F12 (finUpdate ω i x) = F12 ω := by
    intro i hi ω x
    unfold F12 F2
    have hcnt1 : countFin (fun j => P1 j && s j (finUpdate ω i x j)) = countFin (fun j => P1 j && s j (ω j)) := by
      apply countFin_congr; intro j
      by_cases hji : j = i
      · subst hji
        have hP1 : P1 j = false := by cases h : P1 j; rfl; exact False.elim (h01 j ⟨hi, h⟩)
        simp [hP1]
      · simp [finUpdate, hji]
    have hcnt2 : countFin (fun j => P2 j && s j (finUpdate ω i x j)) = countFin (fun j => P2 j && s j (ω j)) := by
      apply countFin_congr; intro j
      by_cases hji : j = i
      · subst hji
        have hP2 : P2 j = false := by cases h : P2 j; rfl; exact False.elim (h02 j ⟨hi, h⟩)
        simp [hP2]
      · simp [finUpdate, hji]
    rw [hcnt1, hcnt2]
  have hc0 := sumProd_exact_pool_count s hfair P0 F12 hind0 t0
  let Hcnt := sumProd 8 M (fun ω => if countFin (fun i => P0 i && s i (ω i)) = t0 then F12 ω else 0)
  let m0 := countFin P0
  let m1 := countFin P1
  let m2 := countFin P2
  have hcomb : 2 ^ m0 * (2 ^ m1 * (2 ^ m2 * Hcnt)) =
      binom m0 t0 * (binom m1 t1 * (binom m2 t2 * 8 ^ M)) := by
    calc 2 ^ m0 * (2 ^ m1 * (2 ^ m2 * Hcnt))
        = 2 ^ m1 * (2 ^ m2 * (2 ^ m0 * Hcnt)) := by
          rw [Nat.mul_left_comm (2 ^ m0), Nat.mul_left_comm (2 ^ m0)]
      _ = 2 ^ m1 * (2 ^ m2 * (binom m0 t0 * sumProd 8 M F12)) := by rw [hc0]
      _ = binom m0 t0 * (2 ^ m2 * (2 ^ m1 * sumProd 8 M F12)) := by
          rw [Nat.mul_left_comm (2 ^ m2), Nat.mul_left_comm (2 ^ m1), Nat.mul_left_comm (2 ^ m2)]
      _ = binom m0 t0 * (2 ^ m2 * (binom m1 t1 * sumProd 8 M F2)) := by rw [hc1]
      _ = binom m0 t0 * (binom m1 t1 * (2 ^ m2 * sumProd 8 M F2)) := by
          rw [Nat.mul_left_comm (2 ^ m2)]
      _ = binom m0 t0 * (binom m1 t1 * (binom m2 t2 * 8 ^ M)) := by rw [hc2]
  have hb0 := central_binom_lower m0 t0 ht0
  have hb1 := central_binom_lower m1 t1 ht1
  have hb2 := central_binom_lower m2 t2 ht2
  have hprod_le : (2 ^ m0 * (2 ^ m1 * 2 ^ m2)) * 8 ^ M ≤
      ((m0 + 1) * (m1 + 1) * (m2 + 1)) * (binom m0 t0 * (binom m1 t1 * (binom m2 t2 * 8 ^ M))) := by
    have h12' : 2 ^ m1 * 2 ^ m2 ≤ ((m1 + 1) * (m2 + 1)) * (binom m1 t1 * binom m2 t2) := by
      have hm := Nat.mul_le_mul hb1 hb2
      have heq : (m1 + 1) * binom m1 t1 * ((m2 + 1) * binom m2 t2) =
                 (m1 + 1) * (m2 + 1) * (binom m1 t1 * binom m2 t2) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (binom m1 t1), ← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have h012' : 2 ^ m0 * (2 ^ m1 * 2 ^ m2) ≤
        ((m0 + 1) * (m1 + 1) * (m2 + 1)) * (binom m0 t0 * (binom m1 t1 * binom m2 t2)) := by
      have hm := Nat.mul_le_mul hb0 h12'
      have heq : (m0 + 1) * binom m0 t0 * ((m1 + 1) * (m2 + 1) * (binom m1 t1 * binom m2 t2)) =
                 (m0 + 1) * (m1 + 1) * (m2 + 1) * (binom m0 t0 * (binom m1 t1 * binom m2 t2)) := by ac_rfl
      omega
    have hm := Nat.mul_le_mul_right (8 ^ M) h012'
    have hr : (m0 + 1) * (m1 + 1) * (m2 + 1) * (binom m0 t0 * (binom m1 t1 * binom m2 t2)) * 8 ^ M =
              (m0 + 1) * (m1 + 1) * (m2 + 1) * (binom m0 t0 * (binom m1 t1 * (binom m2 t2 * 8 ^ M))) := by ac_rfl
    omega
  rw [← hcomb] at hprod_le
  have hpow_pos : 0 < 2 ^ m0 * (2 ^ m1 * 2 ^ m2) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hrearr : (m0 + 1) * (m1 + 1) * (m2 + 1) * (2 ^ m0 * (2 ^ m1 * (2 ^ m2 * Hcnt))) =
      (2 ^ m0 * (2 ^ m1 * 2 ^ m2)) * ((m0 + 1) * (m1 + 1) * (m2 + 1) * Hcnt) := by ac_rfl
  rw [hrearr] at hprod_le
  exact Nat.le_of_mul_le_mul_left hprod_le hpow_pos

/-! ### Elementary Symbolic Nat Inequalities (Zero Large Kernel Exponentiation!) -/

/-- Upper bound on `(1 + 1/x)^k`: `(x + 1)^k * (x - k) ≤ x^(k + 1)` for `k < x`. -/
theorem pow_succ_mul_sub_le (x k : Nat) (hk : k < x) :
    (x + 1) ^ k * (x - k) ≤ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (x + 1) * (x - (k + 1)) ≤ x * (x - k) := by
      have hsub : x - k = (x - (k + 1)) + 1 := by omega
      have e1 : (x + 1) * (x - (k + 1)) = x * (x - (k + 1)) + (x - (k + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : x * (x - k) = x * (x - (k + 1)) + x := by
        rw [hsub, Nat.mul_add, Nat.mul_one]
      omega
    calc (x + 1) ^ (k + 1) * (x - (k + 1))
        = (x + 1) ^ k * ((x + 1) * (x - (k + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (x + 1) ^ k * (x * (x - k)) := Nat.mul_le_mul_left _ h1
      _ = ((x + 1) ^ k * (x - k)) * x := by rw [Nat.mul_comm x (x - k), ← Nat.mul_assoc]
      _ ≤ x ^ (k + 1) * x := Nat.mul_le_mul_right x (ih (by omega))
      _ = x ^ (k + 1 + 1) := (Nat.pow_succ x (k + 1)).symm

/-- Elementary Bernoulli inequality in `Nat`: `(b + k) * b^k ≤ (b + 1)^k * b`. -/
theorem bernoulli_nat (b k : Nat) : (b + k) * b ^ k ≤ (b + 1) ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (b + (k + 1)) * b ≤ (b + 1) * (b + k) := by
      have e1 : (b + (k + 1)) * b = b * b + k * b + b := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have e2 : (b + 1) * (b + k) = b * b + b * k + b + k := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
      have hcomm : k * b = b * k := Nat.mul_comm k b
      omega
    calc (b + (k + 1)) * b ^ (k + 1)
        = ((b + (k + 1)) * b) * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b, ← Nat.mul_assoc]
      _ ≤ ((b + 1) * (b + k)) * b ^ k := Nat.mul_le_mul_right _ h1
      _ = (b + 1) * ((b + k) * b ^ k) := Nat.mul_assoc _ _ _
      _ ≤ (b + 1) * ((b + 1) ^ k * b) := Nat.mul_le_mul_left _ ih
      _ = (b + 1) ^ (k + 1) * b := by rw [Nat.pow_succ, Nat.mul_comm ((b + 1) ^ k) (b + 1), Nat.mul_assoc]

/-- `(1 + 1/b)^b ≥ 2` for every `b ≥ 1`: `2 * b^b ≤ (b + 1)^b`. -/
theorem two_mul_pow_le_succ_pow (b : Nat) (hb : 1 ≤ b) :
    2 * b ^ b ≤ (b + 1) ^ b := by
  have h := bernoulli_nat b b
  have h2 : (b + b) * b ^ b = (2 * b ^ b) * b := by
    rw [← Nat.two_mul, Nat.mul_assoc, Nat.mul_comm b (b ^ b), ← Nat.mul_assoc]
  rw [h2] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-- `(101 / 100)^120 ≥ 343 / 125`, i.e., `343 * 100^120 ≤ 125 * 101^120`. -/
theorem pow_101_120_ge : 343 * 100 ^ 120 ≤ 125 * 101 ^ 120 := by
  -- From bernoulli_nat 100 40: 140 * 100^40 ≤ 101^40 * 100, i.e., 7 * 100^40 ≤ 5 * 101^40!
  have h40 : 7 * 100 ^ 40 ≤ 5 * 101 ^ 40 := by
    have hb := bernoulli_nat 100 40
    -- 140 * 100^40 ≤ 101^40 * 100 = 100 * 101^40; divide by 20: 7 * 100^40 ≤ 5 * 101^40
    have hmul : 20 * (7 * 100 ^ 40) ≤ 20 * (5 * 101 ^ 40) := by
      have e1 : 20 * (7 * 100 ^ 40) = (100 + 40) * 100 ^ 40 := by rw [← Nat.mul_assoc]
      have e2 : 20 * (5 * 101 ^ 40) = 101 ^ 40 * 100 := by rw [← Nat.mul_assoc, Nat.mul_comm 100]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Cube h40: (7 * 100^40)^3 ≤ (5 * 101^40)^3!
  have hcube : (7 * 100 ^ 40) ^ 3 ≤ (5 * 101 ^ 40) ^ 3 :=
    Nat.pow_le_pow_left h40 3
  have eL : (7 * 100 ^ 40) ^ 3 = 343 * 100 ^ 120 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have eR : (5 * 101 ^ 40) ^ 3 = 125 * 101 ^ 120 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  omega

/-- Universal symbolic MGF block cancellation for ANY `M ≥ 1` (`P = M + 1, Q = M`):
    `(P^2 + Q^2)^M * Q * (2*M + 1) ≤ (2*P*Q)^M * P * (2*M)`. -/
theorem universal_block_mgf (M : Nat) (hM : 1 ≤ M) :
    let P := M + 1
    let Q := M
    (P * P + Q * Q) ^ M * Q * (2 * M + 1) ≤ (2 * P * Q) ^ M * P * (2 * M) := by
  intro P Q
  -- Note P*P + Q*Q = 2*P*Q + 1!
  have hadd1 : P * P + Q * Q = 2 * P * Q + 1 := by
    unfold P Q
    have e1 : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have e2 : 2 * (M + 1) * M = 2 * (M * M) + 2 * M := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    omega
  rw [hadd1]
  have hx : M < 2 * P * Q := by
    unfold P Q
    have : 2 * M ≤ 2 * (M + 1) * M := by
      have h1 : 1 ≤ M + 1 := by omega
      have h2 := Nat.mul_le_mul_left 2 h1
      have h3 := Nat.mul_le_mul_right M h2
      omega
    omega
  have hp := pow_succ_mul_sub_le (2 * P * Q) M hx
  -- 2*P*Q - M = M * (2*M + 1), and 2*P*Q = (2 * M) * P!
  have hsub : 2 * P * Q - M = M * (2 * M + 1) := by
    unfold P Q
    have e1 : 2 * (M + 1) * M = 2 * M * M + 2 * M := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have e2 : M * (2 * M + 1) = 2 * M * M + M := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm M 2]
    omega
  have hpow : (2 * P * Q) ^ (M + 1) = (2 * P * Q) ^ M * P * (2 * M) := by
    rw [Nat.pow_succ]; unfold P Q; ac_rfl
  rw [hsub, hpow] at hp
  change (2 * P * Q + 1) ^ M * (M * (2 * M + 1)) ≤ (2 * P * Q) ^ M * P * (2 * M) at hp
  rw [← Nat.mul_assoc] at hp
  exact hp

/-- If `2 * D ≤ q` and `1 ≤ q`, then `(q + 1)^D ≤ 2 * q^D`. -/
theorem step_pow_le_two_mul (q D : Nat) (hq : 1 ≤ q) (h2D : 2 * D ≤ q) :
    (q + 1) ^ D ≤ 2 * q ^ D := by
  by_cases hD0 : D = 0
  · subst hD0; simp
  · have hlt : D < q := by omega
    have hp := pow_succ_mul_sub_le q D hlt
    have h2 : q ≤ 2 * (q - D) := by omega
    have hmul : (q + 1) ^ D * q ≤ 2 * q ^ D * q := by
      calc (q + 1) ^ D * q
          ≤ (q + 1) ^ D * (2 * (q - D)) := Nat.mul_le_mul_left _ h2
        _ = 2 * ((q + 1) ^ D * (q - D)) := by rw [Nat.mul_left_comm]
        _ ≤ 2 * q ^ (D + 1) := Nat.mul_le_mul_left 2 hp
        _ = 2 * q ^ D * q := by rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Elementary exponential-beats-polynomial theorem:
    If `1 ≤ Q0`, `2 * D ≤ Q0`, `K * Q0^D < 2^Q0`, and `Q0 ≤ q`, then `K * q^D < 2^q`. -/
theorem poly_lt_two_pow (K D Q0 q : Nat) (hQ0 : 1 ≤ Q0) (h2D : 2 * D ≤ Q0)
    (hbase : K * Q0 ^ D < 2 ^ Q0) (hq : Q0 ≤ q) :
    K * q ^ D < 2 ^ q := by
  suffices ∀ d : Nat, K * (Q0 + d) ^ D < 2 ^ (Q0 + d) by
    have := this (q - Q0)
    have heq : Q0 + (q - Q0) = q := by omega
    rw [heq] at this; exact this
  intro d
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hstep := step_pow_le_two_mul (Q0 + d) D (by omega) (by omega)
    have h1 : K * (Q0 + d + 1) ^ D ≤ 2 * (K * (Q0 + d) ^ D) := by
      calc K * (Q0 + d + 1) ^ D
          ≤ K * (2 * (Q0 + d) ^ D) := Nat.mul_le_mul_left K hstep
        _ = 2 * (K * (Q0 + d) ^ D) := Nat.mul_left_comm K 2 _
    have h2 : 2 ^ (Q0 + (d + 1)) = 2 * 2 ^ (Q0 + d) := by
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    have hadd : Q0 + (d + 1) = Q0 + d + 1 := (Nat.add_assoc Q0 d 1).symm
    rw [hadd]
    omega

/-- Helper to check `K * Q0^D < 2^Q0` cleanly via exponent arithmetic:
    if `K < 2^a`, `Q0 < 2^b`, and `a + b * D ≤ Q0`, then `K * Q0^D < 2^Q0`! -/
theorem poly_base_of_pow2 (K D Q0 a b : Nat)
    (hK : K < 2 ^ a) (hQ : Q0 < 2 ^ b) (hexp : a + b * D ≤ Q0) :
    K * Q0 ^ D < 2 ^ Q0 := by
  have h1 : Q0 ^ D ≤ (2 ^ b) ^ D := Nat.pow_le_pow_left (by omega) D
  have h2 : (2 ^ b) ^ D = 2 ^ (b * D) := (Nat.pow_mul 2 b D).symm
  have hpos : 0 < 2 ^ (b * D) := Nat.pow_pos (by omega)
  have h3 : K * Q0 ^ D ≤ K * 2 ^ (b * D) := Nat.mul_le_mul_left K (h2 ▸ h1)
  have h4 : K * 2 ^ (b * D) < 2 ^ a * 2 ^ (b * D) := Nat.mul_lt_mul_of_pos_right hK hpos
  have h5 : 2 ^ a * 2 ^ (b * D) = 2 ^ (a + b * D) := (Nat.pow_add 2 a (b * D)).symm
  have h6 : 2 ^ (a + b * D) ≤ 2 ^ Q0 := Nat.pow_le_pow_right (by omega) hexp
  omega

/-- Master polynomial-vs-`2^(n / c)` lemma:
    For any `n ≥ N0`, `c ≥ 1`, `B, D`, setting `Q0 = N0 / c`:
    if `1 ≤ Q0`, `2 * D ≤ Q0`, `B < 2^aB`, `2*c < 2^ac`, `Q0 < 2^aq`,
    and `aB + (ac + aq) * D ≤ Q0`, then `B * n^D < 2^(n / c)`. -/
theorem poly_n_lt_two_pow_div (n N0 c B D aB ac aq : Nat)
    (hc : 1 ≤ c) (hn : N0 ≤ n) (hQ0 : 1 ≤ N0 / c) (h2D : 2 * D ≤ N0 / c)
    (hB : B < 2 ^ aB) (hac : 2 * c < 2 ^ ac) (haq : N0 / c < 2 ^ aq)
    (hexp : aB + (ac + aq) * D ≤ N0 / c) :
    B * n ^ D < 2 ^ (n / c) := by
  let q := n / c
  have hq_ge : N0 / c ≤ q := Nat.div_le_div_right hn
  have hn_le : n ≤ 2 * c * q := by
    have hdiv : c * q + n % c = n := Nat.div_add_mod n c
    have hmod : n % c < c := Nat.mod_lt n (by omega)
    have hq1 : 1 ≤ q := by omega
    have h1 : c * q + c ≤ c * q + c * q := Nat.add_le_add_left (Nat.le_mul_of_pos_right c hq1) (c * q)
    have h2 : 2 * c * q = c * q + c * q := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hnD : n ^ D ≤ (2 * c) ^ D * q ^ D := by
    calc n ^ D ≤ (2 * c * q) ^ D := Nat.pow_le_pow_left hn_le D
      _ = (2 * c) ^ D * q ^ D := Nat.mul_pow (2 * c) q D
  have hK_lt : B * (2 * c) ^ D < 2 ^ (aB + ac * D) := by
    have h1 : (2 * c) ^ D ≤ (2 ^ ac) ^ D := Nat.pow_le_pow_left (by omega) D
    have h2 : (2 ^ ac) ^ D = 2 ^ (ac * D) := (Nat.pow_mul 2 ac D).symm
    have hpos : 0 < 2 ^ (ac * D) := Nat.pow_pos (by omega)
    have h3 : B * (2 * c) ^ D ≤ B * 2 ^ (ac * D) := Nat.mul_le_mul_left B (h2 ▸ h1)
    have h4 : B * 2 ^ (ac * D) < 2 ^ aB * 2 ^ (ac * D) := Nat.mul_lt_mul_of_pos_right hB hpos
    have h5 : 2 ^ aB * 2 ^ (ac * D) = 2 ^ (aB + ac * D) := (Nat.pow_add 2 aB (ac * D)).symm
    omega
  have hexp' : (aB + ac * D) + aq * D ≤ N0 / c := by
    rw [Nat.add_mul] at hexp; omega
  have hbase := poly_base_of_pow2 (B * (2 * c) ^ D) D (N0 / c) (aB + ac * D) aq hK_lt haq hexp'
  have hq_bound := poly_lt_two_pow (B * (2 * c) ^ D) D (N0 / c) q hQ0 h2D hbase hq_ge
  calc B * n ^ D ≤ B * ((2 * c) ^ D * q ^ D) := Nat.mul_le_mul_left B hnD
    _ = B * (2 * c) ^ D * q ^ D := (Nat.mul_assoc B _ _).symm
    _ < 2 ^ q := hq_bound

/-! ### Exact Pure-Nat MGF Tail Bounds on `Fin M → Fin 8` -/

/-- **Signed MGF Tail Bound (for ANY mixture of fair ±1 and symmetric {-1,0,+1} labels in Fin 8):**
    Let `active : Fin M → Bool` select `q = countFin active` coordinates, and `sign : Fin M → Fin 8 → Int`
    satisfy at every active `i`:
      `sign i x ∈ {-1, 0, +1}` AND `sumFin 8 (fun x => P^(sign+1) * Q^(1-sign)) ≤ 4 * (P*P + Q*Q)`.
    Then for ANY `P ≥ Q ≥ 1` and ANY `A : Nat` (`A ≤ q`):
      `2^q * P^(q + A) * Q^(q - A) * #{ω : sum_{i ∈ active} sign i (ω i) ≥ A} ≤ 8^M * (P*P + Q*Q)^q`. -/
theorem mgf_signed_raw {M : Nat} (active : Fin M → Bool) (sign : Fin M → Fin 8 → Int)
    (P Q A : Nat) (hPQ : Q ≤ P) (_hQ : 1 ≤ Q) (hAq : A ≤ countFin active)
    (hvals : ∀ i x, active i = true → sign i x = -1 ∨ sign i x = 0 ∨ sign i x = 1)
    (hmgf : ∀ i, active i = true →
      sumFin 8 (fun x => if sign i x = 1 then P * P else if sign i x = 0 then P * Q else Q * Q) ≤
      4 * (P * P + Q * Q)) :
    2 ^ countFin active * P ^ (countFin active + A) * Q ^ (countFin active - A) *
      sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0) ≤
    8 ^ M * (P * P + Q * Q) ^ countFin active := by
  let q := countFin active
  let w : Fin M → Fin 8 → Nat := fun i x =>
    if active i then (if sign i x = 1 then P * P else if sign i x = 0 then P * Q else Q * Q) else 1
  -- Step 1: On every ω with sum >= A, prodFin M (fun i => w i (ω i)) >= P^(q + A) * Q^(q - A)!
  have hmarkov_pt : ∀ ω : Fin M → Fin 8,
      (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) →
      P ^ (q + A) * Q ^ (q - A) ≤ prodFin M (fun i => w i (ω i)) := by
    intro ω hsum
    -- Count p_plus, p_zero, p_minus among active coordinates:
    let np := countFin (fun i => active i && decide (sign i (ω i) = 1))
    let n0 := countFin (fun i => active i && decide (sign i (ω i) = 0))
    let nm := countFin (fun i => active i && decide (sign i (ω i) = -1))
    have hpart : np + n0 + nm = q := by
      have h1 : np + n0 = countFin (fun i => active i && (decide (sign i (ω i) = 1) || decide (sign i (ω i) = 0))) := by
        unfold np n0
        rw [countFin_disjoint_add]
        · apply countFin_congr; intro i; cases active i <;> cases decide (sign i (ω i) = 1) <;> cases decide (sign i (ω i) = 0) <;> rfl
        · intro i ⟨a, b⟩; simp at a b; omega
      have h2 : (np + n0) + nm = countFin active := by
        rw [h1]; unfold nm
        rw [countFin_disjoint_add]
        · apply countFin_congr; intro i
          cases ha : active i
          · simp
          · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
        · intro i ⟨a, b⟩; simp at a b; rcases a.2 with h | h <;> omega
      exact h2
    have hsum_eq : sumFinInt M (fun i => if active i then sign i (ω i) else 0) = (np : Int) - (nm : Int) := by
      have h1 : sumFinInt M (fun i => if active i then sign i (ω i) else 0) =
          sumFinInt M (fun i => (if active i && decide (sign i (ω i) = 1) then (1 : Int) else 0) -
                                (if active i && decide (sign i (ω i) = -1) then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro i
        cases ha : active i
        · simp
        · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
      rw [h1, sumFinInt_sub]
      have hcast : ∀ p : Fin M → Bool, sumFinInt M (fun i => if p i then (1 : Int) else 0) = (countFin p : Int) := by
        intro p; rw [← sumFin_eq_countFin p, ← sumFinInt_ofNat]
        apply sumFinInt_congr; intro i; cases p i <;> rfl
      rw [hcast, hcast]
    -- Show prodFin M (fun i => w i (ω i)) = P^(2*np + n0) * Q^(n0 + 2*nm)!
    have hprod_eq : prodFin M (fun i => w i (ω i)) = P ^ (2 * np + n0) * Q ^ (n0 + 2 * nm) := by
      -- Factor w i (ω i) = wP i * wQ i where wP is P^2 / P / 1 and wQ is 1 / Q / Q^2!
      let wP : Fin M → Nat := fun i =>
        if active i then (if sign i (ω i) = 1 then P * P else if sign i (ω i) = 0 then P else 1) else 1
      let wQ : Fin M → Nat := fun i =>
        if active i then (if sign i (ω i) = 1 then 1 else if sign i (ω i) = 0 then Q else Q * Q) else 1
      have hfac : ∀ i, w i (ω i) = wP i * wQ i := by
        intro i; unfold w wP wQ
        cases ha : active i
        · simp
        · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
      rw [prodFin_congr _ _ hfac, prodFin_mul]
      -- Show prodFin M wP = P^(2*np + n0) and prodFin M wQ = Q^(n0 + 2*nm)
      have hP_eq : prodFin M wP = P ^ (2 * np + n0) := by
        have h1 : ∀ i, wP i =
            (if active i && decide (sign i (ω i) = 1) then P * P else 1) *
            (if active i && decide (sign i (ω i) = 0) then P else 1) := by
          intro i; unfold wP
          cases ha : active i
          · simp
          · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
        rw [prodFin_congr _ _ h1, prodFin_mul, prodFin_ite_const, prodFin_ite_const]
        simp only [Nat.one_pow, Nat.mul_one]
        change (P * P) ^ np * P ^ n0 = P ^ (2 * np + n0)
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
      have hQ_eq : prodFin M wQ = Q ^ (n0 + 2 * nm) := by
        have h1 : ∀ i, wQ i =
            (if active i && decide (sign i (ω i) = 0) then Q else 1) *
            (if active i && decide (sign i (ω i) = -1) then Q * Q else 1) := by
          intro i; unfold wQ
          cases ha : active i
          · simp
          · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
        rw [prodFin_congr _ _ h1, prodFin_mul, prodFin_ite_const, prodFin_ite_const]
        simp only [Nat.one_pow, Nat.mul_one]
        change Q ^ n0 * (Q * Q) ^ nm = Q ^ (n0 + 2 * nm)
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
      rw [hP_eq, hQ_eq]
    rw [hprod_eq]
    -- Since np - nm >= A and np + n0 + nm = q:
    -- 2*np + n0 = q + (np - nm) >= q + A, and n0 + 2*nm = q - (np - nm) <= q - A, with sum = 2*q!
    let s := np - nm
    have hs_ge : A ≤ s := by omega
    have hs_le : s ≤ q := by omega
    have he1 : 2 * np + n0 = (q + A) + (s - A) := by omega
    have he2 : q - A = (n0 + 2 * nm) + (s - A) := by omega
    rw [he1, he2, Nat.pow_add P (q + A) (s - A), Nat.pow_add Q (n0 + 2 * nm) (s - A)]
    have hpowPQ : Q ^ (s - A) ≤ P ^ (s - A) := Nat.pow_le_pow_left hPQ (s - A)
    calc P ^ (q + A) * (Q ^ (n0 + 2 * nm) * Q ^ (s - A))
        = P ^ (q + A) * Q ^ (s - A) * Q ^ (n0 + 2 * nm) := by
          rw [Nat.mul_comm (Q ^ (n0 + 2 * nm)), Nat.mul_assoc]
      _ ≤ P ^ (q + A) * P ^ (s - A) * Q ^ (n0 + 2 * nm) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowPQ)
  -- Step 2: Markov + sumProd_prod!
  have hmarkov : P ^ (q + A) * Q ^ (q - A) *
      sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0) ≤
      sumProd 8 M (fun ω => prodFin M (fun i => w i (ω i))) := by
    rw [← sumProd_mul_left]
    apply sumProd_mono; intro ω
    by_cases h : (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0)
    · simp only [h, ite_true, Nat.mul_one]; exact hmarkov_pt ω h
    · simp only [h, ite_false, Nat.mul_zero]; exact Nat.zero_le _
  rw [sumProd_prod] at hmarkov
  have hprod_ub : prodFin M (fun i => sumFin 8 (w i)) ≤
      (4 * (P * P + Q * Q)) ^ q * 8 ^ (M - q) := by
    calc prodFin M (fun i => sumFin 8 (w i))
        ≤ prodFin M (fun i => if active i then 4 * (P * P + Q * Q) else 8) := by
          apply prodFin_mono; intro i
          cases ha : active i
          · simp only [Bool.false_eq_true, ite_false]
            have h1 : sumFin 8 (w i) = sumFin 8 (fun _ => 1) := sumFin_congr _ _ (fun x => by simp [w, ha])
            rw [h1, sumFin_const]; omega
          · simp only [ite_true]
            have h1 : sumFin 8 (w i) =
                sumFin 8 (fun x => if sign i x = 1 then P * P else if sign i x = 0 then P * Q else Q * Q) :=
              sumFin_congr _ _ (fun x => by simp [w, ha])
            rw [h1]; exact hmgf i ha
      _ = (4 * (P * P + Q * Q)) ^ q * 8 ^ (M - q) := prodFin_ite_const active _ 8
  -- Multiply by 2^q: 2^q * (4 * (P^2 + Q^2))^q * 8^(M - q) = 8^q * 8^(M - q) * (P^2 + Q^2)^q = 8^M * (P^2 + Q^2)^q!
  have hmul2 := Nat.mul_le_mul_left (2 ^ q) (Nat.le_trans hmarkov hprod_ub)
  have hL : 2 ^ q * (P ^ (q + A) * Q ^ (q - A) *
      sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0)) =
      2 ^ q * P ^ (q + A) * Q ^ (q - A) *
      sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hR : 2 ^ q * ((4 * (P * P + Q * Q)) ^ q * 8 ^ (M - q)) =
      8 ^ M * (P * P + Q * Q) ^ q := by
    have hqM : q ≤ M := countFin_le active
    have h8 : 2 ^ q * 4 ^ q * 8 ^ (M - q) = 8 ^ M := by
      rw [← Nat.mul_pow, show 2 * 4 = 8 from rfl, ← Nat.pow_add, Nat.add_sub_of_le hqM]
    calc 2 ^ q * ((4 * (P * P + Q * Q)) ^ q * 8 ^ (M - q))
        = 2 ^ q * (4 ^ q * (P * P + Q * Q) ^ q * 8 ^ (M - q)) := by rw [Nat.mul_pow]
      _ = (2 ^ q * 4 ^ q * 8 ^ (M - q)) * (P * P + Q * Q) ^ q := by
          rw [Nat.mul_right_comm (4 ^ q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = 8 ^ M * (P * P + Q * Q) ^ q := by rw [h8]
  rw [hL, hR] at hmul2
  exact hmul2

/-- **Universal Block Signed Tail Bound (`q ≤ B * A` → failure prob `≤ (2B / (2B + 1))^A`):**
    Combines `mgf_signed_raw` (at `P = B + 1, Q = B`) with `universal_block_mgf`! -/
theorem mgf_signed_block {M : Nat} (active : Fin M → Bool) (sign : Fin M → Fin 8 → Int)
    (B A : Nat) (hB : 1 ≤ B) (hq_le : countFin active ≤ B * A)
    (hvals : ∀ i x, active i = true → sign i x = -1 ∨ sign i x = 0 ∨ sign i x = 1)
    (hmgf : ∀ i, active i = true →
      sumFin 8 (fun x => if sign i x = 1 then (B + 1) * (B + 1)
                         else if sign i x = 0 then (B + 1) * B else B * B) ≤
      4 * ((B + 1) * (B + 1) + B * B)) :
    (2 * B + 1) ^ A *
      sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0) ≤
    8 ^ M * (2 * B) ^ A := by
  let q := countFin active
  by_cases hAq : q < A
  · -- Impossible to reach sum >= A when only q < A variables each <= 1!
    have hz : sumProd 8 M (fun ω =>
        if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0) = 0 := by
      rw [sumProd_congr _ (fun _ => 0) (fun ω => by
        have hle : sumFinInt M (fun i => if active i then sign i (ω i) else 0) ≤ (q : Int) := by
          have h1 : sumFinInt M (fun i => if active i then sign i (ω i) else 0) ≤
                    sumFinInt M (fun i => if active i then (1 : Int) else 0) := by
            -- Prove via induction on list
            have haux : ∀ (l : List (Fin M)) (f g : Fin M → Int),
                (∀ i, f i ≤ g i) → sumListInt l f ≤ sumListInt l g := by
              intro l f g hfg; induction l with
              | nil => exact Int.le_refl 0
              | cons a t ih => simp only [sumListInt]; have := hfg a; omega
            apply haux; intro i
            cases ha : active i
            · simp
            · rcases hvals i (ω i) ha with hv | hv | hv <;> simp [hv]
          have h2 : sumFinInt M (fun i => if active i then (1 : Int) else 0) = (q : Int) := by
            change _ = (countFin active : Int)
            rw [← sumFin_eq_countFin active, ← sumFinInt_ofNat]
            apply sumFinInt_congr; intro i; cases active i <;> rfl
          omega
        have hnot : ¬ ((A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0)) := by omega
        simp [hnot]), sumProd_const]
      simp
    rw [hz]; simp
  · have hAq' : A ≤ q := by omega
    let P := B + 1
    let Q := B
    have hraw := mgf_signed_raw active sign P Q A (by omega) hB hAq' hvals hmgf
    -- From universal_block_mgf B hB: ((P^2+Q^2)^B * Q * (2B+1)) ≤ (2*P*Q)^B * P * (2B)
    -- Raise to power A:
    -- (P^2+Q^2)^(B*A) * Q^A * (2B+1)^A ≤ (2*P*Q)^(B*A) * P^A * (2B)^A
    have hub := Nat.pow_le_pow_left (universal_block_mgf B hB) A
    -- Also since q ≤ B * A and 2*P*Q ≤ P^2 + Q^2:
    -- (P^2+Q^2)^q * (2*P*Q)^(B*A - q) ≤ (P^2+Q^2)^(B*A)!
    have h2PQ_le : 2 * P * Q ≤ P * P + Q * Q := by
      unfold P Q
      have e1 : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have e2 : 2 * (B + 1) * B = 2 * (B * B) + 2 * B := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
      omega
    have hmono : (P * P + Q * Q) ^ q * (2 * P * Q) ^ (B * A - q) ≤ (P * P + Q * Q) ^ (B * A) := by
      calc (P * P + Q * Q) ^ q * (2 * P * Q) ^ (B * A - q)
          ≤ (P * P + Q * Q) ^ q * (P * P + Q * Q) ^ (B * A - q) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2PQ_le _)
        _ = (P * P + Q * Q) ^ (q + (B * A - q)) := (Nat.pow_add _ _ _).symm
        _ = (P * P + Q * Q) ^ (B * A) := by rw [Nat.add_sub_of_le hq_le]
    -- Now combine hraw, hmono, hub!
    -- Multiply hraw by (2*P*Q)^(B*A - q) * Q^A * (2B+1)^A:
    -- Note 2^q * P^(q+A) * Q^(q-A) * (2*P*Q)^(B*A - q) * Q^A = (2*P*Q)^(B*A) * P^A!
    have hcoeff : 2 ^ q * P ^ (q + A) * Q ^ (q - A) * ((2 * P * Q) ^ (B * A - q) * Q ^ A) =
        (2 * P * Q) ^ (B * A) * P ^ A := by
      have hPQ_q : 2 ^ q * P ^ q * Q ^ q = (2 * P * Q) ^ q := by
        rw [Nat.mul_pow, Nat.mul_pow]
      have hPsplit : P ^ (q + A) = P ^ q * P ^ A := Nat.pow_add P q A
      have hQsplit : Q ^ (q - A) * Q ^ A = Q ^ q := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hAq']
      calc 2 ^ q * P ^ (q + A) * Q ^ (q - A) * ((2 * P * Q) ^ (B * A - q) * Q ^ A)
          = (2 ^ q * P ^ q * (Q ^ (q - A) * Q ^ A)) * P ^ A * (2 * P * Q) ^ (B * A - q) := by
            rw [hPsplit]
            -- pure assoc/comm rearrangements
            rw [Nat.mul_comm ((2 * P * Q) ^ (B * A - q)) (Q ^ A),
                ← Nat.mul_assoc (2 ^ q * (P ^ q * P ^ A) * Q ^ (q - A)),
                Nat.mul_assoc (2 ^ q * (P ^ q * P ^ A)) (Q ^ (q - A)) (Q ^ A),
                ← Nat.mul_assoc (2 ^ q) (P ^ q) (P ^ A),
                Nat.mul_right_comm (2 ^ q * P ^ q) (P ^ A) (Q ^ (q - A) * Q ^ A)]
        _ = (2 * P * Q) ^ q * (2 * P * Q) ^ (B * A - q) * P ^ A := by
            rw [hQsplit, hPQ_q, Nat.mul_right_comm]
        _ = (2 * P * Q) ^ (B * A) * P ^ A := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hq_le]
    let cnt := sumProd 8 M (fun ω =>
      if (A : Int) ≤ sumFinInt M (fun i => if active i then sign i (ω i) else 0) then 1 else 0)
    have hraw' : 2 ^ q * P ^ (q + A) * Q ^ (q - A) * cnt ≤ 8 ^ M * (P * P + Q * Q) ^ q := hraw
    have hstep1 : (2 * P * Q) ^ (B * A) * P ^ A * ((2 * B + 1) ^ A * cnt) ≤
        8 ^ M * ((P * P + Q * Q) ^ (B * A) * Q ^ A * (2 * B + 1) ^ A) := by
      have h1 := Nat.mul_le_mul_right ((2 * P * Q) ^ (B * A - q) * Q ^ A * (2 * B + 1) ^ A) hraw'
      have hL : 2 ^ q * P ^ (q + A) * Q ^ (q - A) * cnt * ((2 * P * Q) ^ (B * A - q) * Q ^ A * (2 * B + 1) ^ A) =
          (2 * P * Q) ^ (B * A) * P ^ A * ((2 * B + 1) ^ A * cnt) := by
        calc 2 ^ q * P ^ (q + A) * Q ^ (q - A) * cnt * ((2 * P * Q) ^ (B * A - q) * Q ^ A * (2 * B + 1) ^ A)
            = (2 ^ q * P ^ (q + A) * Q ^ (q - A) * ((2 * P * Q) ^ (B * A - q) * Q ^ A)) * ((2 * B + 1) ^ A * cnt) := by ac_rfl
          _ = (2 * P * Q) ^ (B * A) * P ^ A * ((2 * B + 1) ^ A * cnt) := by rw [hcoeff]
      have hR : 8 ^ M * (P * P + Q * Q) ^ q * ((2 * P * Q) ^ (B * A - q) * Q ^ A * (2 * B + 1) ^ A) ≤
          8 ^ M * ((P * P + Q * Q) ^ (B * A) * Q ^ A * (2 * B + 1) ^ A) := by
        have hre1 : 8 ^ M * (P * P + Q * Q) ^ q * ((2 * P * Q) ^ (B * A - q) * Q ^ A * (2 * B + 1) ^ A) =
            8 ^ M * ((P * P + Q * Q) ^ q * (2 * P * Q) ^ (B * A - q)) * (Q ^ A * (2 * B + 1) ^ A) := by ac_rfl
        have hre2 : 8 ^ M * ((P * P + Q * Q) ^ (B * A) * Q ^ A * (2 * B + 1) ^ A) =
            8 ^ M * (P * P + Q * Q) ^ (B * A) * (Q ^ A * (2 * B + 1) ^ A) := by ac_rfl
        rw [hre1, hre2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)
      exact Nat.le_trans (by rw [← hL]; exact h1) hR
    have hub' : (P * P + Q * Q) ^ (B * A) * Q ^ A * (2 * B + 1) ^ A ≤
        (2 * P * Q) ^ (B * A) * P ^ A * (2 * B) ^ A := by
      have eL : ((P * P + Q * Q) ^ B * Q * (2 * B + 1)) ^ A =
          (P * P + Q * Q) ^ (B * A) * Q ^ A * (2 * B + 1) ^ A := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      have eR : ((2 * P * Q) ^ B * P * (2 * B)) ^ A =
          (2 * P * Q) ^ (B * A) * P ^ A * (2 * B) ^ A := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      rw [← eL, ← eR]; exact hub
    have hfin : (2 * P * Q) ^ (B * A) * P ^ A * ((2 * B + 1) ^ A * cnt) ≤
        (2 * P * Q) ^ (B * A) * P ^ A * (8 ^ M * (2 * B) ^ A) := by
      have h2 := Nat.mul_le_mul_left (8 ^ M) hub'
      have hcomm : 8 ^ M * ((2 * P * Q) ^ (B * A) * P ^ A * (2 * B) ^ A) =
          (2 * P * Q) ^ (B * A) * P ^ A * (8 ^ M * (2 * B) ^ A) := by ac_rfl
      exact Nat.le_trans hstep1 (hcomm ▸ h2)
    have hpos : 0 < (2 * P * Q) ^ (B * A) * P ^ A :=
      Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by unfold P; omega)) (by unfold Q; omega)))
        (Nat.pow_pos (by unfold P; omega))
    exact Nat.le_of_mul_le_mul_left hfin hpos

/-- **Reservoir Lower Tail (`Bin(e, 1/4)` below `e / 8`):**
    Weight by `1` for reservoir (`x.val < 2`) and `2` otherwise (sum over `Fin 8` is `14`).
    Then `16^(e / 8) * #{ω : 8 * Y(ω) < e} ≤ 8^M * 11^(e / 8)` (since `7^8 * 2 / 8^8 < 11 / 16`!). -/
theorem mgf_reservoir_bound {M : Nat} (active : Fin M → Bool) :
    let e := countFin active
    16 ^ (e / 8) *
      sumProd 8 M (fun ω =>
        if 8 * countFin (fun i => active i && decide ((ω i).val < 2)) < e then 1 else 0) ≤
    8 ^ M * 11 ^ (e / 8) := by
  intro e
  let w : Fin M → Fin 8 → Nat := fun i x =>
    if active i then (if x.val < 2 then 1 else 2) else 1
  -- On every ω with 8 * Y < e, Y ≤ e / 8, so e - Y ≥ e - e / 8, hence 2^(e - e / 8) ≤ prodFin M w = 2^(e - Y)!
  have hmarkov : 2 ^ (e - e / 8) *
      sumProd 8 M (fun ω =>
        if 8 * countFin (fun i => active i && decide ((ω i).val < 2)) < e then 1 else 0) ≤
      sumProd 8 M (fun ω => prodFin M (fun i => w i (ω i))) := by
    rw [← sumProd_mul_left]
    apply sumProd_mono; intro ω
    by_cases h : 8 * countFin (fun i => active i && decide ((ω i).val < 2)) < e
    · simp only [h, ite_true, Nat.mul_one]
      let Y := countFin (fun i => active i && decide ((ω i).val < 2))
      have hY_le : Y ≤ e / 8 := by omega
      have hprod : prodFin M (fun i => w i (ω i)) = 2 ^ (e - Y) := by
        have h1 : ∀ i, w i (ω i) = if active i && !decide ((ω i).val < 2) then 2 else 1 := by
          intro i; unfold w
          cases active i <;> by_cases hlt : (ω i).val < 2 <;> simp [hlt]
        rw [prodFin_congr _ _ h1, prodFin_ite_const]
        simp only [Nat.one_pow, Nat.mul_one]
        have hsplit := countFin_and_add_and_not active (fun i => decide ((ω i).val < 2))
        have heq : countFin (fun i => active i && !decide ((ω i).val < 2)) = e - Y := by omega
        rw [heq]
      rw [hprod]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp only [h, ite_false, Nat.mul_zero]; exact Nat.zero_le _
  rw [sumProd_prod] at hmarkov
  have hprod_ub : prodFin M (fun i => sumFin 8 (w i)) = 14 ^ e * 8 ^ (M - e) := by
    have h1 : ∀ i, sumFin 8 (w i) = if active i then 14 else 8 := by
      intro i
      cases ha : active i
      · simp only [Bool.false_eq_true, ite_false]
        have : sumFin 8 (w i) = sumFin 8 (fun _ => 1) := sumFin_congr _ _ (fun x => by simp [w, ha])
        rw [this, sumFin_const]
      · simp only [ite_true]
        have : sumFin 8 (w i) = sumFin 8 (fun x => if x.val < 2 then 1 else 2) :=
          sumFin_congr _ _ (fun x => by simp [w, ha])
        rw [this]; decide
    rw [prodFin_congr _ _ h1, prodFin_ite_const]
  rw [hprod_ub] at hmarkov
  let cnt := sumProd 8 M (fun ω =>
    if 8 * countFin (fun i => active i && decide ((ω i).val < 2)) < e then 1 else 0)
  have h8e : 8 ^ e * cnt ≤ 8 ^ M * (7 ^ e * 2 ^ (e / 8)) := by
    have hmul := Nat.mul_le_mul_left (2 ^ (2 * e + e / 8)) hmarkov
    have hL : 2 ^ (2 * e + e / 8) * (2 ^ (e - e / 8) * cnt) = 8 ^ e * cnt := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hexp : 2 * e + e / 8 + (e - e / 8) = 3 * e := by omega
      rw [hexp, Nat.pow_mul]
    have hR : 2 ^ (2 * e + e / 8) * (14 ^ e * 8 ^ (M - e)) = 8 ^ M * (7 ^ e * 2 ^ (e / 8)) := by
      have heM : e ≤ M := countFin_le active
      have h14 : 14 ^ e = 2 ^ e * 7 ^ e := by rw [← Nat.mul_pow]
      rw [h14, Nat.pow_add 2 (2 * e) (e / 8)]
      have h8e_eq : 2 ^ (2 * e) * 2 ^ e * 8 ^ (M - e) = 8 ^ M := by
        rw [← Nat.pow_add, show 2 * e + e = 3 * e by omega, Nat.pow_mul, show 2 ^ 3 = 8 from rfl,
            ← Nat.pow_add, Nat.add_sub_of_le heM]
      calc 2 ^ (2 * e) * 2 ^ (e / 8) * (2 ^ e * 7 ^ e * 8 ^ (M - e))
          = (2 ^ (2 * e) * 2 ^ e * 8 ^ (M - e)) * (7 ^ e * 2 ^ (e / 8)) := by ac_rfl
        _ = 8 ^ M * (7 ^ e * 2 ^ (e / 8)) := by rw [h8e_eq]
    rw [hL, hR] at hmul
    exact hmul
  have h16_11 : 16 * (7 ^ 8 * 2) ≤ 11 * 8 ^ 8 := by decide
  let q := e / 8
  let r := e % 8
  have her : e = 8 * q + r := by omega
  have h7r : 7 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by omega) r
  have h7e : 7 ^ e * 2 ^ q ≤ (7 ^ 8 * 2) ^ q * 8 ^ r := by
    rw [her, Nat.pow_add, Nat.pow_mul, Nat.mul_right_comm, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ h7r
  have h8e_split : 8 ^ e = (8 ^ 8) ^ q * 8 ^ r := by rw [her, Nat.pow_add, Nat.pow_mul]
  have hcancel_r : (8 ^ 8) ^ q * cnt ≤ 8 ^ M * (7 ^ 8 * 2) ^ q := by
    have h1 : (8 ^ 8) ^ q * cnt * 8 ^ r ≤ 8 ^ M * (7 ^ 8 * 2) ^ q * 8 ^ r := by
      calc (8 ^ 8) ^ q * cnt * 8 ^ r
          = ((8 ^ 8) ^ q * 8 ^ r) * cnt := by rw [Nat.mul_right_comm]
        _ = 8 ^ e * cnt := by rw [h8e_split]
        _ ≤ 8 ^ M * (7 ^ e * 2 ^ q) := h8e
        _ ≤ 8 ^ M * ((7 ^ 8 * 2) ^ q * 8 ^ r) := Nat.mul_le_mul_left _ h7e
        _ = 8 ^ M * (7 ^ 8 * 2) ^ q * 8 ^ r := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  have hpow16 : 16 ^ q * (7 ^ 8 * 2) ^ q ≤ 11 ^ q * (8 ^ 8) ^ q := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h16_11 q
  have hfinal : (8 ^ 8) ^ q * (16 ^ q * cnt) ≤ (8 ^ 8) ^ q * (8 ^ M * 11 ^ q) := by
    calc (8 ^ 8) ^ q * (16 ^ q * cnt)
        = 16 ^ q * ((8 ^ 8) ^ q * cnt) := Nat.mul_left_comm _ _ _
      _ ≤ 16 ^ q * (8 ^ M * (7 ^ 8 * 2) ^ q) := Nat.mul_le_mul_left _ hcancel_r
      _ = 8 ^ M * (16 ^ q * (7 ^ 8 * 2) ^ q) := Nat.mul_left_comm _ _ _
      _ ≤ 8 ^ M * (11 ^ q * (8 ^ 8) ^ q) := Nat.mul_le_mul_left _ hpow16
      _ = (8 ^ 8) ^ q * (8 ^ M * 11 ^ q) := by
          rw [Nat.mul_comm (11 ^ q), Nat.mul_left_comm (8 ^ M)]
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by omega))

/-- **Frozen Cut Survival Bound (general rate `r / 8`, used with `r = 4` in Regime 1 and `r = 5` in Regime 2):**
    If `active : Fin M → Bool` has size `e`, and each active edge has at most `r` bad labels out of `8`:
    `8^e * #{ω : ∀ i, active i = true → bad i (ω i) = true} ≤ 8^M * r^e`. -/
theorem frozen_cut_bound {M : Nat} (active : Fin M → Bool) (bad : Fin M → Fin 8 → Bool) (r : Nat)
    (hbad : ∀ i, active i = true → sumFin 8 (fun x => if bad i x then 1 else 0) ≤ r) :
    8 ^ countFin active *
      sumProd 8 M (fun ω =>
        if (List.finRange M).all (fun i => !active i || bad i (ω i)) then 1 else 0) ≤
    8 ^ M * r ^ countFin active := by
  let w : Fin M → Fin 8 → Nat := fun i x =>
    if active i then (if bad i x then 1 else 0) else 1
  have hpt : ∀ ω : Fin M → Fin 8,
      (if (List.finRange M).all (fun i => !active i || bad i (ω i)) then 1 else 0) ≤
      prodFin M (fun i => w i (ω i)) := by
    intro ω
    by_cases hall : (List.finRange M).all (fun i => !active i || bad i (ω i)) = true
    · simp only [hall, ite_true]
      rw [List.all_eq_true] at hall
      have hone : prodFin M (fun i => w i (ω i)) = 1 := by
        rw [prodFin_congr _ (fun _ => 1) (fun i => by
          unfold w
          cases ha : active i
          · rfl
          · have hi := hall i (List.mem_finRange i)
            simp [ha] at hi
            simp [hi]), prodFin_const, Nat.one_pow]
      omega
    · simp only [hall]; exact Nat.zero_le _
  have h1 := sumProd_mono _ _ hpt
  rw [sumProd_prod] at h1
  have h2 : prodFin M (fun i => sumFin 8 (w i)) ≤ r ^ countFin active * 8 ^ (M - countFin active) := by
    calc prodFin M (fun i => sumFin 8 (w i))
        ≤ prodFin M (fun i => if active i then r else 8) := by
          apply prodFin_mono; intro i
          cases ha : active i
          · simp only [Bool.false_eq_true, ite_false]
            have : sumFin 8 (w i) = sumFin 8 (fun _ => 1) := sumFin_congr _ _ (fun x => by simp [w, ha])
            rw [this, sumFin_const]; omega
          · simp only [ite_true]
            have : sumFin 8 (w i) = sumFin 8 (fun x => if bad i x then 1 else 0) :=
              sumFin_congr _ _ (fun x => by simp [w, ha])
            rw [this]; exact hbad i ha
      _ = r ^ countFin active * 8 ^ (M - countFin active) := prodFin_ite_const active r 8
  have h3 := Nat.mul_le_mul_left (8 ^ countFin active) (Nat.le_trans h1 h2)
  have hle : countFin active ≤ M := countFin_le active
  have hR : 8 ^ countFin active * (r ^ countFin active * 8 ^ (M - countFin active)) =
      8 ^ M * r ^ countFin active := by
    rw [Nat.mul_left_comm (8 ^ countFin active), ← Nat.mul_assoc, Nat.mul_comm (r ^ countFin active),
        Nat.mul_assoc, Nat.mul_comm (r ^ countFin active), ← Nat.mul_assoc,
        ← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [hR] at h3
  exact h3

/-- Weight function for disjoint-pair disagreement MGF bound. -/
def pairWeight {M : Nat} (dis : Fin M × Fin M → Fin 8 → Fin 8 → Bool) :
    List (Fin M × Fin M) → (Fin M → Fin 8) → Nat
  | [], _ => 1
  | p :: ps, ω => (if dis p (ω p.1) (ω p.2) then 1 else 2) * pairWeight dis ps ω

/-- **Disjoint-Pair Disagreement Lower Tail (`64^|pairs| * #{X ≤ T} ≤ 8^M * 2^T * 55^|pairs|`):** -/
theorem mgf_disagree_pairs_bound {M : Nat}
    (pairs : List (Fin M × Fin M)) (dis : Fin M × Fin M → Fin 8 → Fin 8 → Bool) (T : Nat)
    (hflat_nodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (h18 : ∀ p ∈ pairs, sumFin 8 (fun x => sumFin 8 (fun y => if dis p x y then 1 else 2)) ≤ 110) :
    64 ^ pairs.length *
      sumProd 8 M (fun ω =>
        if pairs.countP (fun p => dis p (ω p.1) (ω p.2)) ≤ T then 1 else 0) ≤
    8 ^ M * 2 ^ T * 55 ^ pairs.length := by
  have hwt_eq : ∀ l : List (Fin M × Fin M), ∀ ω : Fin M → Fin 8,
      pairWeight dis l ω = 2 ^ (l.length - l.countP (fun p => dis p (ω p.1) (ω p.2))) := by
    intro l ω
    induction l with
    | nil => simp [pairWeight]
    | cons p ps ih =>
      simp only [pairWeight, ih, List.length_cons, List.countP_cons]
      have hle : ps.countP (fun q => dis q (ω q.1) (ω q.2)) ≤ ps.length := List.countP_le_length
      cases dis p (ω p.1) (ω p.2)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        have hsub : ps.length + 1 - ps.countP (fun q => dis q (ω q.1) (ω q.2)) =
                    (ps.length - ps.countP (fun q => dis q (ω q.1) (ω q.2))) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      · simp only [ite_true, Nat.one_mul]
        have hsub : ps.length + 1 - (ps.countP (fun q => dis q (ω q.1) (ω q.2)) + 1) =
                    ps.length - ps.countP (fun q => dis q (ω q.1) (ω q.2)) := by omega
        rw [hsub]
  have hwt_sum : ∀ l : List (Fin M × Fin M),
      (l.flatMap fun p => [p.1, p.2]).Nodup →
      (∀ p ∈ l, sumFin 8 (fun x => sumFin 8 (fun y => if dis p x y then 1 else 2)) ≤ 110) →
      64 ^ l.length * sumProd 8 M (pairWeight dis l) ≤ 110 ^ l.length * 8 ^ M := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]
      change sumProd 8 M (fun _ => 1) ≤ 8 ^ M
      rw [sumProd_const, Nat.mul_one]
      exact Nat.le_refl _
    | cons p ps ih =>
      intro hnd h110
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
      rcases hnd with ⟨h1not, h2not, hps_nd⟩
      have hp12 : p.1 ≠ p.2 := fun h => h1not (Or.inl h)
      have hp1_ps : p.1 ∉ ps.flatMap (fun q => [q.1, q.2]) := fun h => h1not (Or.inr h)
      have hp2_ps : p.2 ∉ ps.flatMap (fun q => [q.1, q.2]) := h2not
      have hindep_coord : ∀ (l' : List (Fin M × Fin M)) (c : Fin M),
          c ∉ l'.flatMap (fun q => [q.1, q.2]) →
          ∀ ω x, pairWeight dis l' (finUpdate ω c x) = pairWeight dis l' ω := by
        intro l' c hc ω x
        induction l' with
        | nil => rfl
        | cons q qs ihqs =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, not_or] at hc
          simp only [pairWeight]
          have hne1 : q.1 ≠ c := Ne.symm hc.1
          have hne2 : q.2 ≠ c := Ne.symm hc.2.1
          simp only [finUpdate, hne1, hne2, ite_false]
          rw [ihqs hc.2.2]
      have hpair := sumProd_indep_pair hp12 (fun x y => if dis p x y then 1 else 2) (pairWeight dis ps)
        (hindep_coord ps p.1 hp1_ps) (hindep_coord ps p.2 hp2_ps)
      have h110p := h110 p List.mem_cons_self
      have hih := ih hps_nd (fun q hq => h110 q (List.mem_cons_of_mem p hq))
      have hstep : 64 * sumProd 8 M (pairWeight dis (p :: ps)) ≤ 110 * sumProd 8 M (pairWeight dis ps) := by
        change 8 * 8 * sumProd 8 M (fun ω => (if dis p (ω p.1) (ω p.2) then 1 else 2) * pairWeight dis ps ω) ≤ _
        rw [hpair]
        exact Nat.mul_le_mul_right _ h110p
      simp only [List.length_cons, Nat.pow_succ]
      calc 64 ^ ps.length * 64 * sumProd 8 M (pairWeight dis (p :: ps))
          = 64 ^ ps.length * (64 * sumProd 8 M (pairWeight dis (p :: ps))) := Nat.mul_assoc _ _ _
        _ ≤ 64 ^ ps.length * (110 * sumProd 8 M (pairWeight dis ps)) := Nat.mul_le_mul_left _ hstep
        _ = 110 * (64 ^ ps.length * sumProd 8 M (pairWeight dis ps)) := Nat.mul_left_comm _ _ _
        _ ≤ 110 * (110 ^ ps.length * 8 ^ M) := Nat.mul_le_mul_left 110 hih
        _ = 110 ^ ps.length * 110 * 8 ^ M := by rw [← Nat.mul_assoc, Nat.mul_comm 110]
  let L := pairs.length
  let cnt := sumProd 8 M (fun ω =>
    if pairs.countP (fun p => dis p (ω p.1) (ω p.2)) ≤ T then 1 else 0)
  have hmarkov : 2 ^ L * cnt ≤ 2 ^ T * sumProd 8 M (pairWeight dis pairs) := by
    rw [← sumProd_mul_left, ← sumProd_mul_left]
    apply sumProd_mono; intro ω
    by_cases h : pairs.countP (fun p => dis p (ω p.1) (ω p.2)) ≤ T
    · simp only [h, ite_true, Nat.mul_one]
      rw [hwt_eq pairs ω, ← Nat.pow_add]
      have hle : pairs.countP (fun p => dis p (ω p.1) (ω p.2)) ≤ L := List.countP_le_length
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp only [h, ite_false, Nat.mul_zero]; exact Nat.zero_le _
  have hsum := hwt_sum pairs hflat_nodup h18
  have h110 : 110 ^ L = 2 ^ L * 55 ^ L := by rw [← Nat.mul_pow]
  have hfinal : 2 ^ L * (64 ^ L * cnt) ≤ 2 ^ L * (8 ^ M * 2 ^ T * 55 ^ L) := by
    calc 2 ^ L * (64 ^ L * cnt)
        = 64 ^ L * (2 ^ L * cnt) := Nat.mul_left_comm _ _ _
      _ ≤ 64 ^ L * (2 ^ T * sumProd 8 M (pairWeight dis pairs)) := Nat.mul_le_mul_left _ hmarkov
      _ = 2 ^ T * (64 ^ L * sumProd 8 M (pairWeight dis pairs)) := Nat.mul_left_comm _ _ _
      _ ≤ 2 ^ T * (110 ^ L * 8 ^ M) := Nat.mul_le_mul_left _ hsum
      _ = 2 ^ L * (8 ^ M * 2 ^ T * 55 ^ L) := by rw [h110]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by omega))

/-- Element-wise lower bound for `sumProd`: `f q ≤ sumProd b m f`. -/
theorem sumProd_le_of_elem {b m : Nat} (f : (Fin m → Fin b) → Nat) (q : Fin m → Fin b) :
    f q ≤ sumProd b m f := by
  induction m with
  | zero =>
    have hq : q = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [hq]; exact Nat.le_refl _
  | succ m ih =>
    simp only [sumProd]
    have h1 := sumFin_le_of_elem (fun x => sumProd b m (fun g => f (finCons x g))) (q ⟨0, Nat.zero_lt_succ m⟩)
    let q' : Fin m → Fin b := fun i => q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have h2 := ih (fun g => f (finCons (q ⟨0, Nat.zero_lt_succ m⟩) g)) q'
    have hcons : finCons (q ⟨0, Nat.zero_lt_succ m⟩) q' = q := by
      funext i; rcases i with ⟨iv, hiv⟩
      cases iv <;> rfl
    rw [hcons] at h2
    omega

/-- Polymorphic helper avoiding literal exponent evaluation:
    for `b ≥ 1` and `b * q ≤ A`, `2^q * b^A ≤ (b + 1)^A`. -/
theorem two_pow_mul_pow_le_succ_pow (b A q : Nat) (hb : 1 ≤ b) (hqA : b * q ≤ A) :
    2 ^ q * b ^ A ≤ (b + 1) ^ A := by
  have h2_le : 2 ^ q * b ^ (b * q) ≤ (b + 1) ^ (b * q) := by
    have hbase := two_mul_pow_le_succ_pow b hb
    have hp := Nat.pow_le_pow_left hbase q
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    exact hp
  have hrem : b ^ (A - b * q) ≤ (b + 1) ^ (A - b * q) := Nat.pow_le_pow_left (by omega) _
  calc 2 ^ q * b ^ A
      = (2 ^ q * b ^ (b * q)) * b ^ (A - b * q) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hqA]
    _ ≤ (b + 1) ^ (b * q) * (b + 1) ^ (A - b * q) := Nat.mul_le_mul h2_le hrem
    _ = (b + 1) ^ A := by rw [← Nat.pow_add, Nat.add_sub_of_le hqA]

/-- Helper for `(b + 1)^A * cnt ≤ 8^M * b^A → 2^q * cnt ≤ 8^M` when `b * q ≤ A`. -/
theorem cancel_succ_pow_to_two_pow {M cnt b A q : Nat} (hb : 1 ≤ b) (hqA : b * q ≤ A)
    (h : (b + 1) ^ A * cnt ≤ 8 ^ M * b ^ A) :
    2 ^ q * cnt ≤ 8 ^ M := by
  have h2A := two_pow_mul_pow_le_succ_pow b A q hb hqA
  have hfinal : b ^ A * (2 ^ q * cnt) ≤ b ^ A * 8 ^ M := by
    calc b ^ A * (2 ^ q * cnt)
        = (2 ^ q * b ^ A) * cnt := by ac_rfl
      _ ≤ (b + 1) ^ A * cnt := Nat.mul_le_mul_right cnt h2A
      _ ≤ 8 ^ M * b ^ A := h
      _ = b ^ A * 8 ^ M := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by omega))

end KStrongThresholdCert
