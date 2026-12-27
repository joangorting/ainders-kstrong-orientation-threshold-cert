/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Independent Statement-Fidelity Check:
  Uses explicit `_root_` core types and `_root_.KStrongThresholdCert.*` qualified
  names at top level (with no enclosing namespace and without `open`) so local
  namespace shadowing cannot occur. Pins all library definitions, structure/inductive
  recursors (`Digraph`, `countFin`, `outDeg`, `inDeg`, `ReachAvoiding`,
  `HasMinSemiDeg`, `IsOriented`, `IsOrientation`, `IsKStrong`), core `Nat`
  typeclass instances, concrete numerals (`1`, `2`, `3`, `1000000000`), and
  headline theorem signatures (including sharp bound `3 * k + 1 ≤ n` and explicit
  symmetry of sharpness counterexamples) against accidental or library-side drift
  (full end-to-end cryptographic integrity is enforced by anchored
  `EXPECTED_MANIFEST_SHA256`).
-/
import KStrongThresholdCert

set_option autoImplicit false

-- Exact pinning of core `Nat` order, arithmetic, and literal typeclass instances
-- (including explicit concrete-numeral pins so numeral-specific `OfNat` overrides cannot pass)
example : (inferInstance : _root_.LE _root_.Nat) = _root_.instLENat := by with_reducible rfl
example : (inferInstance : _root_.LT _root_.Nat) = _root_.instLTNat := by with_reducible rfl
example : (inferInstance : _root_.Add _root_.Nat) = _root_.instAddNat := by with_reducible rfl
example : (inferInstance : _root_.Sub _root_.Nat) = _root_.instSubNat := by with_reducible rfl
example : (inferInstance : _root_.Mul _root_.Nat) = _root_.instMulNat := by with_reducible rfl
example : (inferInstance : _root_.Div _root_.Nat) = _root_.Nat.instDiv := by with_reducible rfl
example : (inferInstance : _root_.HAdd _root_.Nat _root_.Nat _root_.Nat) = @_root_.instHAdd _root_.Nat _root_.instAddNat := by with_reducible rfl
example : (inferInstance : _root_.HSub _root_.Nat _root_.Nat _root_.Nat) = @_root_.instHSub _root_.Nat _root_.instSubNat := by with_reducible rfl
example : (inferInstance : _root_.HMul _root_.Nat _root_.Nat _root_.Nat) = @_root_.instHMul _root_.Nat _root_.instMulNat := by with_reducible rfl
example : (inferInstance : _root_.HDiv _root_.Nat _root_.Nat _root_.Nat) = @_root_.instHDiv _root_.Nat _root_.Nat.instDiv := by with_reducible rfl
example (n : _root_.Nat) : (inferInstance : _root_.OfNat _root_.Nat n) = _root_.instOfNatNat n := by with_reducible rfl
example : (inferInstance : _root_.OfNat _root_.Nat (nat_lit 1)) = _root_.instOfNatNat (nat_lit 1) := by with_reducible rfl
example : (inferInstance : _root_.OfNat _root_.Nat (nat_lit 2)) = _root_.instOfNatNat (nat_lit 2) := by with_reducible rfl
example : (inferInstance : _root_.OfNat _root_.Nat (nat_lit 3)) = _root_.instOfNatNat (nat_lit 3) := by with_reducible rfl
example : (inferInstance : _root_.OfNat _root_.Nat (nat_lit 1000000000)) = _root_.instOfNatNat (nat_lit 1000000000) := by with_reducible rfl
example : (1 : _root_.Nat) = nat_lit 1 := by with_reducible rfl
example : (2 : _root_.Nat) = nat_lit 2 := by with_reducible rfl
example : (3 : _root_.Nat) = nat_lit 3 := by with_reducible rfl
example : (1000000000 : _root_.Nat) = nat_lit 1000000000 := by with_reducible rfl

-- Literal constant check
example : _root_.KStrongThresholdCert.n0_threshold = nat_lit 1000000000 := rfl

-- Exact pinning of `Digraph` structure (type, constructor, projections, and recursor;
-- prevents adding hidden fields or altering the `Digraph` structure)
example : _root_.Nat → Type := _root_.KStrongThresholdCert.Digraph

example :
    ∀ {n : _root_.Nat} (arc : _root_.Fin n → _root_.Fin n → _root_.Bool),
      (∀ v : _root_.Fin n, arc v v = _root_.Bool.false) → _root_.KStrongThresholdCert.Digraph n :=
  @_root_.KStrongThresholdCert.Digraph.mk

example : ∀ {n : _root_.Nat}, _root_.KStrongThresholdCert.Digraph n → _root_.Fin n → _root_.Fin n → _root_.Bool :=
  @_root_.KStrongThresholdCert.Digraph.arc

example : ∀ {n : _root_.Nat} (D : _root_.KStrongThresholdCert.Digraph n) (v : _root_.Fin n), D.arc v v = _root_.Bool.false :=
  @_root_.KStrongThresholdCert.Digraph.loopless

example {n : _root_.Nat} (a : _root_.Fin n → _root_.Fin n → _root_.Bool)
    (h : ∀ v : _root_.Fin n, a v v = _root_.Bool.false) :
    (_root_.KStrongThresholdCert.Digraph.mk a h).arc = a := rfl

universe u in
noncomputable example :
    ∀ {n : _root_.Nat} {motive : _root_.KStrongThresholdCert.Digraph n → Sort u},
      ((arc : _root_.Fin n → _root_.Fin n → _root_.Bool) →
        (loopless : ∀ v : _root_.Fin n, arc v v = _root_.Bool.false) →
        motive (_root_.KStrongThresholdCert.Digraph.mk arc loopless)) →
      (t : _root_.KStrongThresholdCert.Digraph n) → motive t :=
  @_root_.KStrongThresholdCert.Digraph.rec.{u}

-- Exact definitional pinning of `countFin`, `outDeg`, and `inDeg` against explicit
-- core-library implementations (prevents e.g. replacing `outDeg` with digon-only degree)
example {n : _root_.Nat} (p : _root_.Fin n → _root_.Bool) :
    _root_.KStrongThresholdCert.countFin p = _root_.List.countP p (_root_.List.finRange n) := rfl

example {n : _root_.Nat} (D : _root_.KStrongThresholdCert.Digraph n) (v : _root_.Fin n) :
    _root_.KStrongThresholdCert.outDeg D v = _root_.List.countP (fun w => D.arc v w) (_root_.List.finRange n) := rfl

example {n : _root_.Nat} (D : _root_.KStrongThresholdCert.Digraph n) (v : _root_.Fin n) :
    _root_.KStrongThresholdCert.inDeg D v = _root_.List.countP (fun w => D.arc w v) (_root_.List.finRange n) := rfl

-- Exact pinning of `ReachAvoiding` inductive type (type, constructors, and recursor;
-- prevents adding any extra or trivially true constructor to `ReachAvoiding`)
example : {n : _root_.Nat} → _root_.KStrongThresholdCert.Digraph n → (_root_.Fin n → _root_.Bool) →
    _root_.Fin n → _root_.Fin n → Prop :=
  @_root_.KStrongThresholdCert.ReachAvoiding

example :
    ∀ {n : _root_.Nat} {D : _root_.KStrongThresholdCert.Digraph n} {S : _root_.Fin n → _root_.Bool} {u : _root_.Fin n},
      S u = _root_.Bool.false → _root_.KStrongThresholdCert.ReachAvoiding D S u u :=
  @_root_.KStrongThresholdCert.ReachAvoiding.refl

example :
    ∀ {n : _root_.Nat} {D : _root_.KStrongThresholdCert.Digraph n} {S : _root_.Fin n → _root_.Bool}
      {u v w : _root_.Fin n},
      S u = _root_.Bool.false → D.arc u v = _root_.Bool.true →
      _root_.KStrongThresholdCert.ReachAvoiding D S v w → _root_.KStrongThresholdCert.ReachAvoiding D S u w :=
  @_root_.KStrongThresholdCert.ReachAvoiding.step

example :
    ∀ {n : _root_.Nat} {D : _root_.KStrongThresholdCert.Digraph n} {S : _root_.Fin n → _root_.Bool}
      {motive : (a b : _root_.Fin n) → _root_.KStrongThresholdCert.ReachAvoiding D S a b → Prop},
      (∀ {u : _root_.Fin n} (hu : S u = _root_.Bool.false),
        motive u u (_root_.KStrongThresholdCert.ReachAvoiding.refl hu)) →
      (∀ {u v w : _root_.Fin n} (hu : S u = _root_.Bool.false) (huv : D.arc u v = _root_.Bool.true)
         (hvw : _root_.KStrongThresholdCert.ReachAvoiding D S v w), motive v w hvw →
         motive u w (_root_.KStrongThresholdCert.ReachAvoiding.step hu huv hvw)) →
      ∀ {a b : _root_.Fin n} (t : _root_.KStrongThresholdCert.ReachAvoiding D S a b), motive a b t :=
  @_root_.KStrongThresholdCert.ReachAvoiding.rec

-- Literal definitional checks for core graph-theoretic predicates
example {n : _root_.Nat} (D : _root_.KStrongThresholdCert.Digraph n) (d : _root_.Nat) :
    _root_.KStrongThresholdCert.HasMinSemiDeg D d =
      (∀ v : _root_.Fin n, d ≤ _root_.KStrongThresholdCert.outDeg D v ∧ d ≤ _root_.KStrongThresholdCert.inDeg D v) := rfl

example {n : _root_.Nat} (T : _root_.KStrongThresholdCert.Digraph n) :
    _root_.KStrongThresholdCert.IsOriented T =
      (∀ u v : _root_.Fin n, ¬ (T.arc u v = _root_.Bool.true ∧ T.arc v u = _root_.Bool.true)) := rfl

example {n : _root_.Nat} (T D : _root_.KStrongThresholdCert.Digraph n) :
    _root_.KStrongThresholdCert.IsOrientation T D =
      (_root_.KStrongThresholdCert.IsOriented T ∧
       (∀ u v : _root_.Fin n, T.arc u v = _root_.Bool.true → D.arc u v = _root_.Bool.true) ∧
       (∀ u v : _root_.Fin n, D.arc u v = _root_.Bool.true → D.arc v u = _root_.Bool.false → T.arc u v = _root_.Bool.true) ∧
       (∀ u v : _root_.Fin n, D.arc u v = _root_.Bool.true → D.arc v u = _root_.Bool.true →
         T.arc u v = _root_.Bool.true ∨ T.arc v u = _root_.Bool.true)) := rfl

example {n : _root_.Nat} (D : _root_.KStrongThresholdCert.Digraph n) (k : _root_.Nat) :
    _root_.KStrongThresholdCert.IsKStrong D k =
      (k + 1 ≤ n ∧
       ∀ (S : _root_.Fin n → _root_.Bool), _root_.KStrongThresholdCert.countFin S < k →
         ∀ u v : _root_.Fin n, S u = _root_.Bool.false → S v = _root_.Bool.false →
           _root_.KStrongThresholdCert.ReachAvoiding D S u v) := rfl

-- Headline Theorem 1: Main Existence Theorem (exact sharp wall `3 * k + 1 ≤ n`, `n ≥ 10^9`)
example :
    ∀ (n k : _root_.Nat), 1000000000 ≤ n → 1 ≤ k → 3 * k + 1 ≤ n →
    ∀ (D : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.HasMinSemiDeg D ((n + k - 1) / 2) →
    ∃ (T : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.IsOrientation T D ∧ _root_.KStrongThresholdCert.IsKStrong T k :=
  _root_.KStrongThresholdCert.exact_k_strong_orientation_threshold

-- Headline Theorem 2a: Sharpness (`k + 2 ≤ n ≤ 3k`) with explicit symmetry
example :
    ∀ (n k : _root_.Nat), 1 ≤ k → k + 2 ≤ n → n ≤ 3 * k →
    ∃ (D : _root_.KStrongThresholdCert.Digraph n), (∀ u v : _root_.Fin n, D.arc u v = D.arc v u) ∧
      _root_.KStrongThresholdCert.HasMinSemiDeg D ((n + k - 1) / 2) ∧
      ∀ (T : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.IsOrientation T D → ¬ _root_.KStrongThresholdCert.IsKStrong T k :=
  _root_.KStrongThresholdCert.sharpness_counterexample

-- Headline Theorem 2b: Endpoint Sharpness (`n = k + 1`) with explicit symmetry
example :
    ∀ (k : _root_.Nat), 1 ≤ k →
    ∃ (D : _root_.KStrongThresholdCert.Digraph (k + 1)), (∀ u v : _root_.Fin (k + 1), D.arc u v = D.arc v u) ∧
      _root_.KStrongThresholdCert.HasMinSemiDeg D ((k + 1 + k - 1) / 2) ∧
      ∀ (T : _root_.KStrongThresholdCert.Digraph (k + 1)), _root_.KStrongThresholdCert.IsOrientation T D → ¬ _root_.KStrongThresholdCert.IsKStrong T k :=
  _root_.KStrongThresholdCert.sharpness_endpoint

-- Headline Theorem 2c: Complete Unconditional Sharpness (`k + 1 ≤ n ≤ 3k`) with explicit symmetry
example :
    ∀ (n k : _root_.Nat), 1 ≤ k → k + 1 ≤ n → n ≤ 3 * k →
    ∃ (D : _root_.KStrongThresholdCert.Digraph n), (∀ u v : _root_.Fin n, D.arc u v = D.arc v u) ∧
      _root_.KStrongThresholdCert.HasMinSemiDeg D ((n + k - 1) / 2) ∧
      ∀ (T : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.IsOrientation T D → ¬ _root_.KStrongThresholdCert.IsKStrong T k :=
  _root_.KStrongThresholdCert.sharpness_counterexample_full

-- Headline Theorem 3: Exact Sharp Threshold Dichotomy at `n = 3k + 1` with explicit symmetry
example :
    ∀ (n k : _root_.Nat), 1000000000 ≤ n → 1 ≤ k → k + 1 ≤ n →
    (3 * k + 1 ≤ n →
      ∀ (D : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.HasMinSemiDeg D ((n + k - 1) / 2) →
        ∃ (T : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.IsOrientation T D ∧ _root_.KStrongThresholdCert.IsKStrong T k) ∧
    (n ≤ 3 * k →
      ∃ (D : _root_.KStrongThresholdCert.Digraph n), (∀ u v : _root_.Fin n, D.arc u v = D.arc v u) ∧
        _root_.KStrongThresholdCert.HasMinSemiDeg D ((n + k - 1) / 2) ∧
        ∀ (T : _root_.KStrongThresholdCert.Digraph n), _root_.KStrongThresholdCert.IsOrientation T D → ¬ _root_.KStrongThresholdCert.IsKStrong T k) :=
  _root_.KStrongThresholdCert.exact_sharp_threshold_dichotomy
