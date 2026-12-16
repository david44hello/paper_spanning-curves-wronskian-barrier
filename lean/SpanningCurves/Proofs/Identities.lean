-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Polynomial identities and the `b = 4` quartic

Proofs of the explicit identities of §4.1 and §5 and of the `b = 4` step of Appendix E.
-/

@[expose] public section

namespace SpanningCurves

open Polynomial Finset

/-- §4.1, `n = 6`. -/
theorem thm2_identity_n6_proved :
    (X ^ 9 + (1 - X) ^ 9 : ℤ[X]) =
      1 - 9 * (X * (1 - X)) + 27 * (X * (1 - X)) ^ 2 - 30 * (X * (1 - X)) ^ 3 +
        9 * (X * (1 - X)) ^ 4 := by
  ring

/-- §5, `n = 4`. -/
theorem thm4_identity_n4_proved :
    (X ^ 5 + (1 - X) ^ 5 : ℤ[X]) = 1 - 5 * (X * (1 - X)) + 5 * (X * (1 - X)) ^ 2 := by
  ring

/-- `w^4 - 64 w^2 + 432` has no integer zero. -/
theorem thm7_3_quartic_proved (w : ℤ) : w ^ 4 - 64 * w ^ 2 + 432 ≠ 0 := by
  intro h
  by_cases hw : 8 ≤ |w|
  · have h1 : (64 : ℤ) ≤ w ^ 2 := by
      have := mul_le_mul hw hw (by norm_num) (abs_nonneg w)
      nlinarith [sq_abs w]
    nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr h1)]
  · obtain ⟨h3, h4⟩ := abs_lt.mp (not_le.mp hw)
    interval_cases w <;> norm_num at h

/-- Coefficients of `(1 - X)^a`. -/
theorem coeff_one_sub_X_pow (a k : ℕ) :
    ((1 - X : ℤ[X]) ^ a).coeff k = (-1) ^ k * (a.choose k : ℤ) := by
  induction a generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ a ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ', pow_succ]
      push_cast
      ring

/-- Appendix E, `b = 4`: the `z^4`-coefficient of `(1 - z)^a (1 + z)^{12 - a}`. -/
theorem thm7_3_b4_coeff_proved (a : ℕ) (ha : a ≤ 12) :
    24 * ((1 - X) ^ a * (1 + X) ^ (12 - a) : ℤ[X]).coeff 4 =
        (12 - 2 * (a : ℤ)) ^ 4 - 64 * (12 - 2 * (a : ℤ)) ^ 2 + 360 ∧
      ((1 - X) ^ a * (1 + X) ^ (12 - a) : ℤ[X]).coeff 4 ≠ -3 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_sub_X_pow, coeff_one_add_X_pow, Finset.sum_range_succ,
    Finset.sum_range_zero]
  interval_cases a <;> decide

end SpanningCurves
