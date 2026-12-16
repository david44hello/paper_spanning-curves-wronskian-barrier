-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Proofs.NewtonGrid
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Factoring a polynomial in the hyperplane ideal

Eliminate the last variable, then remove the common monomial of the quotient.
The monomial acts on supports by translation, so removing it preserves the
number of terms and passes indecomposability to the remaining factor.
-/

@[expose] public section

namespace SpanningCurves.LP

open MvPolynomial

private lemma linear_dvd (P : MvPolynomial (Fin 3) ℝ) (hI : LPIdeal P) :
    X 0 + X 1 + X 2 ∣ P := by
  let f : Fin 3 → MvPolynomial (Fin 3) ℝ :=
    fun i => if i = 2 then -(X 0 + X 1) else X i
  have hzero : aeval f P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    change aeval x (aeval f P) = (0 : ℝ)
    rw [comp_aeval_apply]
    apply hI.2
    simp [f]
  have hx (i : Fin 3) : X 0 + X 1 + X 2 ∣ X i - f i := by
    by_cases hi : i = 2
    · subst i
      simp only [f, ite_true, sub_neg_eq_add]
      rw [add_comm (X 2)]
    · simp [f, hi]
  suffices h : X 0 + X 1 + X 2 ∣ P - aeval f P by
    rwa [hzero, sub_zero] at h
  clear hzero hI
  induction P using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact dvd_mul_sub_mul hp (hx i)

private lemma component_mul {A : MvPolynomial (Fin 3) ℝ} {a : ℕ}
    (hA : A.IsHomogeneous a) (B : MvPolynomial (Fin 3) ℝ) (n : ℕ) :
    homogeneousComponent (a + n) (A * B) = A * homogeneousComponent n B := by
  induction B using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : (monomial m c).IsHomogeneous m.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hA.mul hm), homogeneousComponent_of_mem hm]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, mul_add, hp, hq]

private lemma homogeneous_right {A B : MvPolynomial (Fin 3) ℝ} {a d : ℕ}
    (hA : A.IsHomogeneous a) (h : (A * B).IsHomogeneous d) (hne : A * B ≠ 0) :
    B.IsHomogeneous B.totalDegree := by
  have hA0 := left_ne_zero_of_mul hne
  have hd : d = a + B.totalDegree := by
    rw [← h.totalDegree hne, totalDegree_mul_of_isDomain hA0 (right_ne_zero_of_mul hne),
      hA.totalDegree hA0]
  subst d
  have heq := homogeneousComponent_eq_self h
  rw [component_mul hA] at heq
  simpa only [mul_left_cancel₀ hA0 heq] using homogeneousComponent_isHomogeneous B.totalDegree B

private lemma support_shift (α : Fin 3 →₀ ℕ) (B : MvPolynomial (Fin 3) ℝ) :
    (monomial α 1 * B).support = B.support.map (addLeftEmbedding α) :=
  AddMonoidAlgebra.support_coeff_single_mul B 1 (by simp) α

private lemma remove_monomial (B : MvPolynomial (Fin 3) ℝ) (hne : B ≠ 0) :
    ∃ (α : Fin 3 →₀ ℕ) (Q : MvPolynomial (Fin 3) ℝ),
      B = monomial α 1 * Q ∧ ∀ r : Fin 3, ∃ m ∈ Q.support, m r = 0 := by
  have hs := support_nonempty.mpr hne
  let α : Fin 3 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun r => B.support.inf' hs (fun m => m r)
  have hdvd : monomial α 1 ∣ B := by
    rw [B.as_sum]
    apply Finset.dvd_sum
    intro m hm
    exact monomial_dvd_monomial.mpr
      ⟨Or.inr (fun r => Finset.inf'_le (fun e => e r) hm), one_dvd _⟩
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨α, Q, hQ, fun r => ?_⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun m => m r)
  change α r = m r at hmin
  rw [hQ, support_shift] at hm
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hm
  refine ⟨b, hb, ?_⟩
  simpa only [addLeftEmbedding_apply, Finsupp.add_apply, left_eq_add] using hmin

private lemma shift_ideal (α : Fin 3 →₀ ℕ) {B : MvPolynomial (Fin 3) ℝ}
    (h : LPIdeal B) : LPIdeal (monomial α 1 * B) := by
  obtain ⟨⟨b, hb⟩, he⟩ := h
  refine ⟨⟨α.degree + b, (isHomogeneous_monomial 1 rfl).mul hb⟩, fun x hx => ?_⟩
  rw [map_mul, he x hx, mul_zero]

private lemma indecomposable_of_shift (α : Fin 3 →₀ ℕ) {R : MvPolynomial (Fin 3) ℝ}
    (hi : LPIndecomposable (monomial α 1 * R)) : LPIndecomposable R := by
  rintro ⟨A, B, hA, hB, ha, hb, hdisj, rfl⟩
  have hα : (monomial α (1 : ℝ)) ≠ 0 := monomial_eq_zero.not.mpr one_ne_zero
  apply hi
  refine ⟨_, _, shift_ideal α hA, shift_ideal α hB, mul_ne_zero hα ha, mul_ne_zero hα hb,
    ?_, mul_add _ _ _⟩
  rwa [support_shift, support_shift, Finset.disjoint_map]

/-- Factor a nonzero indecomposable polynomial in the hyperplane ideal, removing
the monomial common to all terms of the homogeneous quotient. -/
theorem lp_factor (P : MvPolynomial (Fin 3) ℝ) (hI : LPIdeal P) (hne : P ≠ 0)
    (hi : LPIndecomposable P) :
    ∃ (α : Fin 3 →₀ ℕ) (R Q : MvPolynomial (Fin 3) ℝ) (n : ℕ),
      P = monomial α 1 * R ∧ R.totalDegree ≤ n + 1 ∧ R.support.card ≤ P.support.card ∧
      LPIndecomposable R ∧ R = (X 0 + X 1 + X 2) * Q ∧ Q.IsHomogeneous n ∧
      (∀ r : Fin 3, ∃ m ∈ Q.support, m r = 0) := by
  obtain ⟨B, hB⟩ := linear_dvd P hI
  obtain ⟨α, Q, hdiv, hmin⟩ := remove_monomial B (right_ne_zero_of_mul (hB ▸ hne))
  let L : MvPolynomial (Fin 3) ℝ := X 0 + X 1 + X 2
  have hL : L.IsHomogeneous 1 :=
    ((isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)).add (isHomogeneous_X ℝ 2)
  have hP : P = monomial α 1 * (L * Q) := by
    rw [hB, hdiv, mul_left_comm]
  have hQ : Q.IsHomogeneous Q.totalDegree := by
    obtain ⟨d, hd⟩ := hI.1
    rw [hP, ← mul_assoc] at hd hne
    exact homogeneous_right ((isHomogeneous_monomial 1 rfl).mul hL) hd hne
  refine ⟨α, L * Q, Q, Q.totalDegree, hP, ?_, ?_, ?_, rfl, hQ, hmin⟩
  · rw [add_comm]
    exact (hL.mul hQ).totalDegree_le
  · rw [hP, support_shift, Finset.card_map]
  · rw [hP] at hi
    exact indecomposable_of_shift α hi

end SpanningCurves.LP
