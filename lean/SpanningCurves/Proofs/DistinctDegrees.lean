-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial Wronskians with distinct degrees

Multiplying row `r` by `X ^ r` makes the degree bound in each column independent of the row.
The coefficient at the sum of those bounds is a Vandermonde determinant times the product
of the leading coefficients. The two copies of `j.choose 2` come from the sum of the row
indices and the minimum sum of the distinct gaps between `d` and the column degrees.
-/

@[expose] public section

namespace SpanningCurves

open Polynomial Finset

private theorem distinct_sum_lower (s : Finset ℕ) :
    s.card.choose 2 ≤ ∑ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsub : s ⊆ range a := fun b hb => mem_range.mpr (ha b hb)
    have hcard : s.card ≤ a := (card_le_card hsub).trans_eq (card_range a)
    rw [card_insert_of_notMem hnot, sum_insert hnot, Nat.choose_succ_succ' _ 1,
      Nat.choose_one_right]
    exact Nat.add_le_add hcard ih

private theorem distinct_sum_upper {j d : ℕ} (n : Fin j → ℕ)
    (hle : ∀ i, n i ≤ d) (hinj : Function.Injective n) :
    (∑ i, n i) + j.choose 2 ≤ j * d := by
  have hgaps : Function.Injective (fun i => d - n i) :=
    fun {a b} hab => hinj ((tsub_right_inj (hle a) (hle b)).mp hab)
  have h := distinct_sum_lower (univ.image (fun i => d - n i))
  rw [card_image_of_injective _ hgaps, card_univ, Fintype.card_fin, sum_image hgaps.injOn] at h
  calc
    _ ≤ (∑ i, n i) + ∑ i, (d - n i) := Nat.add_le_add_left h _
    _ = ∑ _i : Fin j, d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
    _ = _ := by simp

section

variable {k : Type*} [Field k] {j : ℕ}

private theorem distinct_coeff_prod (f : Fin j → k[X]) (n : Fin j → ℕ)
    (h : ∀ i, (f i).natDegree ≤ n i) (s : Finset (Fin j)) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : (∏ a ∈ s, f a).natDegree ≤ ∑ a ∈ s, n a :=
      (natDegree_prod_le s f).trans (sum_le_sum fun a _ => h a)
    rw [prod_insert hi, sum_insert hi, prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) hs, ih]

private theorem distinct_det_bounds (M : Matrix (Fin j) (Fin j) k[X]) (n : Fin j → ℕ)
    (h : ∀ r i, (M r i).natDegree ≤ n i) :
    M.det.natDegree ≤ ∑ i, n i ∧
    M.det.coeff (∑ i, n i) = (Matrix.of fun r i => (M r i).coeff (n i)).det := by
  constructor
  · rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_smul_le (Equiv.Perm.sign σ) (∏ i, M (σ i) i)).trans ?_
    exact (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => h (σ i) i)
  · rw [Matrix.det_apply, finsetSum_coeff, Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [coeff_smul, distinct_coeff_prod (fun i => M (σ i) i) n (fun i => h (σ i) i)]
    rfl

private theorem distinct_scaled_entry (p : k[X]) (r : ℕ) :
    (X ^ r * derivative^[r] p).natDegree ≤ p.natDegree ∧
    (X ^ r * derivative^[r] p).coeff p.natDegree =
      p.leadingCoeff * (descPochhammer k r).eval (p.natDegree : k) := by
  rw [descPochhammer_eval_eq_descFactorial]
  rcases le_or_gt r p.natDegree with hr | hr
  · constructor
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (natDegree_iterate_derivative p r) r).trans_eq
        (Nat.add_sub_of_le hr)
    · rw [coeff_X_pow_mul', ite_eq_left hr, coeff_iterate_derivative, Nat.sub_add_cancel hr,
        coeff_natDegree, nsmul_eq_mul, mul_comm]
  · simp [iterate_derivative_eq_zero hr, Nat.descFactorial_of_lt hr]

private theorem distinct_top_det [CharZero k] (g : Fin j → k[X])
    (hne : ∀ i, g i ≠ 0) (hinj : Function.Injective (fun i => (g i).natDegree)) :
    (Matrix.of fun r i : Fin j =>
      (X ^ (r : ℕ) * derivative^[(r : ℕ)] (g i)).coeff (g i).natDegree).det ≠ 0 := by
  let v : Fin j → k := fun i => ((g i).natDegree : k)
  let p : Fin j → k[X] := fun r => descPochhammer k r
  let A := Matrix.of fun i r => (p r).eval (v i)
  have hV : A.det ≠ 0 := by
    unfold A
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p
      (fun r => descPochhammer_natDegree k r) (fun r => monic_descPochhammer k r)]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hinj)
  simp_rw [(distinct_scaled_entry _ _).2]
  change (Matrix.of fun r i => (g i).leadingCoeff * A.transpose r i).det ≠ 0
  rw [Matrix.det_mul_row (fun i => (g i).leadingCoeff) A.transpose, Matrix.det_transpose]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hne i)) hV

end

/-- Nonzero polynomials of distinct degrees at most `d` in characteristic zero have a
nonzero Wronskian of degree at most `j * d - 2 * j.choose 2`. -/
theorem distinct_wronskian {k : Type*} [Field k] [CharZero k] {j d : ℕ} (g : Fin j → k[X])
    (hne : ∀ i, g i ≠ 0) (hle : ∀ i, (g i).natDegree ≤ d)
    (hinj : Function.Injective (fun i => (g i).natDegree)) :
    (Matrix.of fun (r i : Fin j) => derivative^[(r : ℕ)] (g i)).det ≠ 0 ∧
      (Matrix.of fun (r i : Fin j) => derivative^[(r : ℕ)] (g i)).det.natDegree +
        2 * j.choose 2 ≤ j * d := by
  let W := Matrix.of fun (r i : Fin j) => derivative^[(r : ℕ)] (g i)
  let n := fun i => (g i).natDegree
  let M := Matrix.of fun r i : Fin j => X ^ (r : ℕ) * W r i
  have hrows : (∑ r : Fin j, (r : ℕ)) = j.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => r), sum_range_id, Nat.choose_two_right]
  have hscale : M.det = X ^ j.choose 2 * W.det := by
    unfold M
    rw [Matrix.det_mul_column (fun r : Fin j => X ^ (r : ℕ)) W,
      prod_pow_eq_pow_sum, hrows]
  obtain ⟨hdeg, hcoeff⟩ := distinct_det_bounds M n
    (fun r i => (distinct_scaled_entry (g i) r).1)
  have htop : M.det.coeff (∑ i, n i) ≠ 0 := hcoeff.trans_ne (distinct_top_det g hne hinj)
  have hw : W.det ≠ 0 := by
    intro hw
    apply htop
    rw [hscale, hw, mul_zero, coeff_zero]
  rw [hscale, natDegree_X_pow_mul _ hw] at hdeg
  refine ⟨hw, ?_⟩
  rw [two_mul, ← add_assoc]
  exact (Nat.add_le_add_right hdeg _).trans (distinct_sum_upper n hle hinj)

end SpanningCurves
