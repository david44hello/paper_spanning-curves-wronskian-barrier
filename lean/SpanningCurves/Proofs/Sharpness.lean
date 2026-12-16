-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sharpness of Theorem 2 (paper §4.1)

* `thm2_sharp_expansion_proved`: with `z = t(1 - t)`, `t^(2n-3) + (1 - t)^(2n-3)` is a combination of
  `1, z, …, z^(n-2)` with all coefficients nonzero. The coefficients are those of the Lucas-type
  polynomials `L_0 = 2`, `L_1 = 1`, `L_{j+2} = L_{j+1} - z L_j`, for which `L_j(t(1-t)) = t^j + (1-t)^j`;
  the coefficient of `z^i` in `L_j` has sign `(-1)^i` for `2i ≤ j` and vanishes for `2i > j`.
* `thm2_equality_proved`: the binary forms `t^j`, `(s - t)^j`, `-a_i (t(s-t))^i s^(j-2i)`
  (`j = 2m + 1`, `0 ≤ i ≤ m`, `n = m + 2`) form a nondegenerate circuit with the three marks
  `[0:1], [1:1], [1:0]`.
-/

@[expose] public section

namespace SpanningCurves

open Finset
open scoped LinearAlgebra.Projectivization

/-! ## The expansion -/

section Expansion

open Polynomial

/-- Lucas-type polynomials: `lucasPoly j (t(1-t)) = t^j + (1-t)^j`. -/
noncomputable def lucasPoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => 1
  | j + 2 => lucasPoly (j + 1) - X * lucasPoly j

theorem lucasPoly_comp : ∀ j : ℕ, (lucasPoly j).comp (X * (1 - X)) = X ^ j + (1 - X) ^ j
  | 0 => by norm_num [lucasPoly]
  | 1 => by simp [lucasPoly]
  | j + 2 => by
      rw [lucasPoly, sub_comp, mul_comp, X_comp, lucasPoly_comp (j + 1), lucasPoly_comp j]
      ring

/-- Sign pattern of the coefficients of `lucasPoly j`. -/
theorem lucasPoly_coeff : ∀ j i : ℕ,
    (j < 2 * i → (lucasPoly j).coeff i = 0) ∧ (2 * i ≤ j → 0 < (-1) ^ i * (lucasPoly j).coeff i)
  | 0, 0 => by norm_num [lucasPoly]
  | 0, i + 1 => by
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp [lucasPoly, Polynomial.coeff_ofNat_succ]
  | 1, 0 => by norm_num [lucasPoly]
  | 1, i + 1 => by
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp [lucasPoly, Polynomial.coeff_one]
  | j + 2, 0 => by
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have := (lucasPoly_coeff (j + 1) 0).2 (by omega)
      simpa [lucasPoly, coeff_sub] using this
  | j + 2, i + 1 => by
      have hA := lucasPoly_coeff (j + 1) (i + 1)
      have hB := lucasPoly_coeff j i
      have hc : (lucasPoly (j + 2)).coeff (i + 1) =
          (lucasPoly (j + 1)).coeff (i + 1) - (lucasPoly j).coeff i := by
        rw [lucasPoly, coeff_sub, coeff_X_mul]
      rw [hc]
      refine ⟨fun h => by rw [hA.1 (by omega), hB.1 (by omega), sub_zero], fun h => ?_⟩
      have hB' := hB.2 (by omega)
      have hA' : 0 ≤ (-1 : ℤ) ^ (i + 1) * (lucasPoly (j + 1)).coeff (i + 1) := by
        by_cases hji : j + 1 < 2 * (i + 1)
        · rw [hA.1 hji, mul_zero]
        · exact (hA.2 (by omega)).le
      have hexp : (-1 : ℤ) ^ (i + 1) * ((lucasPoly (j + 1)).coeff (i + 1) - (lucasPoly j).coeff i) =
          (-1 : ℤ) ^ (i + 1) * (lucasPoly (j + 1)).coeff (i + 1) +
            (-1 : ℤ) ^ i * (lucasPoly j).coeff i := by ring
      rw [hexp]
      linarith

theorem lucasPoly_natDegree_lt (m : ℕ) : (lucasPoly (2 * m + 1)).natDegree < m + 1 := by
  have : (lucasPoly (2 * m + 1)).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact (lucasPoly_coeff _ N).1 (by omega)
  omega

/-- The expansion for `j = 2m + 1`. -/
theorem sharp_expansion_odd (m : ℕ) : ∃ a : ℕ → ℤ, (∀ i ≤ m, a i ≠ 0) ∧
    (X ^ (2 * m + 1) + (1 - X) ^ (2 * m + 1) : ℤ[X]) =
      ∑ i ∈ range (m + 1), C (a i) * (X * (1 - X)) ^ i := by
  refine ⟨fun i => (lucasPoly (2 * m + 1)).coeff i, fun i hi => ?_, ?_⟩
  · have := (lucasPoly_coeff (2 * m + 1) i).2 (by omega)
    intro h
    have h' : (lucasPoly (2 * m + 1)).coeff i = 0 := h
    rw [h', mul_zero] at this
    exact lt_irrefl _ this
  · rw [← lucasPoly_comp, comp, eval₂_eq_sum_range' C (lucasPoly_natDegree_lt m)]

theorem thm2_sharp_expansion_proved {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ → ℤ, (∀ i ≤ n - 2, a i ≠ 0) ∧
      (X ^ (2 * n - 3) + (1 - X) ^ (2 * n - 3) : ℤ[X]) =
        ∑ i ∈ range (n - 1), C (a i) * (X * (1 - X)) ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  have h3 : m + 2 - 2 = m := by omega
  rw [h1, h2, h3]
  exact sharp_expansion_odd m

end Expansion

/-! ## A tuple whose last `n` sections are linearly independent is a nondegenerate circuit -/

section General

variable {k : Type*} [Field k]

theorem P1Tuple.nondegenerate_and_circuit_of_linearIndependent {n d : ℕ} (T : P1Tuple k n d)
    (hli : LinearIndependent k (fun i : Fin n => T.f i.succ)) :
    T.Nondegenerate ∧ T.IsCircuit := by
  have hf0 : T.f 0 = -∑ i : Fin n, T.f i.succ := by
    have := T.sum_eq_zero
    rw [Fin.sum_univ_succ] at this
    exact eq_neg_of_add_eq_zero_left this
  constructor
  · intro S hS hSu hsum
    set e : Fin (n + 1) → k := fun x => if x ∈ S then 1 else 0 with he
    have hexp : ∑ x ∈ S, T.f x = ∑ i : Fin n, (e i.succ - e 0) • T.f i.succ := by
      have h1 : ∑ x ∈ S, T.f x = ∑ x, e x • T.f x := by
        simp only [he, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Fin.sum_univ_succ, hf0, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sub_smul]
      abel
    have hzero := (Fintype.linearIndependent_iff.mp hli) _ (hexp ▸ hsum)
    by_cases h0S : (0 : Fin (n + 1)) ∈ S
    · apply hSu
      ext x
      simp only [Finset.mem_univ, iff_true]
      induction x using Fin.cases with
      | zero => exact h0S
      | succ i =>
        by_contra hx
        have := hzero i
        simp [he, hx, h0S] at this
    · obtain ⟨x, hx⟩ := hS
      induction x using Fin.cases with
      | zero => exact h0S hx
      | succ i =>
        have := hzero i
        simp [he, hx, h0S] at this
  · unfold P1Tuple.IsCircuit
    have hspan : Submodule.span k (Set.range T.f) =
        Submodule.span k (Set.range (fun i : Fin n => T.f i.succ)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        induction x using Fin.cases with
        | zero =>
          rw [SetLike.mem_coe, hf0]
          exact Submodule.neg_mem _
            (Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩))
        | succ i => exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end General

/-! ## The sharp tuple -/

section Forms

variable {k : Type*} [Field k]

/-- `-a_i (t(s-t))^i s^(2(m-i)+1)` with `t = X 0`, `s = X 1`. -/
noncomputable def sharpG (a : ℕ → ℤ) (m i : ℕ) : MvPolynomial (Fin 2) k :=
  -(MvPolynomial.C (a i : k) *
    ((MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.X 0)) ^ i *
      MvPolynomial.X 1 ^ (2 * (m - i) + 1)))

/-- The tuple `t^(2m+1), (s-t)^(2m+1), sharpG a m 0, …, sharpG a m m`. -/
noncomputable def sharpF (a : ℕ → ℤ) (m : ℕ) : Fin (m + 2 + 1) → MvPolynomial (Fin 2) k :=
  Matrix.vecCons (MvPolynomial.X 0 ^ (2 * m + 1))
    (Matrix.vecCons ((MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m + 1))
      (fun i : Fin (m + 1) => sharpG a m i))

theorem sharpG_homog (a : ℕ → ℤ) {m i : ℕ} (hi : i ≤ m) :
    (sharpG (k := k) a m i).IsHomogeneous (2 * m + 1) := by
  have h := ((((MvPolynomial.isHomogeneous_X k (0 : Fin 2)).mul
      ((MvPolynomial.isHomogeneous_X k (1 : Fin 2)).sub
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2)))).pow i).mul
      ((MvPolynomial.isHomogeneous_X k (1 : Fin 2)).pow (2 * (m - i) + 1))).C_mul (a i : k)
  have hd : (1 + 1) * i + 1 * (2 * (m - i) + 1) = 2 * m + 1 := by omega
  rw [hd] at h
  exact h.neg

theorem sharpF_homog (a : ℕ → ℤ) (m : ℕ) (x : Fin (m + 2 + 1)) :
    (sharpF (k := k) a m x).IsHomogeneous (2 * m + 1) := by
  induction x using Fin.cases with
  | zero => exact MvPolynomial.isHomogeneous_X_pow _ _
  | succ x =>
    induction x using Fin.cases with
    | zero =>
      have h := ((MvPolynomial.isHomogeneous_X k (1 : Fin 2)).sub
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2))).pow (2 * m + 1)
      rw [one_mul] at h
      simpa [sharpF] using h
    | succ i =>
      simpa [sharpF] using sharpG_homog (k := k) a (Nat.lt_succ_iff.mp i.isLt)

/-- The homogenized expansion: `t^j + (s-t)^j + ∑ sharpG = 0`. -/
theorem sharp_form_identity [CharZero k] (a : ℕ → ℤ) (m : ℕ)
    (hexp : (Polynomial.X ^ (2 * m + 1) + (1 - Polynomial.X) ^ (2 * m + 1) : Polynomial ℤ) =
      ∑ i ∈ range (m + 1), Polynomial.C (a i) * (Polynomial.X * (1 - Polynomial.X)) ^ i) :
    (MvPolynomial.X 0 ^ (2 * m + 1) + (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m + 1) :
        MvPolynomial (Fin 2) k) + ∑ i ∈ range (m + 1), sharpG a m i = 0 := by
  apply MvPolynomial.funext
  intro x
  simp only [sharpG, map_add, map_sum, map_pow, map_sub, map_neg, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, map_zero]
  rcases eq_or_ne (x 1) 0 with h1 | h1
  · have hz : ∀ i : ℕ, (0 : k) ^ (2 * (m - i) + 1) = 0 := fun i => zero_pow (Nat.succ_ne_zero _)
    simp [h1, hz, Odd.neg_pow (⟨m, rfl⟩ : Odd (2 * m + 1))]
  · obtain ⟨y, hy⟩ : ∃ y, x 0 = y * x 1 := ⟨x 0 / x 1, (div_mul_cancel₀ _ h1).symm⟩
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom k) y) hexp
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at hev
    simp only [eq_intCast] at hev
    have hterm : ∀ i ∈ range (m + 1),
        -((a i : k) * ((y * x 1 * (x 1 - y * x 1)) ^ i * x 1 ^ (2 * (m - i) + 1))) =
          -((a i : k) * (y * (1 - y)) ^ i) * x 1 ^ (2 * m + 1) := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : x 1 ^ (2 * i) * x 1 ^ (2 * (m - i) + 1) = x 1 ^ (2 * m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [show y * x 1 * (x 1 - y * x 1) = y * (1 - y) * x 1 ^ 2 by ring, mul_pow, ← pow_mul,
        ← hpow]
      ring
    have hlhs : (y * x 1) ^ (2 * m + 1) + (x 1 - y * x 1) ^ (2 * m + 1) =
        (y ^ (2 * m + 1) + (1 - y) ^ (2 * m + 1)) * x 1 ^ (2 * m + 1) := by
      rw [show x 1 - y * x 1 = (1 - y) * x 1 by ring, mul_pow, mul_pow, add_mul]
    rw [hy, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hlhs, hev, Finset.sum_neg_distrib]
    ring

theorem sharpF_sum (a : ℕ → ℤ) (m : ℕ) :
    ∑ x, sharpF (k := k) a m x =
      (MvPolynomial.X 0 ^ (2 * m + 1) + (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (2 * m + 1) :
        MvPolynomial (Fin 2) k) + ∑ i ∈ range (m + 1), sharpG a m i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range (fun i => sharpG a m i)]
  simp only [sharpF, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- Where the tuple vanishes: `v₀ = 0`, `v₁ = v₀`, or `v₁ = 0`. -/
theorem sharpF_exists_eval_eq_zero_iff [CharZero k] (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ i ≤ m, a i ≠ 0) (v : Fin 2 → k) :
    (∃ x, MvPolynomial.eval v (sharpF a m x) = 0) ↔ (v 0 = 0 ∨ v 1 = v 0 ∨ v 1 = 0) := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using Fin.cases with
    | zero =>
      simp only [sharpF, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X] at hx
      exact Or.inl (eq_zero_of_pow_eq_zero hx)
    | succ x =>
      induction x using Fin.cases with
      | zero =>
        simp only [sharpF, Matrix.cons_val_zero, Matrix.cons_val_succ, map_pow, map_sub,
          MvPolynomial.eval_X] at hx
        exact Or.inr (Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)))
      | succ i =>
        simp only [sharpF, sharpG, Matrix.cons_val_succ, map_neg, map_mul, map_pow, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at hx
        rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at hx
        rcases hx with h | h | h
        · exact absurd h (Int.cast_ne_zero.mpr (ha i (Nat.lt_succ_iff.mp i.isLt)))
        · rcases mul_eq_zero.mp (eq_zero_of_pow_eq_zero h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
        · exact Or.inr (Or.inr (eq_zero_of_pow_eq_zero h))
  · rintro (h | h | h)
    · refine ⟨0, ?_⟩
      simp [sharpF, h]
    · refine ⟨(0 : Fin (m + 2)).succ, ?_⟩
      simp [sharpF, h]
    · refine ⟨(0 : Fin (m + 1)).succ.succ, ?_⟩
      simp [sharpF, sharpG, h]

theorem sharpF_ne_zero [CharZero k] (a : ℕ → ℤ) (m : ℕ) (ha : ∀ i ≤ m, a i ≠ 0)
    (x : Fin (m + 2 + 1)) : sharpF (k := k) a m x ≠ 0 := by
  intro hx
  have hv : ¬ ((![1, 2] : Fin 2 → k) 0 = 0 ∨ (![1, 2] : Fin 2 → k) 1 = (![1, 2] : Fin 2 → k) 0 ∨
      (![1, 2] : Fin 2 → k) 1 = 0) := by
    norm_num
  exact hv ((sharpF_exists_eval_eq_zero_iff a m ha _).mp ⟨x, by rw [hx, map_zero]⟩)

theorem sharpF_no_common_zero (a : ℕ → ℤ) (m : ℕ) (p : ℙ k (Fin 2 → k)) :
    ∃ x, ¬ VanishesAt (sharpF (k := k) a m x) p := by
  by_cases h0 : p.rep 0 = 0
  · have h1 : p.rep 1 ≠ 0 := by
      intro h1
      apply p.rep_nonzero
      funext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨(0 : Fin (m + 2)).succ, ?_⟩
    simp [VanishesAt, sharpF, h0, h1]
  · refine ⟨0, ?_⟩
    simp [VanishesAt, sharpF, h0]

/-- The sharp tuple. -/
noncomputable def sharpTuple [CharZero k] (a : ℕ → ℤ) (m : ℕ) (ha : ∀ i ≤ m, a i ≠ 0)
    (hexp : (Polynomial.X ^ (2 * m + 1) + (1 - Polynomial.X) ^ (2 * m + 1) : Polynomial ℤ) =
      ∑ i ∈ range (m + 1), Polynomial.C (a i) * (Polynomial.X * (1 - Polynomial.X)) ^ i) :
    P1Tuple k (m + 2) (2 * m + 1) where
  f := sharpF a m
  homog := sharpF_homog a m
  ne_zero := sharpF_ne_zero a m ha
  sum_eq_zero := by rw [sharpF_sum]; exact sharp_form_identity a m hexp
  no_common_zero := sharpF_no_common_zero a m

theorem sharpF_succ_linearIndependent [CharZero k] (a : ℕ → ℤ) (m : ℕ) (ha : ∀ i ≤ m, a i ≠ 0) :
    LinearIndependent k (fun i : Fin (m + 2) => sharpF (k := k) a m i.succ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [sharpF, Matrix.cons_val_succ, Matrix.cons_val_zero] at hc
  have hz : ∀ i : ℕ, (0 : k) ^ (2 * (m - i) + 1) = 0 := fun i => zero_pow (Nat.succ_ne_zero _)
  -- evaluate at `[1:0]`: only `(s - t)^j` survives
  have h0 : c 0 = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → k)) hc
    simpa [sharpG, MvPolynomial.smul_eval, hz, Odd.neg_pow (⟨m, rfl⟩ : Odd (2 * m + 1))] using h
  have hrest : ∑ i : Fin (m + 1), c i.succ • sharpG (k := k) a m i = 0 := by
    rw [h0, zero_smul, zero_add] at hc
    exact hc
  -- dehomogenize at `s = 1`: a polynomial in `z = t(1-t)` vanishes
  set Q : Polynomial k := ∑ i : Fin (m + 1),
    Polynomial.C (c i.succ * (a i : k)) * Polynomial.X ^ (i : ℕ) with hQ
  have key : ∀ y : k, ∑ i : Fin (m + 1), c i.succ * (a i : k) * (y * (1 - y)) ^ (i : ℕ) = 0 := by
    intro y
    have h := congrArg (MvPolynomial.eval (![y, 1] : Fin 2 → k)) hrest
    simp only [map_sum, MvPolynomial.smul_eval, sharpG, map_neg, map_mul, MvPolynomial.eval_C,
      map_pow, map_sub, MvPolynomial.eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hQcomp : Q.comp (Polynomial.X * (1 - Polynomial.X)) = 0 := by
    apply Polynomial.funext
    intro y
    simpa [hQ, Polynomial.eval_finsetSum, Polynomial.eval_comp] using key y
  have hq : ¬ ((Polynomial.X * (1 - Polynomial.X) : Polynomial k) =
      Polynomial.C ((Polynomial.X * (1 - Polynomial.X) : Polynomial k).coeff 0)) := by
    intro h
    have h2 := congrArg (Polynomial.eval (2 : k)) h
    have h0' := congrArg (Polynomial.eval (0 : k)) h
    rw [Polynomial.eval_C] at h2 h0'
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one] at h2 h0'
    have := h2.trans h0'.symm
    norm_num at this
  have hQ0 : Q = 0 := by
    rcases Polynomial.comp_eq_zero_iff.mp hQcomp with h | h
    · exact h
    · exact absurd h.2 hq
  have hcoeff : ∀ i : Fin (m + 1), c i.succ * (a i : k) = 0 := by
    intro i
    have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) hQ0
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Polynomial.coeff_zero] at this
    exact this
  intro i
  induction i using Fin.cases with
  | zero => exact h0
  | succ i =>
    have hai : (a i : k) ≠ 0 := Int.cast_ne_zero.mpr (ha i (Nat.lt_succ_iff.mp i.isLt))
    exact (mul_eq_zero.mp (hcoeff i)).resolve_right hai

/-! ### The three marks -/

theorem mk_eq_mk_cross {x y x' y' : k} (h : (![x, y] : Fin 2 → k) ≠ 0)
    (h' : (![x', y'] : Fin 2 → k) ≠ 0)
    (heq : Projectivization.mk k ![x, y] h = Projectivization.mk k ![x', y'] h') :
    x * y' = x' * y := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ h h').mp heq
  have hx := congrFun hc 0
  have hy := congrFun hc 1
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at hx hy
  rw [← hx, ← hy]
  ring

theorem sharpTuple_marks_ncard [CharZero k] (a : ℕ → ℤ) (m : ℕ) (ha : ∀ i ≤ m, a i ≠ 0)
    (hexp : (Polynomial.X ^ (2 * m + 1) + (1 - Polynomial.X) ^ (2 * m + 1) : Polynomial ℤ) =
      ∑ i ∈ range (m + 1), Polynomial.C (a i) * (Polynomial.X * (1 - Polynomial.X)) ^ i) :
    (sharpTuple (k := k) a m ha hexp).marks.ncard = 3 := by
  have h01 : (![0, 1] : Fin 2 → k) ≠ 0 := fun h => by simpa using congrFun h 1
  have h11 : (![1, 1] : Fin 2 → k) ≠ 0 := fun h => by simpa using congrFun h 1
  have h10 : (![1, 0] : Fin 2 → k) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [Set.ncard_eq_three]
  refine ⟨Projectivization.mk k ![0, 1] h01, Projectivization.mk k ![1, 1] h11,
    Projectivization.mk k ![1, 0] h10, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := mk_eq_mk_cross _ _ h
    norm_num at this
  · have := mk_eq_mk_cross _ _ h
    norm_num at this
  · have := mk_eq_mk_cross _ _ h
    norm_num at this
  · ext p
    simp only [P1Tuple.marks, sharpTuple, VanishesAt, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rw [sharpF_exists_eval_eq_zero_iff a m ha]
    constructor
    · intro hp
      have hrep : p = Projectivization.mk k p.rep p.rep_nonzero := (Projectivization.mk_rep p).symm
      rcases hp with h | h | h
      · left
        rw [hrep, Projectivization.mk_eq_mk_iff']
        exact ⟨p.rep 1, by funext i; fin_cases i <;> simp [h]⟩
      · right; left
        rw [hrep, Projectivization.mk_eq_mk_iff']
        exact ⟨p.rep 0, by funext i; fin_cases i <;> simp [h]⟩
      · right; right
        rw [hrep, Projectivization.mk_eq_mk_iff']
        exact ⟨p.rep 0, by funext i; fin_cases i <;> simp [h]⟩
    · rintro (rfl | rfl | rfl)
      · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _ h01
        left
        rw [← hc]
        simp
      · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _ h11
        right; left
        rw [← hc]
        simp
      · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k _ h10
        right; right
        rw [← hc]
        simp

theorem exists_sharp_tuple [CharZero k] (m : ℕ) :
    ∃ T : P1Tuple k (m + 2) (2 * m + 1), T.Nondegenerate ∧ T.IsCircuit ∧ T.marks.ncard = 3 := by
  obtain ⟨a, ha, hexp⟩ := sharp_expansion_odd m
  obtain ⟨hnd, hcirc⟩ := (sharpTuple (k := k) a m ha hexp).nondegenerate_and_circuit_of_linearIndependent
    (sharpF_succ_linearIndependent a m ha)
  exact ⟨sharpTuple a m ha hexp, hnd, hcirc, sharpTuple_marks_ncard a m ha hexp⟩

end Forms

theorem thm2_equality_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ T : P1Tuple k n (2 * n - 3), T.Nondegenerate ∧ T.IsCircuit ∧ T.marks.ncard = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [h]
  exact exists_sharp_tuple m

end SpanningCurves
