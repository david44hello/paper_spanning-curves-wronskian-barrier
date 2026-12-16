-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Reduction of polynomial Wronskians to distinct degrees

Whenever two columns have equal degree, subtract a scalar multiple
to cancel one leading coefficient. This strictly decreases the sum
of the degrees and leaves the Wronskian unchanged. -/

@[expose] public section
namespace SpanningCurves.Jets
open Polynomial Finset
variable {k : Type*} [Field k] {j : ℕ}

noncomputable def wr (g : Fin j → k[X]) : k[X] :=
  (Matrix.of fun (r i : Fin j) => derivative^[(r : ℕ)] (g i)).det

private theorem subtract_column (g : Fin j → k[X]) {i l : Fin j} (hil : i ≠ l) (c : k) :
    wr (Function.update g i (g i - c • g l)) = wr g := by
  let W := Matrix.of fun (r t : Fin j) => derivative^[(r : ℕ)] (g t)
  have h : (Matrix.of fun (r t : Fin j) =>
       derivative^[(r : ℕ)] (Function.update g i (g i - c • g l) t)) =
      W.updateCol i (fun r => W r i + (-C c) • W r l) := by
    ext r t
    by_cases ht : t = i
    · subst t
      simp [W, smul_eq_C_mul, iterate_derivative_C_mul, sub_eq_add_neg]
    · simp [W, ht]
  unfold wr
  rw [h, Matrix.det_updateCol_add_smul_self _ hil]

private theorem cancel_leading {g : Fin j → k[X]} (hli : LinearIndependent k g)
    {i l : Fin j} (hil : i ≠ l) (he : (g i).natDegree = (g l).natDegree) :
    ∃ c : k, LinearIndependent k (Function.update g i (g i - c • g l)) ∧
      (g i - c • g l).natDegree < (g i).natDegree := by
  let c := (g i).leadingCoeff / (g l).leadingCoeff
  have hli' : LinearIndependent k (Function.update g i (g i - c • g l)) := by
    refine hli.update _ _ ⟨1,one_mem _, Finsupp.single i 1 - Finsupp.single l c, ?_, ?_⟩
    · simp [hil.symm]
    · simp
  have hi := hli.ne_zero i
  have hl := hli.ne_zero l
  have hn : g i - c • g l ≠ 0 := by simpa using hli'.ne_zero i
  have hlc := leadingCoeff_ne_zero.mpr hl
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hi) hlc
  have hdeg : (g i).degree = (c • g l).degree := by
    rw [smul_eq_C_mul, degree_C_mul hc, degree_eq_natDegree hi, degree_eq_natDegree hl, he]
  have heq : (g i).leadingCoeff = (c • g l).leadingCoeff := by
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]
    exact (div_mul_cancel₀ _ hlc).symm
  have hlt := degree_sub_lt_left hdeg hi heq
  rw [degree_eq_natDegree hn, degree_eq_natDegree hi] at hlt
  exact ⟨c,hli',WithBot.coe_lt_coe.mp hlt⟩

theorem adapted {d : ℕ} (g : Fin j → k[X]) (hli : LinearIndependent k g)
    (hd : ∀ i, (g i).natDegree ≤ d) :
    ∃ u : Fin j → k[X], wr u = wr g ∧ (∀ i, u i ≠ 0) ∧
      (∀ i, (u i).natDegree ≤ d) ∧ Function.Injective (fun i => (u i).natDegree) := by
  classical
  by_cases h : Function.Injective (fun i => (g i).natDegree)
  · exact ⟨g,rfl,hli.ne_zero,hd,h⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,l,he,hil⟩ := h
  obtain ⟨c,hli',hlt⟩ := cancel_leading hli hil he
  let f := Function.update g i (g i - c • g l)
  have hle (t : Fin j) : (f t).natDegree ≤ (g t).natDegree := by
    by_cases ht : t = i
    · simpa [ht,f] using hlt.le
    · simp [ht,f]
  have hsum : ∑ t, (f t).natDegree < ∑ t, (g t).natDegree :=
    sum_lt_sum (fun t _ => hle t) ⟨i, mem_univ _, by simpa [f] using hlt⟩
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := adapted f hli' (fun i => (hle i).trans (hd i))
  exact ⟨u,hu.trans (subtract_column g hil c),h₁,h₂,h₃⟩
termination_by ∑ i, (g i).natDegree

end SpanningCurves.Jets
