-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.WronskianBasis
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! # Local orders and the global Wronskian estimate on an affine chart -/

@[expose] public section
namespace SpanningCurves.Jets
open Finset Polynomial
variable {k : Type*} [Field k] {j : ℕ}

/-- One column of a determinant may be replaced by the sum of the columns. -/
private theorem wr_sum (g : Fin j → k[X]) (i : Fin j) :
    wr (Function.update g i (∑ q, g q)) = wr g := by
  let W := Matrix.of fun (r t : Fin j) => derivative^[(r : ℕ)] (g t)
  have he : (Matrix.of fun (r t : Fin j) =>
        derivative^[(r : ℕ)] (Function.update g i (∑ q, g q) t)) =
      W.updateCol i (fun r => ∑ t, (fun _ : Fin j => (1 : k[X])) t • W r t) := by
    ext r t
    by_cases ht : t = i
    · subst t
      simp [W, iterate_derivative_sum]
    · simp [ht, W]
  unfold wr
  rw [he, Matrix.det_updateCol_sum, one_smul]

/-- In each term of the determinant the sum of the numbers of derivatives
is the same. This gives the uniform bound on the order lost by differentiating. -/
private theorem wr_dvd (g : Fin j → k[X]) (a : k) (e : Fin j → ℕ)
    (h : ∀ i, (X - C a) ^ e i ∣ g i) :
    (X - C a) ^ ((∑ i, e i) - j.choose 2) ∣ wr g := by
  rw [wr, Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => Dvd.dvd.mul_left ?_ _
  let remaining (i : Fin j) := e i - (σ i).val
  have hsum : ∑ i, (σ i).val = j.choose 2 := by
    rw [Equiv.sum_comp σ (fun i : Fin j => i.val),
        Fin.sum_univ_eq_sum_range (fun i => i) j, sum_range_id, Nat.choose_two_right]
  have hr : (∑ i, e i) - j.choose 2 ≤ ∑ i, remaining i := by
    rw [Nat.sub_le_iff_le_add, ← hsum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold remaining; omega
  refine dvd_trans (pow_dvd_pow _ hr) ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ =>
    pow_sub_dvd_iterate_derivative_of_pow_dvd _ (h i)

/-- At a mark, cancellation against the complementary subsum gains
its minimum order. The replaced unit column costs no original order. -/
theorem contact (g : Fin j → k[X]) (hw : wr g ≠ 0) (a : k) (e : Fin j → ℕ) (m : ℕ)
    (h : ∀ i, (X - C a) ^ e i ∣ g i)
    (hs : (X - C a) ^ m ∣ ∑ i, g i) (hu : 0 < m → ∃ i, e i = 0) :
    (∑ i, e i) + m ≤ (wr g).rootMultiplicity a + j.choose 2 := by
  rw [← Nat.sub_le_iff_le_add, le_rootMultiplicity_iff hw]
  by_cases hm : m = 0
  · rw [hm, add_zero]
    exact wr_dvd g a e h
  obtain ⟨l,hl⟩ := hu (Nat.pos_of_ne_zero hm)
  let e' := Function.update e l m
  have he : ∑ i, e' i = (∑ i, e i) + m := by
    rw [← sum_erase_add _ _ (mem_univ l), ← sum_erase_add _ e (mem_univ l), hl, add_zero]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi =>
      Function.update_of_ne (mem_erase.mp hi).1 _ _) (Function.update_self ..)
  rw [← he, ← wr_sum g l]
  apply wr_dvd
  intro i
  by_cases hi : i = l
  · subst i
    simpa [e'] using hs
  · simpa [hi,e'] using h i

/-- Count zeros of a polynomial at a finite collection of distinct points. -/
private theorem count_roots_le {P : Type*} [Fintype P] {z : P → k} (hz : Function.Injective z)
    (w : k[X]) : (∑ p, w.rootMultiplicity (z p)) ≤ w.natDegree := by
  classical
  let U := univ.image z
  calc
    _ = ∑ a ∈ U, w.roots.count a := by
      rw [show U = univ.image z from rfl, sum_image hz.injOn]
      simp only [count_roots]
    _ ≤ ∑ a ∈ U ∪ w.roots.toFinset, w.roots.count a :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = w.roots.card :=
      Multiset.sum_count_eq_card (fun _ ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' w

/-- Summing the local estimates cancels all `j*d` orders of the input
columns. The degree drop in the determinant contributes the two missing
copies of the triangular number. -/
theorem sum_contact {P : Type*} [Fintype P] {z : P → k} (hz : Function.Injective z)
    {d : ℕ} (g : Fin j → k[X]) (hw : wr g ≠ 0)
    (hdeg : (wr g).natDegree + 2 * j.choose 2 ≤ j*d)
    (e : P → Fin j → ℕ) (m : P → ℕ)
    (he : ∀ i, ∑ p, e p i = d)
    (h : ∀ p i, (X - C (z p)) ^ e p i ∣ g i)
    (hs : ∀ p, (X - C (z p)) ^ m p ∣ ∑ i, g i)
    (hu : ∀ p, 0 < m p → ∃ i, e p i = 0) :
    ((∑ p, m p : ℕ) : ℤ) ≤ (j.choose 2 : ℤ) * ((Fintype.card P : ℤ) - 2) := by
  have hd := sum_le_sum (s := univ) fun p _ => contact g hw (z p) (e p) (m p) (h p) (hs p) (hu p)
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := e)] at hd
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hd
  have hr := count_roots_le hz (wr g)
  have hb : (∑ p, m p) + 2 * j.choose 2 ≤ Fintype.card P * j.choose 2 := by omega
  rw [mul_sub, mul_comm _ (Fintype.card P : ℤ), mul_comm _ (2 : ℤ), le_sub_iff_add_le]
  exact_mod_cast hb

end SpanningCurves.Jets
