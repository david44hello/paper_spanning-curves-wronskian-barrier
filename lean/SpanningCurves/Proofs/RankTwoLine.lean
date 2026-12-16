-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.P1Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import SpanningCurves.Proofs.ProjectiveBound
import SpanningCurves.Proofs.RankTwo
import SpanningCurves.Proofs.CircuitChart
import SpanningCurves.Proofs.AffineChart
import Mathlib.Algebra.CharZero.Infinite

/-! # The rank-two estimate for circuits of binary forms

Column distinctness is automatic. Two equal order columns would give
identical root multisets on a common affine chart and hence two
proportional polynomials, contradicting independence of this pair. -/

@[expose] public section
namespace SpanningCurves
open Polynomial Finset AffineChart
open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k] {n d : ℕ}

private theorem same_roots (T : P1Tuple k n d) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set _) = T.marks) {u : k} (hu : ∀ p ∈ B, den u p ≠ 0)
    {i j : Fin (n + 1)} (he : ∀ p ∈ B, ordAt (T.f i) p = ordAt (T.f j) p) :
    (chart u (T.f i)).roots = (chart u (T.f j)).roots := by
  classical
  have hn (l) := (chart_eq_zero_iff u (T.homog l)).not.mpr (T.ne_zero l)
  have eq_at (p) (hp : p ∈ B) :
      (chart u (T.f i)).roots.count (coord u p) =
      (chart u (T.f j)).roots.count (coord u p) := by
    rw [count_roots, count_roots,
      ← ordAt_eq (hu p hp) (T.homog i) (T.ne_zero i),
      ← ordAt_eq (hu p hp) (T.homog j) (T.ne_zero j)]
    exact he p hp
  have mark (a : k) (l) (ha : a ∈ (chart u (T.f l)).roots) :
      ∃ p ∈ B, coord u p = a := by
    obtain ⟨p,hp,heq⟩ := exists_coord_of_root u (T.homog l) ((mem_roots (hn l)).mp ha)
    refine ⟨p,?_,heq⟩
    change p ∈ (B : Set _)
    rw [hB]
    exact ⟨l,hp⟩
  apply Multiset.ext.mpr
  intro a
  by_cases hi : a ∈ (chart u (T.f i)).roots
  · obtain ⟨p,hp,rfl⟩ := mark a i hi
    exact eq_at p hp
  by_cases hj : a ∈ (chart u (T.f j)).roots
  · obtain ⟨p,hp,rfl⟩ := mark a j hj
    exact eq_at p hp
  simp [hi,hj]

private theorem proportional [IsAlgClosed k] {f g : k[X]} (hg : g ≠ 0) (he : f.roots = g.roots) :
    ∃ c : k, f = c • g := by
  refine ⟨f.leadingCoeff / g.leadingCoeff, ?_⟩
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hg' := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  rw [he] at hf
  rw [smul_eq_C_mul]
  conv_rhs => rhs; rw [← hg']
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg)]
  exact hf.symm

theorem P1Tuple.orders_injective [CharZero k] [IsAlgClosed k]
    (T : P1Tuple k n d) (hn : 2 ≤ n) (hC : T.IsCircuit)
    (B : Finset (ℙ k (Fin 2 → k))) (hB : (B : Set _) = T.marks) :
    Function.Injective (fun i => fun p : ↥B => (ordAt (T.f i) p.val : ℚ)) := by
  classical
  obtain ⟨u,hu⟩ := exists_direction B
  let g := fun i => chart u (T.f i)
  have hg (c : Fin (n+1) → k) : ∑ i, c i • g i = 0 ↔ ∑ i, c i • T.f i = 0 := by
    have hs : (∑ i, c i • T.f i).IsHomogeneous d := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      rw [MvPolynomial.smul_eq_C_mul]
      exact (T.homog i).C_mul _
    simpa only [g, map_sum, map_smul] using chart_eq_zero_iff u hs
  intro i j he
  by_contra hij
  let I := ({i,j} : Finset (Fin (n+1)))
  have hc : Iᶜ.Nonempty := by
    rw [← card_pos, card_compl, Fintype.card_fin, show I.card = 2 from card_pair hij]
    omega
  have hli := Jets.chart_independent T hC g hg I hc
  let a : ↥I := ⟨i,by simp [I]⟩
  let b : ↥I := ⟨j,by simp [I]⟩
  have hab : a ∉ ({b} : Set ↥I) := fun heq => hij (congrArg (fun x : ↥I => x.val) heq)
  have hroots := same_roots T B hB hu (i := i) (j := j)
    (fun p hp => Nat.cast_injective (R := ℚ) (congrFun he ⟨p,hp⟩))
  obtain ⟨c,hc'⟩ := proportional ((chart_eq_zero_iff u (T.homog j)).not.mpr (T.ne_zero j)) hroots
  apply hli.notMem_span_image hab
  rw [Set.image_singleton, Submodule.mem_span_singleton]
  exact ⟨c,hc'.symm⟩

/-- Theorem 4 for binary forms. The affine rank is computed from actual
projective orders. No order inequalities or column separation are assumed. -/
theorem thm4_rank_two_P1_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set (ℙ k (Fin 2 → k))) = T.marks)
    (hrank : Module.finrank ℚ (vectorSpan ℚ (Set.range
      (fun i => fun p : ↥B => (ordAt (T.f i) p.val : ℚ)))) ≤ 2) :
    (d : ℤ) ≤ 5 * ((B.card : ℤ) - 2) := by
  obtain ⟨hs,hw⟩ := eq_2_1_P1_proved (by decide) T hC B hB
  let A : OrderArray ↥B 4 :=
    { ord := fun p i => ordAt (T.f i) p.val
      d := d
      col_sum := fun i => (sum_coe_sort B (ordAt (T.f i))).trans (hs i) }
  have hW : A.CoordSubspaceBounds ((B.card : ℤ) - 2) := by
    intro I hI hIc
    have h := hw I hI hIc
    rw [← sum_coe_sort B (fun p => Iᶜ.inf' hIc (fun i => ordAt (T.f i) p))] at h
    exact h
  exact OrderArray.rank_two_estimate hW (T.orders_injective (by decide) hC B hB) hrank

end SpanningCurves
