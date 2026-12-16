-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Merging rows in affine dimension at most two

In the argument of §5, we can group the nonzero rows by the weak order they induce on
the columns. This makes common minima immediate. The dimension bound ensures that any
two nonzero rows vanishing at two distinct columns induce the same weak order.
-/

@[expose] public section

namespace SpanningCurves

open Finset

namespace Merge

variable {B : Type*} [Fintype B] (A : OrderArray B 4)

private def rowOrder (P : B) (i j : Fin 5) : Prop := A.ord P i ≤ A.ord P j

/-- Projection to two rows kills the difference of two common zero columns. Its image
on the direction space therefore has dimension at most one, so all minors vanish. -/
private theorem cross_mul (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2)
    {P Q : B} {a b : Fin 5} (hab : a ≠ b)
    (hPa : A.ord P a = 0) (hPb : A.ord P b = 0)
    (hQa : A.ord Q a = 0) (hQb : A.ord Q b = 0) (i j : Fin 5) :
    A.ord P i * A.ord Q j = A.ord P j * A.ord Q i := by
  let V := vectorSpan ℚ (Set.range A.column)
  let v : Fin 5 → V := fun k =>
    ⟨A.column k - A.column a,
      vsub_mem_vectorSpan ℚ (Set.mem_range_self k) (Set.mem_range_self a)⟩
  let π : V →ₗ[ℚ] ℚ × ℚ :=
    ((LinearMap.proj P).prod (LinearMap.proj Q)).comp V.subtype
  have hv (k : Fin 5) : π (v k) = ((A.ord P k : ℚ), (A.ord Q k : ℚ)) := by
    change (A.column k P - A.column a P, A.column k Q - A.column a Q) = _
    simp [OrderArray.column, hPa, hQa]
  have hker : 0 < Module.finrank ℚ (LinearMap.ker π) := by
    have hb : v b ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hv, hPb, hQb]
      simp
    apply (Module.finrank_pos_iff_exists_ne_zero (R := ℚ) (M := LinearMap.ker π)).mpr
    refine ⟨⟨v b, hb⟩, ?_⟩
    intro he
    have he' : A.column b - A.column a = 0 :=
      congrArg (fun x : LinearMap.ker π => x.val.val) he
    exact hab (hdist (sub_eq_zero.mp he').symm)
  have hr : Module.finrank ℚ (LinearMap.range π) ≤ 1 := by
    have h := π.finrank_range_add_finrank_ker
    change Module.finrank ℚ V ≤ 2 at hrank
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hr
  have hw' (k : Fin 5) : ∃ c : ℚ, c • w.val = ((A.ord P k : ℚ), (A.ord Q k : ℚ)) := by
    obtain ⟨c, hc⟩ := hw (π.rangeRestrict (v k))
    exact ⟨c, (congrArg Subtype.val hc).trans (hv k)⟩
  obtain ⟨r, hi⟩ := hw' i
  obtain ⟨s, hj⟩ := hw' j
  have h (x y : ℚ × ℚ) (hx : r • w.val = x) (hy : s • w.val = y) :
      x.1 * y.2 = y.1 * x.2 := by
    rw [← hx, ← hy]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ac_rfl
  have hij := h _ _ hi hj
  dsimp only at hij
  exact_mod_cast hij

private theorem rowOrder_eq (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2)
    {P Q : B} (hP : ∃ i, A.ord P i ≠ 0) (hQ : ∃ i, A.ord Q i ≠ 0)
    {a b : Fin 5} (hab : a ≠ b)
    (hPa : A.ord P a = 0) (hPb : A.ord P b = 0)
    (hQa : A.ord Q a = 0) (hQb : A.ord Q b = 0) :
    rowOrder A P = rowOrder A Q := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨d, hd⟩ := hQ
  have h := cross_mul A hdist hrank hab hPa hPb hQa hQb
  have hQc : A.ord Q c ≠ 0 := by
    intro he
    exact (mul_ne_zero hc hd) ((h c d).trans (by rw [he, mul_zero]))
  funext i j
  apply propext
  unfold rowOrder
  rw [← mul_le_mul_iff_left₀ (Nat.pos_of_ne_zero hQc), h i c, h j c,
    mul_le_mul_iff_right₀ (Nat.pos_of_ne_zero hc)]

/-- A comparison in any one row of a group holds throughout the group. -/
private theorem compare_rows {P Q : B} (h : rowOrder A P = rowOrder A Q) (i j : Fin 5) :
    A.ord P i ≤ A.ord P j ↔ A.ord Q i ≤ A.ord Q j :=
  Iff.of_eq (congrFun (congrFun h i) j)

/-- A minimum for one row is a minimum for every row in its group. -/
private theorem inf'_sum_rows (F : Finset B) (hF : F.Nonempty)
    (he : ∀ P ∈ F, ∀ Q ∈ F, rowOrder A P = rowOrder A Q)
    (S : Finset (Fin 5)) (hS : S.Nonempty) :
    S.inf' hS (fun i => ∑ P ∈ F, A.ord P i) = ∑ P ∈ F, S.inf' hS (A.ord P) := by
  obtain ⟨P, hP⟩ := hF
  obtain ⟨i, hi, hmin⟩ := exists_mem_eq_inf' hS (A.ord P)
  apply le_antisymm
  · refine (inf'_le _ hi).trans (sum_le_sum fun Q hQ => le_inf' hS _ fun j hj => ?_)
    exact (compare_rows A (he P hP Q hQ) i j).mp (hmin.ge.trans (inf'_le _ hj))
  · exact le_inf' hS _ fun j hj => sum_le_sum fun Q _ => inf'_le (A.ord Q) hj

/-- Summing one group preserves strict comparisons, so it can separate columns. -/
private theorem le_of_sum_le {F : Finset B} {P : B} (hP : P ∈ F)
    (he : ∀ Q ∈ F, rowOrder A P = rowOrder A Q)
    {i j : Fin 5} (h : ∑ Q ∈ F, A.ord Q i ≤ ∑ Q ∈ F, A.ord Q j) :
    A.ord P i ≤ A.ord P j := by
  by_contra hn
  apply (not_lt_of_ge h)
  exact sum_lt_sum_of_nonempty ⟨P, hP⟩ fun Q hQ =>
    lt_of_not_ge (fun hQ' => hn ((compare_rows A (he Q hQ) i j).mpr hQ'))

/-- Summation within groups is linear on the ambient vector spaces of the columns. -/
private theorem rank_le {m : ℕ} (F : Fin m → Finset B) (M : OrderArray (Fin m) 4)
    (hM : ∀ i a, M.ord i a = ∑ P ∈ F i, A.ord P a) :
    M.affineRank ≤ A.affineRank := by
  let L : (B → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun x i => ∑ P ∈ F i, x P
      map_add' := by
        intro x y
        funext i
        simp [sum_add_distrib]
      map_smul' := by
        intro r x
        funext i
        simp [mul_sum] }
  have h : Set.range M.column = L.toAffineMap '' Set.range A.column := by
    rw [← Set.range_comp]
    congr 1
    funext a i
    change (M.ord i a : ℚ) = ∑ P ∈ F i, (A.ord P a : ℚ)
    rw [hM, Nat.cast_sum]
  unfold OrderArray.affineRank
  rw [h, ← AffineMap.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

end Merge

open Merge

/-- The merge step of §5 for Theorem 4. Discard zero rows and sum the rows of each
weak order. The resulting array preserves the degree and all coordinate-subspace
bounds, has distinct columns and affine rank at most two, and no two of its rows
vanish together on two distinct columns. -/
theorem merge_rows {B : Type*} [Fintype B] (A : OrderArray B 4) (χ : ℤ)
    (hW : A.CoordSubspaceBounds χ) (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2) :
    ∃ (m : ℕ) (M : OrderArray (Fin m) 4),
      M.d = A.d ∧ M.CoordSubspaceBounds χ ∧ M.ColumnsDistinct ∧ M.affineRank ≤ 2 ∧
      (∀ i j : Fin m, i ≠ j → ∀ a b, a ≠ b →
          M.ord i a = 0 → M.ord i b = 0 → M.ord j a = 0 → M.ord j b = 0 → False) := by
  classical
  let R := univ.filter fun P => ∃ a, A.ord P a ≠ 0
  let T := R.image (rowOrder A)
  let e := T.equivFin.symm
  let F := fun i : Fin T.card => R.filter fun P => rowOrder A P = (e i).val
  have hF (i : Fin T.card) : (F i).Nonempty := by
    obtain ⟨P, hP, he⟩ := mem_image.mp (e i).property
    exact ⟨P, mem_filter.mpr ⟨hP, he⟩⟩
  have he (i : Fin T.card) (P : B) (hP : P ∈ F i) (Q : B) (hQ : Q ∈ F i) :
      rowOrder A P = rowOrder A Q :=
    (mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm
  have hsum (f : B → ℕ) (hf : ∀ P, f P ≠ 0 → ∃ a, A.ord P a ≠ 0) :
      ∑ i, ∑ P ∈ F i, f P = ∑ P, f P := by
    let g := fun t => ∑ P ∈ R with rowOrder A P = t, f P
    calc
      _ = ∑ t : T, g t.val := e.sum_comp fun t => g t.val
      _ = ∑ t ∈ T, g t := sum_coe_sort T g
      _ = ∑ P ∈ R, f P := sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (rowOrder A)) f
      _ = _ := Fintype.sum_subset fun P hP => mem_filter.mpr ⟨mem_univ _, hf P hP⟩
  let M : OrderArray (Fin T.card) 4 :=
    { ord := fun i a => ∑ P ∈ F i, A.ord P a
      d := A.d
      col_sum := fun a => (hsum _ (fun _ h => ⟨a, h⟩)).trans (A.col_sum a) }
  refine ⟨T.card, M, rfl, ?_, ?_, (rank_le A F M (fun _ _ => rfl)).trans hrank, ?_⟩
  · intro I hI hIc
    have hmin : ∑ i, Iᶜ.inf' hIc (M.ord i) = ∑ P, Iᶜ.inf' hIc (A.ord P) := by
      refine (sum_congr rfl (fun i _ => inf'_sum_rows A (F i) (hF i) (he i) Iᶜ hIc)).trans ?_
      apply hsum
      intro P hn
      obtain ⟨a, ha, h⟩ := exists_mem_eq_inf' hIc (A.ord P)
      exact ⟨a, h ▸ hn⟩
    rw [hmin]
    exact hW I hI hIc
  · intro a b hab
    apply hdist
    funext P
    suffices A.ord P a = A.ord P b by simp [OrderArray.column, this]
    by_cases hP : P ∈ R
    · obtain ⟨i, hi⟩ := e.surjective ⟨rowOrder A P, mem_image_of_mem _ hP⟩
      have hp : P ∈ F i := mem_filter.mpr ⟨hP, (congrArg Subtype.val hi).symm⟩
      have h : M.ord i a = M.ord i b := Nat.cast_injective (R := ℚ) (congrFun hab i)
      exact le_antisymm (le_of_sum_le A hp (he i P hp) h.le)
        (le_of_sum_le A hp (he i P hp) h.ge)
    · have hz (c) : A.ord P c = 0 := by
        by_contra hc
        exact hP (mem_filter.mpr ⟨mem_univ _, c, hc⟩)
      exact (hz a).trans (hz b).symm
  · intro i j hij a b hab hia hib hja hjb
    have hz {k c} (h : M.ord k c = 0) (P : B) (hP : P ∈ F k) : A.ord P c = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h P hP
    obtain ⟨P, hP⟩ := hF i
    obtain ⟨Q, hQ⟩ := hF j
    obtain ⟨hPR, hi⟩ := mem_filter.mp hP
    obtain ⟨hQR, hj⟩ := mem_filter.mp hQ
    have h := rowOrder_eq A hdist hrank (mem_filter.mp hPR).2 (mem_filter.mp hQR).2 hab
      (hz hia P hP) (hz hib P hP) (hz hja Q hQ) (hz hjb Q hQ)
    exact hij (e.injective (Subtype.ext (hi.symm.trans (h.trans hj))))

end SpanningCurves
