-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Four merged rows and their linear relation

The column differences span at most two dimensions. Adding one column leaves a
nonzero annihilator. Sorting its coefficients and separating the two extreme
rows gives two strictly negative and two strictly positive coefficients.
-/

@[expose] public section

namespace SpanningCurves
namespace Quadrilateral

open Finset

/-- The consequences used for a single row, in rational coordinates. -/
structure Row (k : ℚ) (U : Fin 5 → ℚ) : Prop where
  nn : ∀ i, 0 ≤ U i
  two : ∃ i j, i ≠ j ∧ U i = 0 ∧ U j = 0
  triple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → min (U i) (min (U j) (U l)) ≤ k

/-- Each row vanishes somewhere where the other is positive. -/
def Separated (U V : Fin 5 → ℚ) : Prop :=
  (∃ i, U i = 0 ∧ 0 < V i) ∧ (∃ j, V j = 0 ∧ 0 < U j)

/-- A choice of names for the two sides of the relation. -/
structure Frame where
  A : Fin 5 → ℚ
  B : Fin 5 → ℚ
  C : Fin 5 → ℚ
  D : Fin 5 → ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ
  d : ℚ
  k : ℚ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  he : 0 < e
  hk : 0 < k
  hd : 5 * k < d
  rowA : Row k A
  rowB : Row k B
  rowC : Row k C
  rowD : Row k D
  sepAC : Separated A C
  sepAD : Separated A D
  sepBC : Separated B C
  sepBD : Separated B D
  total : ∀ i, A i + B i + C i + D i = d
  rel : ∀ i, a * A i + b * B i = c * C i + e * D i
  pair : ∀ i j, i ≠ j →
    min (A i) (A j) + min (B i) (B j) + min (C i) (C j) + min (D i) (D j) ≤ 3 * k

private theorem annihilator (M : OrderArray (Fin 4) 4) (hrank : M.affineRank ≤ 2) :
    ∃ w : Fin 4 → ℚ, (∃ r, w r ≠ 0) ∧ ∀ i, ∑ r, w r * M.column i r = 0 := by
  let V := vectorSpan ℚ (Set.range M.column)
  let L := Submodule.span ℚ {M.column 0}
  have hV : Module.finrank ℚ V ≤ 2 := hrank
  have hL : Module.finrank ℚ L ≤ 1 := by
    apply (finrank_span_le_card ({M.column 0} : Set (Fin 4 → ℚ))).trans
    simp
  have hproper : V ⊔ L ≠ ⊤ := by
    intro htop
    have h := Submodule.finrank_sup_add_finrank_inf_eq V L
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.dualAnnihilator_eq_bot_iff.mp hproper)
  let w : Fin 4 → ℚ := fun r => f (Pi.single r 1)
  have apply_f (x : Fin 4 → ℚ) : ∑ r, w r * x r = f x := by
    calc
      _ = ∑ r, f (Pi.single r (x r)) := by
        refine sum_congr rfl fun r _ => ?_
        have hs : (Pi.single r (x r) : Fin 4 → ℚ) = x r • Pi.single r 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hs, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [← map_sum, univ_sum_single]
  refine ⟨w, ?_, fun i => ?_⟩
  · by_contra! hw
    apply hn
    exact LinearMap.ext fun x => by rw [← apply_f]; simp [hw]
  · rw [apply_f]
    apply (Submodule.mem_dualAnnihilator f).mp hf
    exact Submodule.mem_sup.mpr ⟨M.column i - M.column 0,
      vsub_mem_vectorSpan ℚ (Set.mem_range_self i) (Set.mem_range_self 0), M.column 0,
      Submodule.mem_span_singleton_self _, sub_add_cancel _ _⟩

private theorem sum_four (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℚ) :
    f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) = ∑ r, f r := by
  rw [← Equiv.sum_comp σ f]
  simp [Fin.sum_univ_succ, add_assoc]

private theorem sorted_signs (w : Fin 4 → ℚ) (hw : ∃ r, w r ≠ 0) (hm : Monotone w)
    (U V W T : Fin 5 → ℚ) (hV : ∀ i, 0 ≤ V i) (hW : ∀ i, 0 ≤ W i)
    (hs : Separated U T)
    (h : ∀ i, w 0 * U i + w 1 * V i + w 2 * W i + w 3 * T i = 0) :
    w 1 < 0 ∧ 0 < w 2 := by
  obtain ⟨⟨i, hi, hit⟩, ⟨j, hj, hju⟩⟩ := hs
  have h12 : w 1 ≤ w 2 := hm (by decide)
  have h01 : w 0 ≤ w 1 := hm (by decide)
  have h23 : w 2 ≤ w 3 := hm (by decide)
  have neg (ht : 0 < w 3) : w 1 < 0 := by
    by_contra! hp
    have hi' := h i
    rw [hi, mul_zero] at hi'
    linarith only [hi', mul_nonneg hp (hV i), mul_nonneg (hp.trans h12) (hW i), mul_pos ht hit]
  have pos (hu : w 0 < 0) : 0 < w 2 := by
    by_contra! hn
    have hj' := h j
    rw [hj, mul_zero] at hj'
    linarith only [hj', mul_nonpos_of_nonpos_of_nonneg (h12.trans hn) (hV j),
      mul_nonpos_of_nonpos_of_nonneg hn (hW j), mul_neg_of_neg_of_pos hu hju]
  obtain ⟨r, hr⟩ := hw
  rcases lt_or_gt_of_ne hr with hr | hr
  · have h2 := pos ((hm (Fin.zero_le r)).trans_lt hr)
    exact ⟨neg (h2.trans_le h23), h2⟩
  · have h1 := neg (hr.trans_le (hm (show r ≤ 3 by omega)))
    exact ⟨h1, pos (h01.trans_lt h1)⟩

/-- Extract the quadrilateral coordinates. The smaller coefficient on each
side is assigned to the first row on that side. -/
theorem exists_frame (M : OrderArray (Fin 4) 4) (χ : ℤ) (hrank : M.affineRank ≤ 2)
    (hsep : ∀ i j : Fin 4, i ≠ j → ∀ a b, a ≠ b →
          M.ord i a = 0 → M.ord i b = 0 → M.ord j a = 0 → M.ord j b = 0 → False)
    (hrow : ∀ i, 2 ≤ (univ.filter fun j => M.ord i j = 0).card)
    (hχ : 0 < χ) (hd : 5 * χ < (M.d : ℤ))
    (hp : ∀ i j, i ≠ j → ((∑ p, min (M.ord p i) (M.ord p j) : ℕ) : ℤ) ≤ 3*χ)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((∑ p, min (M.ord p i) (min (M.ord p j) (M.ord p k)) : ℕ) : ℤ) ≤ χ) :
    ∃ F : Frame, F.a ≤ F.b ∧ F.c ≤ F.e := by
  let R : Fin 4 → Fin 5 → ℚ := fun r i => M.column i r
  have rows (r : Fin 4) : Row χ (R r) := by
    constructor
    · intro i
      exact Nat.cast_nonneg _
    · obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (hrow r)
      refine ⟨i, j, hij, ?_, ?_⟩ <;>
        simp [R, OrderArray.column, (mem_filter.mp hi).2, (mem_filter.mp hj).2]
    · intro i j l hij hil hjl
      have hmin := single_le_sum (f := fun p => min (M.ord p i) (min (M.ord p j) (M.ord p l)))
        (fun p _ => Nat.zero_le _) (mem_univ r)
      have h := (Int.ofNat_le.mpr hmin).trans (ht i j l hij hil hjl)
      simp only [R, OrderArray.column]
      exact_mod_cast h
  have side (r s : Fin 4) (hrs : r ≠ s) : ∃ i, R r i = 0 ∧ 0 < R s i := by
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (hrow r)
    have hri := (mem_filter.mp hi).2
    have hrj := (mem_filter.mp hj).2
    by_cases hsi : M.ord s i = 0
    · have hsj := hsep r s hrs i j hij hri hrj hsi
      exact ⟨j, by simp [R, OrderArray.column, hrj], Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsj)⟩
    · exact ⟨i, by simp [R, OrderArray.column, hri], Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsi)⟩
  obtain ⟨w, ⟨r, hr⟩, hw⟩ := annihilator M hrank
  let σ := Tuple.sort w
  have sep (u v : Fin 4) (h : u ≠ v) : Separated (R (σ u)) (R (σ v)) :=
    ⟨side _ _ (σ.injective.ne h), side _ _ (σ.injective.ne h.symm)⟩
  have hrel (i : Fin 5) :
      w (σ 0) * R (σ 0) i + w (σ 1) * R (σ 1) i +
      w (σ 2) * R (σ 2) i + w (σ 3) * R (σ 3) i = 0 :=
    (sum_four σ (fun p => w p * M.column i p)).trans (hw i)
  have hm : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have h01 : w (σ 0) ≤ w (σ 1) := hm (by decide : (0 : Fin 4) ≤ 1)
  have h23 : w (σ 2) ≤ w (σ 3) := hm (by decide : (2 : Fin 4) ≤ 3)
  obtain ⟨hn, hp'⟩ := sorted_signs (w ∘ σ) ⟨σ.symm r, by simpa using hr⟩ hm
    _ _ _ _ (rows (σ 1)).nn (rows (σ 2)).nn (sep 0 3 (by decide)) hrel
  change w (σ 1) < 0 at hn
  change 0 < w (σ 2) at hp'
  refine ⟨{
    A := R (σ 1), B := R (σ 0), C := R (σ 2), D := R (σ 3)
    a := -w (σ 1), b := -w (σ 0), c := w (σ 2), e := w (σ 3)
    k := χ, d := M.d
    ha := neg_pos.mpr hn, hb := neg_pos.mpr (h01.trans_lt hn)
    hc := hp', he := hp'.trans_le h23
    hk := by exact_mod_cast hχ
    hd := by exact_mod_cast hd
    rowA := rows _, rowB := rows _, rowC := rows _, rowD := rows _
    sepAC := sep 1 2 (by decide), sepAD := sep 1 3 (by decide)
    sepBC := sep 0 2 (by decide), sepBD := sep 0 3 (by decide)
    total := ?_, rel := ?_, pair := ?_
  }, neg_le_neg h01, h23⟩
  · intro i
    rw [add_comm (R (σ 1) i), sum_four σ (fun p => R p i)]
    simp [R, OrderArray.column, ← Nat.cast_sum, M.col_sum]
  · intro i
    linarith only [hrel i]
  · intro i j hij
    rw [add_comm (min (R (σ 1) i) _), sum_four σ (fun p => min (R p i) (R p j))]
    simp only [R, OrderArray.column]
    exact_mod_cast hp i j hij

end Quadrilateral
end SpanningCurves
