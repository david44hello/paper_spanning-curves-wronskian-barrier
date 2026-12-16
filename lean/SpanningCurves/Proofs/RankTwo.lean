-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import SpanningCurves.Proofs.OrderArray
import SpanningCurves.Proofs.FiveRows
import SpanningCurves.Proofs.Merge
import SpanningCurves.Proofs.Quad

/-! # The rank-two bound from the coordinate-subspace inequalities -/

@[expose] public section
namespace SpanningCurves
open Finset
namespace OrderArray

variable {B : Type*} [Fintype B] {A : OrderArray B 4} {χ : ℤ}

private theorem overlap (hW : A.CoordSubspaceBounds χ) (J : Finset (Fin 5))
    (hJ : J.Nonempty) (hj : J.card < 5) :
    ((∑ p, J.inf' hJ (A.ord p) : ℕ) : ℤ) ≤ (((5 - J.card).choose 2 : ℕ) : ℤ) * χ := by
  have hc : Jᶜ.Nonempty := by rw [← card_pos,card_compl,Fintype.card_fin]; omega
  have he := hW Jᶜ hc (by simpa using hJ)
  simpa only [compl_compl,card_compl,Fintype.card_fin] using he

/-- The pair overlap bound, with the complementary set of size three. -/
theorem pair_overlap (hW : A.CoordSubspaceBounds χ) (i j : Fin 5) (hij : i ≠ j) :
    ((∑ p, min (A.ord p i) (A.ord p j) : ℕ) : ℤ) ≤ 3*χ := by
  have he := overlap hW {i,j} (insert_nonempty _ _) (by rw [card_pair hij]; decide)
  rw [card_pair hij] at he
  change _ ≤ 3 * χ at he
  refine le_trans (Nat.cast_le.mpr (sum_le_sum fun p _ => ?_)) he
  apply le_inf'
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The triple overlap bound, with the complementary set of size two. -/
theorem triple_overlap (hW : A.CoordSubspaceBounds χ) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((∑ p, min (A.ord p i) (min (A.ord p j) (A.ord p k)) : ℕ) : ℤ) ≤ χ := by
  have hc : ({i,j,k} : Finset _).card = 3 := card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩
  have he := overlap hW {i,j,k} (insert_nonempty _ _) (by rw [hc]; decide)
  rw [hc] at he
  change _ ≤ 1 * χ at he
  rw [one_mul] at he
  refine le_trans (Nat.cast_le.mpr (sum_le_sum fun p _ => ?_)) he
  apply le_inf'
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- The rank-two estimate works for an arbitrary parameter in (2.1).
In particular this parameter is unchanged by merging rows. -/
theorem rank_two_estimate (hW : A.CoordSubspaceBounds χ)
    (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2) : (A.d : ℤ) ≤ 5*χ := by
  by_contra! hn
  have hu := d_le_of_bounds (by decide) hW
  change _ ≤ 6 * χ at hu
  have hχ : 0 < χ := by omega
  obtain ⟨m,M,hdeg,hw,hd,hr,hsep⟩ := merge_rows A χ hW hdist hrank
  rw [← hdeg] at hn
  have hrow := two_le_card_filter_zero (by decide) hw
  have hcol := M.column_at_most_two hr hsep hrow
  obtain ⟨hmax,heq⟩ := count_zeros M hrow hcol
  have hmin := three_le_card (by decide) hw hd
  rw [Fintype.card_fin] at hmin
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl|rfl|rfl
  · exact hn.not_ge (d_le_five_chi (Fintype.card_fin _) hw)
  · exact four_merged_bound M χ hr hsep hrow hχ hn (pair_overlap hw) (triple_overlap hw)
  · obtain ⟨hrows,hcols⟩ := heq rfl
    exact M.five_merged_bound χ hr ⟨hrows,hcols,hsep⟩ (by omega) hn
      (pair_overlap hw) (triple_overlap hw)

end OrderArray

/-- Theorem 4, the order-array formulation for arbitrary genus. -/
theorem thm4_rank_two_proved {B : Type*} [Fintype B] (A : OrderArray B 4) (g : ℕ)
    (hW : A.CoordSubspaceBounds (chi B g)) (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2) :
    (A.d : ℤ) ≤ 5 * chi B g :=
  OrderArray.rank_two_estimate hW hdist hrank

end SpanningCurves
