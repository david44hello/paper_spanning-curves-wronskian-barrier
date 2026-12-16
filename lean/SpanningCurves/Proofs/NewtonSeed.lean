-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Proofs.NewtonGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# From a homogeneous polynomial to a signed Newton diagram

Project exponents onto the last two coordinates. Multiplication by the three variables
acts by the three shifts in the node test. Indecomposability forces a term on one of the
two strips immediately outside every nontrivial quadrant containing the chosen top term.
-/

@[expose] public section

namespace SpanningCurves.LP

open MvPolynomial

private abbrev Powers := Fin 3 →₀ ℕ
private abbrev Ternary := MvPolynomial (Fin 3) ℝ

private noncomputable def linearForm : Ternary := X 0 + X 1 + X 2

/-! ## Projection of the coefficients -/

private noncomputable def diagram (P : Ternary) : Grid := fun i j =>
  P.coeff.sum fun m c => if (m 1 : ℤ) = i ∧ (m 2 : ℤ) = j then c else 0

private theorem diagram_origin {P : Ternary} {i j : ℤ} (h : diagram P i j ≠ 0) :
    ∃ m ∈ P.support, (m 1 : ℤ) = i ∧ (m 2 : ℤ) = j := by
  rw [diagram, sum_def] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, hm, of_not_not fun hn => hne (ite_eq_right hn)⟩

private theorem sum_powers {Q : Ternary} {n : ℕ} (hQ : Q.IsHomogeneous n)
    {m : Powers} (hm : m ∈ Q.support) : m 0 + m 1 + m 2 = n := by
  have hd : m.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hQ (mem_support_iff.mp hm)
  simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hd

private theorem diagram_inside {Q : Ternary} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    Inside n (diagram Q) := by
  intro i j hij
  obtain ⟨m, hm, rfl, rfl⟩ := diagram_origin hij
  have := sum_powers hQ hm
  omega

private theorem diagram_term {Q : Ternary} {n : ℕ} (hQ : Q.IsHomogeneous n)
    {m : Powers} (hm : m ∈ Q.support) : diagram Q (m 1) (m 2) ≠ 0 := by
  rw [diagram, sum_def, Finset.sum_eq_single_of_mem m hm]
  · simpa using mem_support_iff.mp hm
  intro k hk hne
  apply ite_eq_right
  rintro ⟨h₁, h₂⟩
  have hkm := sum_powers hQ hk
  have hmm := sum_powers hQ hm
  apply hne
  ext r
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl | rfl <;> omega

private theorem diagram_add (P Q : Ternary) (i j : ℤ) :
    diagram (P + Q) i j = diagram P i j + diagram Q i j := by
  unfold diagram
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · intro m
    simp
  · intro m a b
    split <;> simp

private theorem diagram_X_mul (Q : Ternary) (r : Fin 3) (i j : ℤ) :
    diagram (X r * Q) i j =
      diagram Q (i - ((Finsupp.single r 1 : Powers) 1 : ℤ))
        (j - ((Finsupp.single r 1 : Powers) 2 : ℤ)) := by
  simp only [diagram, sum_def, support_X_mul, Finset.sum_map, addLeftEmbedding_apply,
    coeff_X_mul, Finsupp.add_apply]
  simp only [Nat.cast_add, eq_sub_iff_add_eq, add_comm]

private theorem node_sum_ne {q : Grid} {i j : ℤ} (h : Node q i j) :
    q i j + q (i - 1) j + q i (j - 1) ≠ 0 := by
  obtain ⟨hne, hs⟩ := h
  intro hz
  have hall : (q i j = 0 ∧ q (i - 1) j = 0) ∧ q i (j - 1) = 0 := by
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rwa [add_eq_zero_iff_of_nonneg (add_nonneg ha hb) hc,
        add_eq_zero_iff_of_nonneg ha hb] at hz
    · obtain ⟨hab, hcz⟩ :=
        (add_eq_zero_iff_of_nonneg (α := OrderDual ℝ) (add_nonpos ha hb) hc).mp hz
      exact ⟨(add_eq_zero_iff_of_nonneg (α := OrderDual ℝ) ha hb).mp hab, hcz⟩
  exact hne.elim (· hall.1.1) (fun h' => h'.elim (· hall.1.2) (· hall.2))

private theorem nodes_le_support (Q : Ternary) (n : ℕ) :
    nodes n (diagram Q) ≤ (linearForm * Q).support.card := by
  classical
  let project : Powers → ℤ × ℤ := fun m => (m 1, m 2)
  unfold nodes
  refine le_trans (Finset.card_le_card (t := (linearForm * Q).support.image project) ?_)
    Finset.card_image_le
  rintro ⟨i, j⟩ hp
  have hnode : Node (diagram Q) i j := (Finset.mem_filter.mp hp).2
  have hne : diagram (linearForm * Q) i j ≠ 0 := by
    simpa [linearForm, add_mul, diagram_add, diagram_X_mul, Finsupp.single_apply]
      using node_sum_ne hnode
  obtain ⟨m, hm, rfl, rfl⟩ := diagram_origin hne
  exact Finset.mem_image.mpr ⟨m, hm, rfl⟩

/-! ## Cutting the support and multiplying by the linear form -/

private noncomputable def piece (Q : Ternary) (A : Powers → Prop) [DecidablePred A] : Ternary :=
  ∑ m ∈ Q.support.filter A, monomial m (Q.coeff m)

private theorem mem_piece {Q : Ternary} {A : Powers → Prop} [DecidablePred A] {m : Powers} :
    m ∈ (piece Q A).support ↔ m ∈ Q.support ∧ A m := by
  rw [mem_support_iff, piece, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases h : m ∈ Q.support ∧ A m
  · rw [ite_eq_left h]
    exact iff_of_true (mem_support_iff.mp h.1) h
  · rw [ite_eq_right h]
    exact iff_of_false (not_not_intro rfl) h

private theorem piece_ideal {Q : Ternary} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (A : Powers → Prop) [DecidablePred A] : LPIdeal (linearForm * piece Q A) := by
  have hp : (piece Q A).IsHomogeneous n := by
    intro m hm
    exact hQ (mem_support_iff.mp (mem_piece.mp (mem_support_iff.mpr hm)).1)
  have hs : linearForm.IsHomogeneous 1 :=
    ((isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)).add (isHomogeneous_X ℝ 2)
  refine ⟨⟨1 + n, hs.mul hp⟩, ?_⟩
  intro x hx
  simp [linearForm, hx]

private theorem piece_product_ne {Q : Ternary} {A : Powers → Prop} [DecidablePred A]
    (ha : ∃ m ∈ Q.support, A m) : linearForm * piece Q A ≠ 0 := by
  apply mul_ne_zero
  · intro he
    have := congrArg (eval (fun r : Fin 3 => if r = 0 then (1 : ℝ) else 0)) he
    simp [linearForm] at this
  · obtain ⟨m, hm, hA⟩ := ha
    have hmem : m ∈ (piece Q A).support := mem_piece.mpr ⟨hm, hA⟩
    intro he
    simp [he] at hmem

private theorem products_overlap {R Q : Ternary} {n : ℕ} (hi : LPIndecomposable R)
    (hR : R = linearForm * Q) (hQ : Q.IsHomogeneous n) (A : Powers → Prop) [DecidablePred A]
    (ha : ∃ m ∈ Q.support, A m) (hb : ∃ m ∈ Q.support, ¬ A m) :
    ∃ m ∈ (linearForm * piece Q A).support,
      m ∈ (linearForm * piece Q (fun k => ¬ A k)).support := by
  by_contra h
  apply hi
  refine ⟨_, _, piece_ideal hQ A, piece_ideal hQ (fun k => ¬ A k),
    piece_product_ne ha, piece_product_ne hb, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun m h₁ h₂ => h ⟨m, h₁, h₂⟩
  · rw [hR, ← mul_add]
    unfold piece
    rw [Finset.sum_filter_add_sum_filter_not, ← as_sum]

-- Multiplication increases the sum of the two projected coordinates by at most one.
private theorem product_origin {P : Ternary} {m : Powers}
    (hm : m ∈ (linearForm * P).support) :
    ∃ k ∈ P.support, k 1 ≤ m 1 ∧ k 2 ≤ m 2 ∧ m 1 + m 2 ≤ k 1 + k 2 + 1 := by
  rw [linearForm, add_mul, add_mul] at hm
  have : ∃ r : Fin 3, m ∈ (X r * P).support := by
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · rcases Finset.mem_union.mp (support_add h) with h₀ | h₁
      · exact ⟨0, h₀⟩
      · exact ⟨1, h₁⟩
    · exact ⟨2, h⟩
  obtain ⟨r, hr⟩ := this
  rw [support_X_mul, Finset.mem_map] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  refine ⟨k, hk, ?_⟩
  simp only [addLeftEmbedding_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-! ## A seed on the top edge -/

private theorem diagram_seed {R Q : Ternary} {n : ℕ} (hi : LPIndecomposable R)
    (hR : R = linearForm * Q) (hQ : Q.IsHomogeneous n)
    (touch : ∀ r : Fin 3, ∃ m ∈ Q.support, m r = 0)
    {m : Powers} (hm : m ∈ Q.support) (hm₀ : m 0 = 0) :
    Seed n (diagram Q) (m 1) (m 2) := by
  have hd := sum_powers hQ hm
  refine ⟨by omega, by omega, by omega, diagram_term hQ hm, ?_⟩
  intro u v hu hua hv hvb huv
  let A : Powers → Prop := fun k => u ≤ (k 1 : ℤ) ∧ v ≤ (k 2 : ℤ)
  have ha : ∃ k ∈ Q.support, A k := ⟨m, hm, hua, hvb⟩
  have hb : ∃ k ∈ Q.support, ¬ A k := by
    by_cases h : 0 < u
    · obtain ⟨k, hk, hk₁⟩ := touch 1
      exact ⟨k, hk, by unfold A; omega⟩
    · obtain ⟨k, hk, hk₂⟩ := touch 2
      exact ⟨k, hk, by unfold A; omega⟩
  obtain ⟨p, hp, hp'⟩ := products_overlap hi hR hQ A ha hb
  obtain ⟨k, hk, hk₁, hk₂, -⟩ := product_origin hp
  obtain ⟨l, hl, hl₁, hl₂, hsum⟩ := product_origin hp'
  have hkin : u ≤ (k 1 : ℤ) ∧ v ≤ (k 2 : ℤ) := (mem_piece.mp hk).2
  have hlout : ¬ (u ≤ (l 1 : ℤ) ∧ v ≤ (l 2 : ℤ)) := (mem_piece.mp hl).2
  -- The common term lies inside the quadrant. Its outside predecessor must be
  -- exactly one step away, so it lies on one of the two required strips.
  have hstrip : ((l 1 : ℤ) = u - 1 ∧ v ≤ (l 2 : ℤ)) ∨
      ((l 2 : ℤ) = v - 1 ∧ u ≤ (l 1 : ℤ)) := by omega
  have hlQ := (mem_piece.mp hl).1
  have hdeg := sum_powers hQ hlQ
  have hterm := diagram_term hQ hlQ
  rcases hstrip with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · left
    exact ⟨by omega, l 2, hy, by omega, by rw [← hx]; exact hterm⟩
  · right
    exact ⟨by omega, l 1, hx, by omega, by rw [← hy]; exact hterm⟩

/-- A homogeneous quotient meeting all three coordinate faces gives a Newton diagram
with a top-edge seed and at most one node per monomial of the indecomposable product. -/
theorem lp_seed (R Q : MvPolynomial (Fin 3) ℝ) (n : ℕ)
    (hi : LPIndecomposable R) (hR : R = (X 0 + X 1 + X 2) * Q) (hQ : Q.IsHomogeneous n)
    (touch : ∀ r : Fin 3, ∃ m ∈ Q.support, m r = 0) :
    ∃ (q : Grid) (a b : ℤ), Inside (n : ℤ) q ∧ Seed (n : ℤ) q a b ∧
      nodes (n : ℤ) q ≤ R.support.card := by
  obtain ⟨m, hm, hm₀⟩ := touch 0
  refine ⟨diagram Q, m 1, m 2, diagram_inside hQ, diagram_seed hi hR hQ touch hm hm₀, ?_⟩
  rw [hR]
  exact nodes_le_support Q n

end SpanningCurves.LP
