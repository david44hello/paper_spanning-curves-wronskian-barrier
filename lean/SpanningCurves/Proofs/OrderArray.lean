-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum

/-!
# Proofs: the order-array claims

Proofs of the order-array claims of paper §2.1 ((1.1), the two zeros per row, the sorted bound,
`b ≥ 3`), Theorem 3(1) (`d ≤ 5χ` for five terms and three marks), and Theorem 6 (the degree ranges
and the determinant bound `|det| ≤ d^m`).

The helper lemmas in `OrderArray` hold for an arbitrary `χ : ℤ` in the coordinate-subspace bounds
(2.1); each `foo_proved` has exactly the binders and type of the statement `foo` in
`SpanningCurves.Paper.Statements` and specializes them to `χ = chi B g`.
-/

@[expose] public section

namespace SpanningCurves

open Finset

namespace OrderArray

variable {B : Type*} [Fintype B] {χ : ℤ}

section General

variable {n : ℕ} {A : OrderArray B n}

/-- One mark of (2.1): the least order outside `I` at a single mark `P` is at most `C(|I|, 2) χ`,
since every summand of (2.1) is nonnegative. -/
theorem inf'_le_of_bounds (hW : A.CoordSubspaceBounds χ) (P : B) (I : Finset (Fin (n + 1)))
    (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    ((Iᶜ.inf' hIc (A.ord P) : ℕ) : ℤ) ≤ ((I.card.choose 2 : ℕ) : ℤ) * χ :=
  le_trans (Nat.cast_le.mpr (single_le_sum (f := fun Q => Iᶜ.inf' hIc (A.ord Q))
    (fun _ _ => Nat.zero_le _) (mem_univ P)))
    (hW I hI hIc)

/-- (2.1) for `I` at a mark `P` gives a column outside `I` of order at most `C(|I|, 2) χ`. -/
theorem exists_notMem_le (hW : A.CoordSubspaceBounds χ) (P : B) (I : Finset (Fin (n + 1)))
    (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    ∃ i ∉ I, ((A.ord P i : ℕ) : ℤ) ≤ ((I.card.choose 2 : ℕ) : ℤ) * χ := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hIc (A.ord P)
  refine ⟨i, mem_compl.mp hi, ?_⟩
  rw [← heq]
  exact inf'_le_of_bounds hW P I hI hIc

/-- Complement form of `exists_notMem_le`: for `T` and `Tᶜ` nonempty, some column of `T` has order
at `P` at most `C(|Tᶜ|, 2) χ`. -/
theorem exists_mem_le (hW : A.CoordSubspaceBounds χ) (P : B) (T : Finset (Fin (n + 1)))
    (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    ∃ i ∈ T, ((A.ord P i : ℕ) : ℤ) ≤ ((Tᶜ.card.choose 2 : ℕ) : ℤ) * χ := by
  obtain ⟨i, hi, hle⟩ := exists_notMem_le hW P Tᶜ hTc (by rwa [compl_compl])
  exact ⟨i, by simpa using hi, hle⟩

/-- (1.1): (2.1) with `I = {0}ᶜ` (so `j = n`) reads `d ≤ C(n, 2) χ`, as the least order over the
single column `0` is its order, and column `0` sums to `d`. -/
theorem d_le_of_bounds (hn : 1 ≤ n) (hW : A.CoordSubspaceBounds χ) :
    (A.d : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) * χ := by
  have hI : ({0}ᶜ : Finset (Fin (n + 1))).Nonempty := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hIc : ({0}ᶜ : Finset (Fin (n + 1)))ᶜ.Nonempty := ⟨0, by simp⟩
  have hcard : ({0}ᶜ : Finset (Fin (n + 1))).card = n := by
    rw [card_compl, card_singleton, Fintype.card_fin]
    omega
  have hinf : ∀ P, ({0}ᶜ : Finset (Fin (n + 1)))ᶜ.inf' hIc (A.ord P) = A.ord P 0 := fun P =>
    inf'_eq_of_forall (H := hIc) (f := A.ord P) fun b hb => by
      simp only [compl_compl, mem_singleton] at hb
      rw [hb]
  have h := hW _ hI hIc
  simp only [hinf, A.col_sum, hcard] at h
  exact h

/-- (2.1) with `j = 1`: at every mark `P` and for every column `i₀`, another column `i ≠ i₀` has
order `0` at `P` (as `C(1, 2) = 0`). -/
theorem exists_ne_ord_eq_zero (hn : 1 ≤ n) (hW : A.CoordSubspaceBounds χ) (P : B)
    (i₀ : Fin (n + 1)) : ∃ i, i ≠ i₀ ∧ A.ord P i = 0 := by
  have hIc : ({i₀}ᶜ : Finset (Fin (n + 1))).Nonempty := by
    rw [← card_pos, card_compl, card_singleton, Fintype.card_fin]
    omega
  obtain ⟨i, hi, hle⟩ := exists_notMem_le hW P {i₀} (singleton_nonempty i₀) hIc
  have h0 : ((({i₀} : Finset (Fin (n + 1))).card.choose 2 : ℕ) : ℤ) = 0 := by
    simp
  rw [h0, zero_mul] at hle
  exact ⟨i, by simpa using hi, by omega⟩

/-- §2.1: every row of the order array has at least two zero entries. -/
theorem two_le_card_filter_zero (hn : 1 ≤ n) (hW : A.CoordSubspaceBounds χ) (P : B) :
    2 ≤ (univ.filter fun i => A.ord P i = 0).card := by
  obtain ⟨i₁, -, h₁⟩ := exists_ne_ord_eq_zero hn hW P 0
  obtain ⟨i₂, h₂₁, h₂⟩ := exists_ne_ord_eq_zero hn hW P i₁
  calc 2 = ({i₁, i₂} : Finset (Fin (n + 1))).card := (card_pair h₂₁.symm).symm
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [h₁]
      · simp [h₂]

/-- §2.1, "if `b ≤ 2` we have no circuit": with at most two marks, two columns vanishing at one
mark `P₁` agree at the other mark too (both equal `d` there), contradicting distinct columns. -/
theorem three_le_card (hn : 1 ≤ n) (hW : A.CoordSubspaceBounds χ) (hdist : A.ColumnsDistinct) :
    3 ≤ Fintype.card B := by
  classical
  by_contra hlt
  rcases isEmpty_or_nonempty B with hB | ⟨⟨P₁⟩⟩
  · have hcol : A.column 0 = A.column ⟨1, by omega⟩ :=
      funext fun P => (@IsEmpty.false _ hB P).elim
    have h01 := hdist hcol
    simp [Fin.ext_iff] at h01
  · obtain ⟨i, -, hi⟩ := exists_ne_ord_eq_zero hn hW P₁ 0
    obtain ⟨i', hii', hi'⟩ := exists_ne_ord_eq_zero hn hW P₁ i
    suffices h : ∀ P, A.ord P i' = A.ord P i by
      exact hii' (hdist (funext fun P => by simp [column, h P]))
    intro P
    by_cases hP : P = P₁
    · rw [hP, hi, hi']
    · have huniv : (univ : Finset B) = {P₁, P} := by
        refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
        rw [card_pair (Ne.symm hP), card_univ]
        omega
      have hs := A.col_sum i
      have hs' := A.col_sum i'
      rw [huniv, sum_pair (Ne.symm hP)] at hs hs'
      omega

end General

section Five

variable {A : OrderArray B 4}

/-- Five columns (`n = 4`): of three distinct columns, one has order at most `χ` at `P`
((2.1) with `I` the other two columns, `C(2, 2) = 1`). -/
theorem le_chi_of_three (hW : A.CoordSubspaceBounds χ) (P : B) {i₁ i₂ i₃ : Fin (4 + 1)}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (A.ord P i₁ : ℤ) ≤ χ ∨ (A.ord P i₂ : ℤ) ≤ χ ∨ (A.ord P i₃ : ℤ) ≤ χ := by
  have hT : ({i₁, i₂, i₃} : Finset (Fin (4 + 1))).card = 3 :=
    card_eq_three.mpr ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
  have hTc : ({i₁, i₂, i₃} : Finset (Fin (4 + 1)))ᶜ.card = 2 := by
    rw [card_compl, hT, Fintype.card_fin]
  obtain ⟨i, hi, hle⟩ := exists_mem_le hW P {i₁, i₂, i₃} (insert_nonempty _ _)
    (card_pos.mp (by rw [hTc]; norm_num))
  have hc : (((2 : ℕ).choose 2 : ℕ) : ℤ) = 1 := by simp
  rw [hTc, hc, one_mul] at hle
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [Or.inl hle, Or.inr (Or.inl hle), Or.inr (Or.inr hle)]

/-- Five columns (`n = 4`): of two distinct columns, one has order at most `3χ` at `P`
((2.1) with `I` the other three columns, `C(3, 2) = 3`). -/
theorem le_three_chi_of_two (hW : A.CoordSubspaceBounds χ) (P : B) {i₁ i₂ : Fin (4 + 1)}
    (h₁₂ : i₁ ≠ i₂) : (A.ord P i₁ : ℤ) ≤ 3 * χ ∨ (A.ord P i₂ : ℤ) ≤ 3 * χ := by
  have hTc : ({i₁, i₂} : Finset (Fin (4 + 1)))ᶜ.card = 3 := by
    rw [card_compl, card_pair h₁₂, Fintype.card_fin]
  obtain ⟨i, hi, hle⟩ := exists_mem_le hW P {i₁, i₂} (insert_nonempty _ _)
    (card_pos.mp (by rw [hTc]; norm_num))
  have hc : (((3 : ℕ).choose 2 : ℕ) : ℤ) = 3 := by simp
  rw [hTc, hc] at hle
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  exacts [Or.inl hle, Or.inr hle]

/-- Theorem 3(1), for any `χ`: five columns and three marks give `d ≤ 5χ`.

For each mark `P` fix a column `top P` attaining the row maximum. At most three columns are some
`top P`, so two distinct columns `c₁, c₂` are never chosen as `top P`. In each row, a column other than
`top P` has order `≤ 3χ` (`le_three_chi_of_two` with `top P`), and one of `c₁, c₂` has order `≤ χ`
(`le_chi_of_three` with `top P`). By pigeonhole over the three rows, one of `c₁, c₂` has order
`≤ χ` in two rows, so its column sum `d` is `≤ χ + χ + 3χ`. -/
theorem d_le_five_chi (hB : Fintype.card B = 3) (hW : A.CoordSubspaceBounds χ) :
    (A.d : ℤ) ≤ 5 * χ := by
  classical
  have hmax : ∀ P, ∃ c, ∀ i, A.ord P i ≤ A.ord P c := fun P => by
    obtain ⟨c, -, hc⟩ := exists_max_image univ (A.ord P) univ_nonempty
    exact ⟨c, fun i => hc i (mem_univ i)⟩
  choose top htop using hmax
  have hKcard : 1 < ((univ.image top)ᶜ : Finset (Fin (4 + 1))).card := by
    have himg := card_image_le (s := (univ : Finset B)) (f := top)
    rw [card_univ, hB] at himg
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, h₁₂⟩ := one_lt_card.mp hKcard
  have hne : ∀ c ∈ ((univ.image top)ᶜ : Finset (Fin (4 + 1))), ∀ P, c ≠ top P := by
    intro c hc P h
    rw [mem_compl, h] at hc
    exact hc (mem_image_of_mem top (mem_univ P))
  have h3 : ∀ c ∈ ((univ.image top)ᶜ : Finset (Fin (4 + 1))), ∀ P,
      (A.ord P c : ℤ) ≤ 3 * χ := by
    intro c hc P
    rcases le_three_chi_of_two hW P (hne c hc P) with h | h
    · exact h
    · exact le_trans (by exact_mod_cast htop P c) h
  have h1 : ∀ P, (A.ord P c₁ : ℤ) ≤ χ ∨ (A.ord P c₂ : ℤ) ≤ χ := by
    intro P
    rcases le_chi_of_three hW P h₁₂ (hne c₁ hc₁ P) (hne c₂ hc₂ P) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (le_trans (by exact_mod_cast htop P c₁) h)
  obtain ⟨p, q, r, hpq, hpr, hqr, huniv⟩ :=
    card_eq_three.mp (show (univ : Finset B).card = 3 by rw [card_univ, hB])
  have hp : p ∉ ({q, r} : Finset B) := by simp [hpq, hpr]
  have hq : q ∉ ({r} : Finset B) := by simp [hqr]
  have hs₁ := A.col_sum c₁
  have hs₂ := A.col_sum c₂
  rw [huniv, sum_insert hp, sum_insert hq, sum_singleton] at hs₁ hs₂
  have a₁ := h3 c₁ hc₁ p
  have a₂ := h3 c₁ hc₁ q
  have a₃ := h3 c₁ hc₁ r
  have b₁ := h3 c₂ hc₂ p
  have b₂ := h3 c₂ hc₂ q
  have b₃ := h3 c₂ hc₂ r
  rcases h1 p with e₁ | e₁ <;> rcases h1 q with e₂ | e₂ <;> rcases h1 r with e₃ | e₃ <;> omega

end Five

end OrderArray

/-! ## The determinant bound -/

/-- Sum over permutations `≤` sum over all self-maps, for a nonnegative summand. -/
theorem sum_perm_le_sum_fun {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) :
    ∑ σ : Equiv.Perm (Fin m), ∏ i, M (σ i) i ≤ ∑ f : Fin m → Fin m, ∏ i, M (f i) i := by
  let e : Equiv.Perm (Fin m) ↪ (Fin m → Fin m) := ⟨fun σ => ⇑σ, DFunLike.coe_injective⟩
  have h := sum_map (univ : Finset (Equiv.Perm (Fin m))) e (fun f => ∏ i, M (f i) i)
  calc ∑ σ : Equiv.Perm (Fin m), ∏ i, M (σ i) i = ∑ f ∈ univ.map e, ∏ i, M (f i) i := h.symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Expanding the product of the column sums: `∑_{f : Fin m → Fin m} ∏_j M (f j) j = d ^ m`. -/
theorem sum_fun_eq_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) (d : ℕ)
    (hcol : ∀ j, ∑ i, M i j = d) :
    ∑ f : Fin m → Fin m, ∏ i, M (f i) i = d ^ m := by
  rw [← Fintype.prod_sum (κ := fun _ => Fin m) (fun i j => M j i)]
  simp [hcol]

/-- `|det M| ≤ ∑_σ ∏_j M (σ j) j ≤ ∏_j ∑_i M i j = d ^ m` for a matrix with entries in `ℕ` whose
columns each sum to `d`. -/
theorem det_abs_le_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) (d : ℕ)
    (hcol : ∀ j, ∑ i, M i j = d) :
    |(M.map (Nat.cast : ℕ → ℤ)).det| ≤ (d : ℤ) ^ m := by
  rw [Matrix.det_apply']
  calc _ ≤ _ := abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin m), ((∏ i, M (σ i) i : ℕ) : ℤ) := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, abs_prod]
    _ = ((∑ σ : Equiv.Perm (Fin m), ∏ i, M (σ i) i : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ ≤ ((d ^ m : ℕ) : ℤ) := Nat.cast_le.mpr ((sum_perm_le_sum_fun M).trans (sum_fun_eq_pow M d hcol).le)
    _ = (d : ℤ) ^ m := Nat.cast_pow _ _

/-! ## The statements, proved -/

open OrderArray

/-- (1.1), derived in §2.1 from (2.1) with `j = n`. -/
theorem eq_1_1_wronskian_bound_proved {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n)
    (A : OrderArray B n) (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) :
    (A.d : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) * chi B g :=
  d_le_of_bounds hn hW

/-- §2.1: every row of the order array has at least two zero entries. -/
theorem sec2_1_two_zeros_proved {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n) (A : OrderArray B n)
    (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) (P : B) :
    2 ≤ (univ.filter fun i => A.ord P i = 0).card :=
  two_le_card_filter_zero hn hW P

/-- §2.1: the least order outside `I` at `P` is at most `C(|I|, 2) χ`. -/
theorem sec2_1_sorted_bound_proved {B : Type*} [Fintype B] {n : ℕ} (A : OrderArray B n) (g : ℕ)
    (hW : A.CoordSubspaceBounds (chi B g)) (P : B) (I : Finset (Fin (n + 1)))
    (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    ((Iᶜ.inf' hIc (A.ord P) : ℕ) : ℤ) ≤ ((I.card.choose 2 : ℕ) : ℤ) * chi B g :=
  inf'_le_of_bounds hW P I hI hIc

set_option linter.unusedVariables false in
/-- §2.1: "If `b ≤ 2`, we have no circuit". (The hypothesis `0 < d` is not needed.) -/
theorem sec2_1_three_le_marks_proved {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n)
    (A : OrderArray B n) (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) (hd : 0 < A.d)
    (hdist : A.ColumnsDistinct) :
    3 ≤ Fintype.card B :=
  three_le_card hn hW hdist

/-- Theorem 3(1): five terms, three marks, `d ≤ 5χ`. -/
theorem thm3_1_proved {B : Type*} [Fintype B] (A : OrderArray B 4) (g : ℕ)
    (hB : Fintype.card B = 3) (hW : A.CoordSubspaceBounds (chi B g)) :
    (A.d : ℤ) ≤ 5 * chi B g :=
  d_le_five_chi hB hW

/-- Theorem 6(1), first clause: `g = 0`, five marks, so `χ = 3` and `d ≤ C(4, 2) · 3 = 18`. -/
theorem thm6_1_degree_range_proved {B : Type*} [Fintype B] (A : OrderArray B 4)
    (hB : Fintype.card B = 5) (hW : A.CoordSubspaceBounds (chi B 0)) (hd : 15 < A.d) :
    A.d ∈ ({16, 17, 18} : Finset ℕ) := by
  have h := d_le_of_bounds (by norm_num) hW
  have hchi : chi B 0 = 3 := by norm_num [chi, hB]
  have hc : (((4 : ℕ).choose 2 : ℕ) : ℤ) = 6 := by simp [Nat.choose_two_right]
  rw [hchi, hc] at h
  simp only [mem_insert, mem_singleton]
  omega

/-- Theorem 6(2), first clause: `g = 1`, four marks, so `χ = 4` and `d ≤ C(4, 2) · 4 = 24`. -/
theorem thm6_2_degree_range_proved {B : Type*} [Fintype B] (A : OrderArray B 4)
    (hB : Fintype.card B = 4) (hW : A.CoordSubspaceBounds (chi B 1)) (hd : 20 < A.d) :
    A.d ∈ ({21, 22, 23, 24} : Finset ℕ) := by
  have h := d_le_of_bounds (by norm_num) hW
  have hchi : chi B 1 = 4 := by norm_num [chi, hB]
  have hc : (((4 : ℕ).choose 2 : ℕ) : ℤ) = 6 := by simp [Nat.choose_two_right]
  rw [hchi, hc] at h
  simp only [mem_insert, mem_singleton]
  omega

/-- Theorem 6(2) and §7.2: `|det| ≤ d^m` for a square block with columns summing to `d`. -/
theorem thm6_2_det_bound_proved {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) (d : ℕ)
    (hcol : ∀ j, ∑ i, M i j = d) :
    |(M.map (Nat.cast : ℕ → ℤ)).det| ≤ (d : ℤ) ^ m :=
  det_abs_le_pow M d hcol

end SpanningCurves
