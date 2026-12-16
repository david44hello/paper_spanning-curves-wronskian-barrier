-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Defs.P1Order
public import SpanningCurves.Proofs.NewtonBound
public import SpanningCurves.Proofs.RankTwoLine
public import SpanningCurves.Proofs.ProjectiveBound
public import SpanningCurves.Proofs.LeblPeters
public import SpanningCurves.Proofs.RankTwo
public import SpanningCurves.Proofs.NumericalModel
public import SpanningCurves.Proofs.Sharpness
public import SpanningCurves.Proofs.OrderArray
public import SpanningCurves.Proofs.Identities
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Statements

One theorem per formalized claim of *Spanning Curves Break the Wronskian Barrier That Traps
Universal Logarithmic Jets*. Each docstring names the claim of the paper.

Scope. The combinatorial claims about the order array (§2.1, Theorems 3(1), 4, 6) are stated for
every order array that satisfies the coordinate-subspace Wronskian bounds (2.1) of paper §2.1; these
bounds enter as the explicit hypothesis `CoordSubspaceBounds` (paper §2.1 derives them on a smooth
projective curve; they are not formalized here). Theorem 2 on `ℙ¹` is stated for binary forms over an
algebraically closed field of characteristic zero, given [LP11, Theorem 2.4] as the explicit
hypothesis `LeblPetersTheorem24`.
-/

@[expose] public section

namespace SpanningCurves

open Finset Polynomial
open scoped LinearAlgebra.Projectivization

/-! ## §2.1: coordinate-subspace Wronskians -/

/-- (1.1), derived in §2.1 from (2.1) with `j = n`: the divided logarithmic Wronskian bound
`d ≤ c_n χ`, `c_n = C(n, 2)`. -/
theorem eq_1_1_wronskian_bound {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n) (A : OrderArray B n)
    (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) :
    (A.d : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) * chi B g :=
  eq_1_1_wronskian_bound_proved hn A g hW

/-- §2.1: "In each row, the two smallest entries are `0`": every row of the order array has at least
two zero entries. -/
theorem sec2_1_two_zeros {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n) (A : OrderArray B n)
    (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) (P : B) :
    2 ≤ (univ.filter fun i => A.ord P i = 0).card :=
  sec2_1_two_zeros_proved hn A g hW P

/-- §2.1: "At any mark `P ∈ B`, we sort the orders and let `I` be the `j` smallest columns. From
(2.1), we have `ord_P(f_{i_{j+1}}) ≤ C(j, 2) χ` for the `(j+1)`-st smallest order." Stated for every
nonempty proper `I` of size `j`: the least order outside `I` at `P` is at most `C(j, 2) χ`. -/
theorem sec2_1_sorted_bound {B : Type*} [Fintype B] {n : ℕ} (A : OrderArray B n) (g : ℕ)
    (hW : A.CoordSubspaceBounds (chi B g)) (P : B) (I : Finset (Fin (n + 1)))
    (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    ((Iᶜ.inf' hIc (A.ord P) : ℕ) : ℤ) ≤ ((I.card.choose 2 : ℕ) : ℤ) * chi B g :=
  sec2_1_sorted_bound_proved A g hW P I hI hIc

/-- §2.1: "If `b ≤ 2`, we have no circuit": a tuple of positive degree with pairwise distinct
order columns has at least three marks. -/
theorem sec2_1_three_le_marks {B : Type*} [Fintype B] {n : ℕ} (hn : 1 ≤ n) (A : OrderArray B n)
    (g : ℕ) (hW : A.CoordSubspaceBounds (chi B g)) (hd : 0 < A.d) (hdist : A.ColumnsDistinct) :
    3 ≤ Fintype.card B :=
  sec2_1_three_le_marks_proved hn A g hW hd hdist

/-! ## §2.1 on `ℙ¹` (genus `0`) -/

/-- §2.1 on `ℙ¹` (`g = 0`, `χ = b - 2`): for a circuit `f_0, …, f_n` (`n ≥ 2`) of binary forms with
reduced zero set `B` over an algebraically closed field of characteristic zero, every column of the
order array sums to `d`, and the coordinate-subspace Wronskian bounds (2.1) hold:
`∑_{P ∈ B} min_{i ∉ I} ord_P(f_i) ≤ C(j, 2)(b - 2)` for every nonempty proper `I` of size `j`. -/
theorem eq_2_1_P1 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ} (hn : 2 ≤ n)
    (T : P1Tuple k n d) (hC : T.IsCircuit) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set (ℙ k (Fin 2 → k))) = T.marks) :
    (∀ i, ∑ p ∈ B, ordAt (T.f i) p = d) ∧
      ∀ I : Finset (Fin (n + 1)), I.Nonempty → ∀ hIc : Iᶜ.Nonempty,
        ((∑ p ∈ B, Iᶜ.inf' hIc (fun i => ordAt (T.f i) p) : ℕ) : ℤ) ≤
          ((I.card.choose 2 : ℕ) : ℤ) * ((B.card : ℤ) - 2) :=
  eq_2_1_P1_proved hn T hC B hB

/-- (1.1) on `ℙ¹`: a circuit `f_0, …, f_n` (`n ≥ 2`) of binary forms of degree `d` with `b` marks
has `d ≤ C(n, 2)(b - 2)`. -/
theorem eq_1_1_P1 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ} (hn : 2 ≤ n)
    (T : P1Tuple k n d) (hC : T.IsCircuit) :
    (d : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) * ((T.marks.ncard : ℤ) - 2) :=
  eq_1_1_P1_proved hn T hC

/-- Theorem 3(1) on `ℙ¹`: a five-term circuit of binary forms of degree `d` with three marks has
`d ≤ 5` (`= 5χ`). -/
theorem thm3_1_P1 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (hB : T.marks.ncard = 3) : d ≤ 5 :=
  thm3_1_P1_proved T hC hB

/-- Theorem 6(1), first clause, on `ℙ¹`: a five-term circuit of binary forms with five marks and
`d > 15` has `d ∈ {16, 17, 18}`. -/
theorem thm6_1_P1 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (hB : T.marks.ncard = 5) (hd : 15 < d) :
    d ∈ ({16, 17, 18} : Finset ℕ) :=
  thm6_1_P1_proved T hC hB hd

/-- Theorem 4 on `ℙ¹`: a five-term circuit of binary forms with marks `B`, whose order columns
`(ord_P f_i)_{P ∈ B}` have affine dimension at most `2` over `ℚ` (multiplicative rank at most two),
has `d ≤ 5(b - 2)`. -/
theorem thm4_rank_two_P1 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set (ℙ k (Fin 2 → k))) = T.marks)
    (hrank : Module.finrank ℚ (vectorSpan ℚ
      (Set.range fun (i : Fin 5) (p : B) => (ordAt (T.f i) p : ℚ))) ≤ 2) :
    (d : ℤ) ≤ 5 * ((B.card : ℤ) - 2) :=
  thm4_rank_two_P1_proved T hC B hB hrank

/-! ## Theorem 1(3): the saturated numerical model, `n = 4` -/

/-- Theorem 1(3) for `n = 4` (Appendix A.2), coordinate subspaces: the order array whose `b = 60`
rows are the 60 pairwise distinct permutations of `(0, 0, 4, 10, 15)` has pairwise distinct columns
and degree `d = 348 = 6χ` (`g = 0`, `χ = 58`), and it satisfies every coordinate-subspace
inequality (2.1). -/
theorem thm1_3_n4_model :
    ∃ A : OrderArray (Fin 60) 4, Function.Injective A.ord ∧
      (∀ P, ∃ σ : Equiv.Perm (Fin 5), A.ord P = ![0, 0, 4, 10, 15] ∘ σ) ∧
      A.ColumnsDistinct ∧ A.CoordSubspaceBounds (chi (Fin 60) 0) ∧
      (A.d : ℤ) = 6 * chi (Fin 60) 0 :=
  thm1_3_n4_model_proved

/-! ## Theorem 2: three marks on `ℙ¹` -/

/-- Theorem 2 (bound): a nondegenerate tuple `f_0, …, f_n` (`n ≥ 2`) of degree `d > 0` on `ℙ¹` with
three marks has `d ≤ 2n - 3`, given [LP11, Theorem 2.4]. -/
theorem thm2_bound (hLP : LeblPetersTheorem24) {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (T : P1Tuple k n d) (hT : T.Nondegenerate)
    (hB : T.marks.ncard = 3) : d + 3 ≤ 2 * n :=
  thm2_bound_proved hLP hn hd T hT hB

/-- [LP11, Theorem 2.4] (Lebl and Peters), the input of the bound of Theorem 2, proved here: if
`P ∈ ℝ[X₀, X₁, X₂]` is homogeneous, nonzero, vanishes on `X₀ + X₁ + X₂ = 0` and is indecomposable,
then its p-degree is at most `2N(P) - 5`. -/
theorem lp11_theorem_2_4 : LeblPetersTheorem24 :=
  lebl_peters_theorem_2_4_proved

/-- Theorem 2 (bound), with no hypothesis beyond the printed ones: a nondegenerate tuple
`f_0, …, f_n` (`n ≥ 2`) of degree `d > 0` on `ℙ¹` with three marks has `d ≤ 2n - 3`. -/
theorem thm2_bound_unconditional {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (T : P1Tuple k n d) (hT : T.Nondegenerate)
    (hB : T.marks.ncard = 3) : d + 3 ≤ 2 * n :=
  thm2_bound lp11_theorem_2_4 hn hd T hT hB

/-- Theorem 2 (equality "for every `n ≥ 2`"; §4.1, sharpness): on `ℙ¹` there is a nondegenerate
circuit `f_0, …, f_n` of degree `2n - 3` with three marks. -/
theorem thm2_equality {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : P1Tuple k n (2 * n - 3), T.Nondegenerate ∧ T.IsCircuit ∧ T.marks.ncard = 3 :=
  thm2_equality_proved hn

/-- §4.1 (proof of Theorem 2, sharpness): with `z := t(1 - t)`, `t^j + (1 - t)^j` for `j = 2n - 3`
is a linear combination of `1, z, …, z^{n-2}` with all coefficients nonzero. -/
theorem thm2_sharp_expansion {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ → ℤ, (∀ i ≤ n - 2, a i ≠ 0) ∧
      (X ^ (2 * n - 3) + (1 - X) ^ (2 * n - 3) : ℤ[X]) =
        ∑ i ∈ range (n - 1), C (a i) * (X * (1 - X)) ^ i :=
  thm2_sharp_expansion_proved hn

/-- §4.1 (proof of Theorem 2), the case `n = 6`:
`t^9 + (1 - t)^9 = 1 - 9z + 27z^2 - 30z^3 + 9z^4` with `z = t(1 - t)`. -/
theorem thm2_identity_n6 :
    (X ^ 9 + (1 - X) ^ 9 : ℤ[X]) =
      1 - 9 * (X * (1 - X)) + 27 * (X * (1 - X)) ^ 2 - 30 * (X * (1 - X)) ^ 3 +
        9 * (X * (1 - X)) ^ 4 :=
  thm2_identity_n6_proved

/-! ## Theorem 3(1): three marks in arbitrary genus, five terms -/

/-- Theorem 3(1): for a five-term tuple (`n = 4`) with three marks, `d ≤ 5χ`, given the
coordinate-subspace Wronskian bounds (2.1). -/
theorem thm3_1 {B : Type*} [Fintype B] (A : OrderArray B 4) (g : ℕ)
    (hB : Fintype.card B = 3) (hW : A.CoordSubspaceBounds (chi B g)) :
    (A.d : ℤ) ≤ 5 * chi B g :=
  thm3_1_proved A g hB hW

/-! ## Theorem 4: five terms of multiplicative rank at most two -/

/-- Theorem 4: for a five-term circuit (`n = 4`) whose order columns have affine dimension at most
`2` over `ℚ` (multiplicative rank at most two), with any number of marks, `d ≤ 5χ`, given the
coordinate-subspace Wronskian bounds (2.1). -/
theorem thm4_rank_two {B : Type*} [Fintype B] (A : OrderArray B 4) (g : ℕ)
    (hW : A.CoordSubspaceBounds (chi B g)) (hdist : A.ColumnsDistinct) (hrank : A.affineRank ≤ 2) :
    (A.d : ℤ) ≤ 5 * chi B g :=
  thm4_rank_two_proved A g hW hdist hrank

/-- Theorem 4, equality, and §5: `t^5 + (1 - t)^5 = 1 - 5t(1 - t) + 5t^2(1 - t)^2`. -/
theorem thm4_identity_n4 :
    (X ^ 5 + (1 - X) ^ 5 : ℤ[X]) = 1 - 5 * (X * (1 - X)) + 5 * (X * (1 - X)) ^ 2 :=
  thm4_identity_n4_proved

/-! ## Theorem 6: the degree ranges and the torsion order bound -/

/-- Theorem 6(1), first clause: for a five-term tuple on `ℙ¹` (`g = 0`) with five marks and
`d > 15`, we have `d ∈ {16, 17, 18}`, given (2.1). -/
theorem thm6_1_degree_range {B : Type*} [Fintype B] (A : OrderArray B 4)
    (hB : Fintype.card B = 5) (hW : A.CoordSubspaceBounds (chi B 0)) (hd : 15 < A.d) :
    A.d ∈ ({16, 17, 18} : Finset ℕ) :=
  thm6_1_degree_range_proved A hB hW hd

/-- Theorem 6(2), first clause: for a five-term tuple on a genus-one curve with four marks and
`d > 20`, we have `d ∈ {21, 22, 23, 24}`, given (2.1). -/
theorem thm6_2_degree_range {B : Type*} [Fintype B] (A : OrderArray B 4)
    (hB : Fintype.card B = 4) (hW : A.CoordSubspaceBounds (chi B 1)) (hd : 20 < A.d) :
    A.d ∈ ({21, 22, 23, 24} : Finset ℕ) :=
  thm6_2_degree_range_proved A hB hW hd

/-- Theorem 6(2) and §7.2: "Choosing four independent columns as a `4 × 4` block `A` and setting
`N := |det A| ≤ d^4`": a square block of a nonnegative integer order array whose columns each sum
to `d` has `|det| ≤ d^m` (here for any size `m`; the paper uses `m = 4`). -/
theorem thm6_2_det_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℕ) (d : ℕ)
    (hcol : ∀ j, ∑ i, M i j = d) :
    |(M.map (Nat.cast : ℕ → ℤ)).det| ≤ (d : ℤ) ^ m :=
  thm6_2_det_bound_proved M d hcol

/-! ## Theorem 7(3): the abelian case `b = 4` -/

/-- Appendix E (proof of Theorem 7(3), abelian deck group, `b = 4`): for `0 ≤ a ≤ 12` and
`w := 12 - 2a`, the `z^4`-coefficient of `(1 - z)^a (1 + z)^{12 - a}` is `(w^4 - 64w^2 + 360)/24`,
and it never equals `-3` (the `z^4`-coefficient of `(1 - z^4)^3`). -/
theorem thm7_3_b4_coeff (a : ℕ) (ha : a ≤ 12) :
    24 * ((1 - X) ^ a * (1 + X) ^ (12 - a) : ℤ[X]).coeff 4 =
        (12 - 2 * (a : ℤ)) ^ 4 - 64 * (12 - 2 * (a : ℤ)) ^ 2 + 360 ∧
      ((1 - X) ^ a * (1 + X) ^ (12 - a) : ℤ[X]).coeff 4 ≠ -3 :=
  thm7_3_b4_coeff_proved a ha

/-- Appendix E (proof of Theorem 7(3)): the quartic `w^4 - 64w^2 + 432 = 0` has no integer
solution. -/
theorem thm7_3_quartic (w : ℤ) : w ^ 4 - 64 * w ^ 2 + 432 ≠ 0 :=
  thm7_3_quartic_proved w

end SpanningCurves
