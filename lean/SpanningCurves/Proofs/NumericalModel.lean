-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.NormNum

/-!
# The numerical model for Theorem 1(3), `n = 4` (paper Appendix A.2)

The order array with `b = 60` rows, the 60 pairwise distinct permutations of `(0, 0, 4, 10, 15)`.
Every finite check (column sums, distinct rows and columns, the coordinate-subspace bounds) is
closed by `decide`.
-/

@[expose] public section

namespace SpanningCurves

namespace NumericalModelN4

/-- The 60 rows: all distinct permutations of `(0, 0, 4, 10, 15)`. -/
def rowsL : List (List ℕ) := [
    [4, 10, 15, 0, 0], [4, 10, 0, 15, 0], [4, 10, 0, 0, 15], [4, 15, 10, 0, 0],
    [4, 0, 10, 15, 0], [4, 0, 10, 0, 15], [4, 15, 0, 10, 0], [4, 0, 15, 10, 0],
    [4, 0, 0, 10, 15], [4, 15, 0, 0, 10], [4, 0, 15, 0, 10], [4, 0, 0, 15, 10],
    [10, 4, 15, 0, 0], [10, 4, 0, 15, 0], [10, 4, 0, 0, 15], [15, 4, 10, 0, 0],
    [0, 4, 10, 15, 0], [0, 4, 10, 0, 15], [15, 4, 0, 10, 0], [0, 4, 15, 10, 0],
    [0, 4, 0, 10, 15], [15, 4, 0, 0, 10], [0, 4, 15, 0, 10], [0, 4, 0, 15, 10],
    [10, 15, 4, 0, 0], [10, 0, 4, 15, 0], [10, 0, 4, 0, 15], [15, 10, 4, 0, 0],
    [0, 10, 4, 15, 0], [0, 10, 4, 0, 15], [15, 0, 4, 10, 0], [0, 15, 4, 10, 0],
    [0, 0, 4, 10, 15], [15, 0, 4, 0, 10], [0, 15, 4, 0, 10], [0, 0, 4, 15, 10],
    [10, 15, 0, 4, 0], [10, 0, 15, 4, 0], [10, 0, 0, 4, 15], [15, 10, 0, 4, 0],
    [0, 10, 15, 4, 0], [0, 10, 0, 4, 15], [15, 0, 10, 4, 0], [0, 15, 10, 4, 0],
    [0, 0, 10, 4, 15], [15, 0, 0, 4, 10], [0, 15, 0, 4, 10], [0, 0, 15, 4, 10],
    [10, 15, 0, 0, 4], [10, 0, 15, 0, 4], [10, 0, 0, 15, 4], [15, 10, 0, 0, 4],
    [0, 10, 15, 0, 4], [0, 10, 0, 15, 4], [15, 0, 10, 0, 4], [0, 15, 10, 0, 4],
    [0, 0, 10, 15, 4], [15, 0, 0, 10, 4], [0, 15, 0, 10, 4], [0, 0, 15, 10, 4]]

/-- For row `P`, the positions of the entries `0, 0, 4, 10, 15` (in this order). -/
def tausL : List (List ℕ) := [
    [3, 4, 0, 1, 2], [2, 4, 0, 1, 3], [2, 3, 0, 1, 4], [3, 4, 0, 2, 1],
    [1, 4, 0, 2, 3], [1, 3, 0, 2, 4], [2, 4, 0, 3, 1], [1, 4, 0, 3, 2],
    [1, 2, 0, 3, 4], [2, 3, 0, 4, 1], [1, 3, 0, 4, 2], [1, 2, 0, 4, 3],
    [3, 4, 1, 0, 2], [2, 4, 1, 0, 3], [2, 3, 1, 0, 4], [3, 4, 1, 2, 0],
    [0, 4, 1, 2, 3], [0, 3, 1, 2, 4], [2, 4, 1, 3, 0], [0, 4, 1, 3, 2],
    [0, 2, 1, 3, 4], [2, 3, 1, 4, 0], [0, 3, 1, 4, 2], [0, 2, 1, 4, 3],
    [3, 4, 2, 0, 1], [1, 4, 2, 0, 3], [1, 3, 2, 0, 4], [3, 4, 2, 1, 0],
    [0, 4, 2, 1, 3], [0, 3, 2, 1, 4], [1, 4, 2, 3, 0], [0, 4, 2, 3, 1],
    [0, 1, 2, 3, 4], [1, 3, 2, 4, 0], [0, 3, 2, 4, 1], [0, 1, 2, 4, 3],
    [2, 4, 3, 0, 1], [1, 4, 3, 0, 2], [1, 2, 3, 0, 4], [2, 4, 3, 1, 0],
    [0, 4, 3, 1, 2], [0, 2, 3, 1, 4], [1, 4, 3, 2, 0], [0, 4, 3, 2, 1],
    [0, 1, 3, 2, 4], [1, 2, 3, 4, 0], [0, 2, 3, 4, 1], [0, 1, 3, 4, 2],
    [2, 3, 4, 0, 1], [1, 3, 4, 0, 2], [1, 2, 4, 0, 3], [2, 3, 4, 1, 0],
    [0, 3, 4, 1, 2], [0, 2, 4, 1, 3], [1, 3, 4, 2, 0], [0, 3, 4, 2, 1],
    [0, 1, 4, 2, 3], [1, 2, 4, 3, 0], [0, 2, 4, 3, 1], [0, 1, 4, 3, 2]]

/-- The order array: `ord P i` is entry `i` of row `P`. -/
def ord (P : Fin 60) (i : Fin 5) : ℕ := (rowsL.getD P.1 []).getD i.1 0

/-- `tau P k` is the position in row `P` of the `k`-th entry of `(0, 0, 4, 10, 15)`. -/
def tau (P : Fin 60) (k : Fin 5) : Fin 5 :=
  ⟨(tausL.getD P.1 []).getD k.1 0 % 5, Nat.mod_lt _ (by decide)⟩

/-- The base row `(0, 0, 4, 10, 15)`. -/
def base : Fin 5 → ℕ := ![0, 0, 4, 10, 15]

theorem col_sum : ∀ i : Fin 5, ∑ P, ord P i = 348 := by decide

theorem ord_injective : Function.Injective ord := by decide

theorem tau_spec : ∀ P : Fin 60, ∀ k : Fin 5, ord P (tau P k) = base k := by decide

theorem tau_injective : ∀ P : Fin 60, ∀ k l : Fin 5, tau P k = tau P l → k = l := by decide

theorem cols_differ : ∀ i j : Fin 5, i ≠ j → ∃ P : Fin 60, ord P i ≠ ord P j := by decide

theorem bounds_nat : ∀ I : Finset (Fin 5), I.Nonempty → ∀ hIc : Iᶜ.Nonempty,
    ∑ P, Iᶜ.inf' hIc (ord P) ≤ I.card.choose 2 * 58 := by decide

/-- Each row is a rearrangement of `(0, 0, 4, 10, 15)`: `tau P` is a bijection with
`ord P ∘ tau P = base`, so `ord P = base ∘ (tau P)⁻¹`. -/
theorem exists_perm (P : Fin 60) : ∃ σ : Equiv.Perm (Fin 5), ord P = base ∘ σ := by
  have hinj : Function.Injective (tau P) := fun k l h => tau_injective P k l h
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective (tau P) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, funext fun i => ?_⟩
  have hi : tau P (e.symm i) = i := e.apply_symm_apply i
  rw [Function.comp_apply, ← tau_spec P (e.symm i), hi]

end NumericalModelN4

open NumericalModelN4 in
/-- Theorem 1(3) for `n = 4` (Appendix A.2): the 60-row numerical model. -/
theorem thm1_3_n4_model_proved :
    ∃ A : OrderArray (Fin 60) 4, Function.Injective A.ord ∧
      (∀ P, ∃ σ : Equiv.Perm (Fin 5), A.ord P = ![0, 0, 4, 10, 15] ∘ σ) ∧
      A.ColumnsDistinct ∧ A.CoordSubspaceBounds (chi (Fin 60) 0) ∧
      (A.d : ℤ) = 6 * chi (Fin 60) 0 := by
  have hchi : chi (Fin 60) 0 = 58 := by simp [chi]
  refine ⟨⟨ord, 348, col_sum⟩, ord_injective, exists_perm, ?_, ?_, ?_⟩
  · intro i j h
    by_contra hij
    obtain ⟨P, hP⟩ := cols_differ i j hij
    have hcol := congrFun h P
    simp only [OrderArray.column] at hcol
    exact hP (by exact_mod_cast hcol)
  · intro I hI hIc
    rw [hchi]
    exact_mod_cast bounds_nat I hI hIc
  · rw [hchi]
    norm_num

end SpanningCurves
