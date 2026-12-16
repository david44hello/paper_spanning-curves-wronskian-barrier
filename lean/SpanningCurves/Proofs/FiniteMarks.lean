-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.AffineChart
import Mathlib.Tactic.FinCases

/-! # Finiteness of the marks -/

@[expose] public section
namespace SpanningCurves
open Polynomial Finset AffineChart
open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k] {n d : ℕ}

private theorem finite_in_chart {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d)
    (hne : f ≠ 0) (u : k) :
    {p | VanishesAt f p ∧ den u p ≠ 0}.Finite := by
  classical
  apply Set.Finite.of_injOn (f := coord u) (t := ((chart u f).roots.toFinset : Set k))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := hp
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots ((chart_eq_zero_iff u hf).not.mpr hne)]
    unfold VanishesAt at h₁
    rw [← eval_shear u p, ← recover u hf, eval_homogenize (chart_degree_le u hf) _ h₂] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero _ h₂)
  · intro p hp q hq he
    have hu : ∀ v ∈ ({p,q} : Finset _), den u v ≠ 0 := by
      intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact hp.2
      · exact (mem_singleton.mp h).symm ▸ hq.2
    exact coord_injOn hu (by simp : p ∈ ({p,q} : Finset _))
      (by simp : q ∈ ({p,q} : Finset _)) he
  · exact Finset.finite_toSet _

/-- Two affine charts cover the projective line, and each nonzero form
has only finitely many roots on each chart. -/
theorem P1Tuple.finite_marks (T : P1Tuple k n d) : T.marks.Finite := by
  have hfin (i) : {p | VanishesAt (T.f i) p}.Finite := by
    apply ((finite_in_chart (T.homog i) (T.ne_zero i) 0).union
      (finite_in_chart (T.homog i) (T.ne_zero i) 1)).subset
    intro p hp
    by_cases h : den 0 p = 0
    · refine Or.inr ⟨hp,fun he => p.rep_nonzero ?_⟩
      simp [den] at h he
      funext j
      fin_cases j <;> simp_all
    exact Or.inl ⟨hp,h⟩
  simpa [P1Tuple.marks, Set.ofPred_exists] using Set.finite_iUnion hfin

end SpanningCurves
