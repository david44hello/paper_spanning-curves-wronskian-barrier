-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.P1Order
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Nondegeneracy of complementary subsums after a change of chart -/

@[expose] public section
namespace SpanningCurves.Jets
open Polynomial Finset
open scoped LinearAlgebra.Projectivization
variable {k : Type*} [Field k] {n d : ℕ}

/-- Away from the zero locus of a binary form its order is zero. -/
theorem order_zero (f : MvPolynomial (Fin 2) k) (p : ℙ k (Fin 2 → k)) (hf : ¬ VanishesAt f p) :
    ordAt f p = 0 := by
  by_contra hn
  have hdvd : linForm p ∣ f := by
    simpa using pow_dvd_of_le_multiplicity (a := linForm p) (b := f)
      (show 1 ≤ multiplicity (linForm p) f from Nat.pos_of_ne_zero hn)
  obtain ⟨h,rfl⟩ := hdvd
  apply hf
  simp [VanishesAt, linForm, mul_comm]

/-- Omitting one section leaves a basis of the section span. -/
private theorem omit_one (T : P1Tuple k n d) (hC : T.IsCircuit) (q : Fin (n+1)) :
    LinearIndependent k (fun i : ↥(univ.erase q) => T.f i.val) := by
  let S := univ.erase q
  let U := Submodule.span k (Set.range (fun i : ↥S => T.f i.val))
  have hs (i) (hi : i ∈ S) : T.f i ∈ U :=
    Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hh : T.f q ∈ U := by
    have hsum : ∑ i ∈ S, T.f i + T.f q = 0 :=
      (sum_erase_add _ T.f (mem_univ q)).trans T.sum_eq_zero
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact U.neg_mem (U.sum_mem hs)
  have he : U = Submodule.span k (Set.range T.f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : i = q
      · exact hi.symm ▸ hh
      exact hs i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ↥S = Module.finrank k U
  rw [he,hC,Fintype.card_coe]
  simp [S]

private theorem extend_sum {I : Finset (Fin (n+1))} {V : Type*} [AddCommMonoid V] [Module k V]
    (c : ↥I → k) (v : Fin (n+1) → V) :
    (∑ i, (if h : i ∈ I then c ⟨i,h⟩ else (0 : k)) • v i) =
      ∑ i : ↥I, c i • v i.val := by
  rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [hi])]
  rw [sum_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => by simp [i.property]

/-- A change of coordinates that preserves and reflects linear relations
preserves independence on each proper subset. -/
theorem chart_independent (T : P1Tuple k n d) (hC : T.IsCircuit) (g : Fin (n+1) → k[X])
    (hg : ∀ c : Fin (n+1) → k, ∑ i, c i • g i = 0 ↔ ∑ i, c i • T.f i = 0)
    (I : Finset (Fin (n+1))) (hc : Iᶜ.Nonempty) :
    LinearIndependent k (fun i : ↥I => g i.val) := by
  obtain ⟨q,hq⟩ := hc
  let e : ↥I → ↥(univ.erase q) := fun i =>
    ⟨i.val,mem_erase.mpr ⟨fun hi => (mem_compl.mp hq) (hi ▸ i.property),mem_univ _⟩⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun u : ↥(univ.erase q) => u.val) h)
  have hl : LinearIndependent k (fun i : ↥I => T.f i.val) := (omit_one T hC q).comp e he
  apply Fintype.linearIndependent_iff.mpr
  intro c hz
  have h := (hg (fun i => if h : i ∈ I then c ⟨i,h⟩ else 0)).mp
  rw [extend_sum, extend_sum] at h
  exact Fintype.linearIndependent_iff.mp hl c (h hz)

/-- The affine representatives sum to zero. -/
theorem chart_sum (T : P1Tuple k n d) (g : Fin (n+1) → k[X])
    (hg : ∀ c : Fin (n+1) → k, ∑ i, c i • g i = 0 ↔ ∑ i, c i • T.f i = 0) :
    ∑ i, g i = 0 := by
  simpa [T.sum_eq_zero] using hg (fun _ => 1)

end SpanningCurves.Jets
