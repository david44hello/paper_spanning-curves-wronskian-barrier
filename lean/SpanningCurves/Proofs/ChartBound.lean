-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.CircuitChart
public import SpanningCurves.Proofs.WronskianOrders
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Applying the determinant estimate to a coordinate subspace -/

@[expose] public section
namespace SpanningCurves.Jets

open Polynomial Finset
open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k] {n d : ℕ}

/-- On an affine chart containing the marks, the linear relation improves
the order of the determinant at precisely the marks for which the minimum
on the complementary set is positive. -/
theorem chart_bound (T : P1Tuple k n d) (hC : T.IsCircuit) (B : Finset (ℙ k (Fin 2 → k)))
    (hcol : ∀ i, ∑ p ∈ B, ordAt (T.f i) p = d)
    (g : Fin (n+1) → k[X]) (z : ↥B → k) (hz : Function.Injective z)
    (hd : ∀ i, (g i).natDegree ≤ d)
    (hp : ∀ p : ↥B, ∀ i, (X - C (z p)) ^ ordAt (T.f i) p.val ∣ g i)
    (hg : ∀ c : Fin (n+1) → k, ∑ i, c i • g i = 0 ↔ ∑ i, c i • T.f i = 0)
    (I : Finset (Fin (n+1))) (hIc : Iᶜ.Nonempty)
    (hdet : ∀ u : Fin I.card → k[X], (∀ i, u i ≠ 0) → (∀ i, (u i).natDegree ≤ d) →
      Function.Injective (fun i => (u i).natDegree) →
      wr u ≠ 0 ∧ (wr u).natDegree + 2 * I.card.choose 2 ≤ I.card * d) :
    ((∑ p ∈ B, Iᶜ.inf' hIc (fun i => ordAt (T.f i) p) : ℕ) : ℤ) ≤
      ((I.card.choose 2 : ℕ) : ℤ) * ((B.card : ℤ) - 2) := by
  classical
  let index := I.equivFin.symm
  let f (i : Fin I.card) := g (index i).val
  let e (p : ↥B) (i : Fin I.card) := ordAt (T.f (index i).val) p.val
  let m (p : ↥B) := Iᶜ.inf' hIc (fun i => ordAt (T.f i) p.val)
  have hli : LinearIndependent k f := (chart_independent T hC g hg I hIc).comp index index.injective
  obtain ⟨u,hw,hne,hle,hinj⟩ := adapted f hli (d := d) (fun i => hd _)
  have hwr := hdet u hne hle hinj
  rw [hw] at hwr
  have hs : ∑ i, f i = -∑ i ∈ Iᶜ, g i := by
    calc
      _ = ∑ i : ↥I, g i.val := index.sum_comp (fun i => g i.val)
      _ = ∑ i ∈ I, g i := sum_coe_sort I g
      _ = _ := eq_neg_of_add_eq_zero_left ((sum_add_sum_compl I g).trans (chart_sum T g hg))
  have hdiv (p : ↥B) : (X - C (z p)) ^ m p ∣ ∑ i, f i := by
    rw [hs, dvd_neg]
    refine Finset.dvd_sum fun i hi => dvd_trans (pow_dvd_pow _ ?_) (hp p i)
    exact inf'_le (fun i => ordAt (T.f i) p.val) hi
  have hu (p : ↥B) (hpos : 0 < m p) : ∃ i, e p i = 0 := by
    obtain ⟨i,hi⟩ := T.no_common_zero p.val
    have hzero := order_zero _ _ hi
    have hin : i ∈ I := by
      by_contra hout
      have hle' : m p ≤ ordAt (T.f i) p.val :=
        inf'_le (fun i => ordAt (T.f i) p.val) (mem_compl.mpr hout)
      exact hpos.not_ge (hle'.trans_eq hzero)
    obtain ⟨j,hj⟩ := index.surjective ⟨i,hin⟩
    exact ⟨j,by unfold e; rw [hj]; exact hzero⟩
  have he (i : Fin I.card) : ∑ p, e p i = d :=
    (sum_coe_sort B (fun p => ordAt (T.f (index i).val) p)).trans (hcol _)
  have hres := sum_contact hz f hwr.1 hwr.2 e m he (fun p i => hp p _) hdiv hu
  rw [Fintype.card_coe] at hres
  rw [← sum_coe_sort B (fun p => Iᶜ.inf' hIc (fun i => ordAt (T.f i) p))]
  exact hres

end SpanningCurves.Jets
