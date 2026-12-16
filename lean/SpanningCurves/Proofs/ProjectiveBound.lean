-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.P1Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import SpanningCurves.Proofs.ChartBound
import SpanningCurves.Proofs.DistinctDegrees
import SpanningCurves.Proofs.FiniteMarks
import SpanningCurves.Proofs.OrderArray

/-! # Coordinate-subspace bounds for binary forms

The projective order at a mark agrees with root multiplicity in an
affine chart containing every mark. The Wronskian of the selected
columns is nonzero by reduction to distinct degrees. -/

@[expose] public section
namespace SpanningCurves

open Finset
open scoped LinearAlgebra.Projectivization

/-- Equation (2.1) on the projective line. -/
theorem eq_2_1_P1_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ} (_hn : 2 ≤ n)
    (T : P1Tuple k n d) (hC : T.IsCircuit) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set (ℙ k (Fin 2 → k))) = T.marks) :
    (∀ i, ∑ p ∈ B, ordAt (T.f i) p = d) ∧
      ∀ I : Finset (Fin (n + 1)), I.Nonempty → ∀ hIc : Iᶜ.Nonempty,
        ((∑ p ∈ B, Iᶜ.inf' hIc (fun i => ordAt (T.f i) p) : ℕ) : ℤ) ≤
          ((I.card.choose 2 : ℕ) : ℤ) * ((B.card : ℤ) - 2) := by
  obtain ⟨hcol,g,z,hz,hd,hp,hg⟩ := binary_to_chart T B hB
  refine ⟨hcol, fun I _ hIc => Jets.chart_bound T hC B hcol g z hz hd hp hg I hIc ?_⟩
  exact fun u hne hle hinj => distinct_wronskian u hne hle hinj

/-- Package the actual orders, retaining the exact number of marks. -/
theorem P1Tuple.order_array {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ}
    (T : P1Tuple k n d) (hn : 2 ≤ n) (hC : T.IsCircuit) :
    ∃ (B : Finset (ℙ k (Fin 2 → k))) (A : OrderArray ↥B n),
      (B : Set _) = T.marks ∧ B.card = T.marks.ncard ∧ A.d = d ∧
      (∀ (p : ↥B) i, A.ord p i = ordAt (T.f i) p.val) ∧
      A.CoordSubspaceBounds (chi ↥B 0) := by
  classical
  let B := T.finite_marks.toFinset
  have hb : (B : Set _) = T.marks := T.finite_marks.coe_toFinset
  obtain ⟨hs,hw⟩ := eq_2_1_P1_proved hn T hC B hb
  let A : OrderArray ↥B n :=
    { ord := fun p i => ordAt (T.f i) p.val
      d := d
      col_sum := fun i => (sum_coe_sort B (ordAt (T.f i))).trans (hs i) }
  refine ⟨B,A,hb,by rw [← hb, Set.ncard_coe_finset],rfl,fun _ _ => rfl,?_⟩
  intro I hI hIc
  have ht : chi ↥B 0 = (B.card : ℤ) - 2 := by rw [chi,Fintype.card_coe]; omega
  rw [ht]
  have h := hw I hI hIc
  rw [← sum_coe_sort B (fun p => Iᶜ.inf' hIc (fun i => ordAt (T.f i) p))] at h
  exact h

/-- The divided Wronskian degree inequality (1.1) on the projective line. -/
theorem eq_1_1_P1_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ} (hn : 2 ≤ n)
    (T : P1Tuple k n d) (hC : T.IsCircuit) :
    (d : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) * ((T.marks.ncard : ℤ) - 2) := by
  obtain ⟨B,A,_,hb,hd,_,hw⟩ := T.order_array hn hC
  have he : chi ↥B 0 = (T.marks.ncard : ℤ) - 2 := by rw [chi,Fintype.card_coe,hb]; omega
  have h := OrderArray.d_le_of_bounds (by omega) hw
  rw [he, hd] at h
  exact h

/-- Theorem 3(1), specialized to the projective line. -/
theorem thm3_1_P1_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (hB : T.marks.ncard = 3) : d ≤ 5 := by
  obtain ⟨B,A,_,hb,hd,_,hw⟩ := T.order_array (by decide) hC
  have hcard : Fintype.card ↥B = 3 := by rw [Fintype.card_coe,hb,hB]
  have h := thm3_1_proved A 0 hcard hw
  rw [chi,hcard,hd] at h
  omega

/-- Theorem 6(1), degree range for five marks on the projective line. -/
theorem thm6_1_P1_proved {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {d : ℕ}
    (T : P1Tuple k 4 d) (hC : T.IsCircuit) (hB : T.marks.ncard = 5) (hd : 15 < d) :
    d ∈ ({16, 17, 18} : Finset ℕ) := by
  obtain ⟨B,A,_,hb,he,_,hw⟩ := T.order_array (by decide) hC
  have hcard : Fintype.card ↥B = 5 := by rw [Fintype.card_coe,hb,hB]
  rw [← he]
  exact thm6_1_degree_range_proved A hcard hw (he.symm ▸ hd)

end SpanningCurves
