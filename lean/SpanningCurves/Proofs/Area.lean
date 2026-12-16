-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.Cycle
public import SpanningCurves.Proofs.Plane
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Choosing a corner of least area

Use the sum of the absolute two-coordinate minors as an area on the
affine plane. Every term scales by the same nonnegative factor when a
vertex moves, so no metric or real embedding is needed. -/

@[expose] public section
namespace SpanningCurves.OrderArray
open Finset
variable (M : OrderArray (Fin 5) 4)

noncomputable def area (a b c : Fin 5) : ℚ :=
  ∑ i, ∑ j, |(M.column a i - M.column b i)*(M.column c j - M.column b j) -
    (M.column a j - M.column b j)*(M.column c i - M.column b i)|

variable {M} {a b c d e s t : Fin 5}

theorem Edge.zero (h : M.Edge s a b) : M.column a s = 0 := by
  simp [column, (h a).mpr (.inl rfl)]

theorem Edge.pos (h : M.Edge s a b) (hca : c ≠ a) (hcb : c ≠ b) : 0 < M.column c s := by
  have hn : M.ord s c ≠ 0 := fun he => ((h c).mp he).elim hca hcb
  unfold column
  exact_mod_cast Nat.pos_of_ne_zero hn

private theorem area_pos (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : M.Edge s b c) (ht : M.Edge t a b) : 0 < M.area a b c := by
  unfold area
  apply sum_pos' (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨s,mem_univ _,sum_pos' (fun _ _ => abs_nonneg _) ⟨t,mem_univ _,?_⟩⟩
  rw [hs.zero, hs.flip.zero, ht.zero, ht.flip.zero, sub_zero, sub_zero,
      sub_zero, mul_zero, sub_zero]
  exact abs_pos.mpr (mul_pos (hs.pos hab hac) (ht.pos hac.symm hbc.symm)).ne'

private theorem area_next {u v : ℚ} (hu : 0 ≤ u)
    (hd : ∀ z, M.column d z = M.column b z + u*(M.column a z - M.column b z)
      + v*(M.column c z - M.column b z)) :
    M.area b c d = u * M.area a b c := by
  unfold area
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hd i, hd j, ← abs_of_nonneg hu, ← abs_mul, abs_of_nonneg hu]
  congr 1
  ring

private theorem area_prev {u v : ℚ} (hv : 0 ≤ v)
    (he : ∀ z, M.column e z = M.column b z + u*(M.column a z - M.column b z)
      + v*(M.column c z - M.column b z)) :
    M.area e a b = v * M.area a b c := by
  unfold area
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he i, he j, ← abs_of_nonneg hv, ← abs_mul, abs_of_nonneg hv]
  congr 1
  ring

/-- At the chosen corner the two adjacent area ratios are at least one. -/
theorem Incidence.choosePentagon (h : M.Incidence) (hrank : M.affineRank ≤ 2) :
    ∃ a b c d e s t p r q, Five a b c d e ∧ Five s t p r q ∧ M.Edge s b c ∧ M.Edge t a b ∧
      M.Edge p c d ∧ M.Edge r e a ∧ M.Edge q d e ∧
      1 ≤ M.column d s / M.column a s ∧ 1 ≤ M.column e t / M.column c t := by
  classical
  let vertices := univ.filter fun w : Fin 5 × Fin 5 × Fin 5 => M.Corner w.1 w.2.1 w.2.2
  have hv : vertices.Nonempty := by
    obtain ⟨a,b,c,hc⟩ := h.corner
    exact ⟨(a,b,c),mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  obtain ⟨⟨a,b,c⟩,hmem,hmin⟩ :=
    exists_min_image vertices (fun w => M.area w.1 w.2.1 w.2.2) hv
  have least (x y z : Fin 5) (hc : M.Corner x y z) : M.area a b c ≤ M.area x y z :=
    hmin (x,y,z) (mem_filter.mpr ⟨mem_univ _,hc⟩)
  obtain ⟨d,e,s,t,p,r,q,cols,rows,hs,ht,hp,hr,hq⟩ := h.cycle (mem_filter.mp hmem).2
  refine ⟨a,b,c,d,e,s,t,p,r,q,cols,rows,hs,ht,hp,hr,hq,?_⟩
  obtain ⟨hab,hac,_,hae,hbc,hbd,hbe,hcd,_,_⟩ := cols
  obtain ⟨_,hsp,_,_,_,htr,_,_,_,_⟩ := rows
  have hs₀ := hs.pos hab hac
  have ht₀ := ht.pos hac.symm hbc.symm
  have coord := M.interpolate hrank hs.zero hs.flip.zero ht.zero ht.flip.zero hs₀ ht₀
  have hp₀ := area_pos hab hac hbc hs ht
  constructor
  · have hlo := least b c d ⟨hbc,hcd,hbd,p,s,hsp.symm,hp,hs⟩
    have hpos := div_nonneg (hs.pos hbd.symm hcd.symm).le hs₀.le
    rw [area_next hpos (coord d)] at hlo
    exact (mul_le_mul_iff_left₀ hp₀).mp (by rw [one_mul]; exact hlo)
  · have hlo := least e a b ⟨hae.symm,hab,hbe.symm,t,r,htr,ht,hr⟩
    have hpos := div_nonneg (ht.pos hae.symm hbe.symm).le ht₀.le
    rw [area_prev hpos (coord e)] at hlo
    exact (mul_le_mul_iff_left₀ hp₀).mp (by rw [one_mul]; exact hlo)

end SpanningCurves.OrderArray
