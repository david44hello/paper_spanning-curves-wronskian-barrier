-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.Normalize
import SpanningCurves.Proofs.Pentagon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The five merged rows case of Theorem 4 -/

@[expose] public section
namespace SpanningCurves.OrderArray
open Finset

private theorem slope {v p : ℚ} (hv : 0 < v) (hp : 0 < p) :
    ∃ μ, -1 < μ ∧ v = p*(1+μ) := by
  refine ⟨v / p - 1, ?_, ?_⟩
  · linarith only [div_pos hv hp]
  · rw [add_sub_cancel, mul_div_cancel₀ _ hp.ne']

private theorem on_axis {p μ u v : ℚ} (hp : 0 < p)
    (he : (0 : ℚ) = p + u*(p*(1+μ)-p) + v*(0-p)) :
    v = 1 + μ*u := by
  apply mul_left_cancel₀ hp.ne'
  linear_combination he

/-- Affine interpolation writes the rows in the normalized coordinates of
Appendix C. Apply the small-entry conditions on the five edges and the
overlap bounds on adjacent pairs. -/
theorem five_merged_bound (M : OrderArray (Fin 5) 4) (χ : ℤ)
    (hrank : M.affineRank ≤ 2) (hi : M.Incidence)
    (hd : 0 < M.d) (hχ : 5 * χ < (M.d : ℤ))
    (hpair : ∀ i j, i ≠ j → ((∑ p, min (M.ord p i) (M.ord p j) : ℕ) : ℤ) ≤ 3*χ)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((∑ p, min (M.ord p i) (min (M.ord p j) (M.ord p k)) : ℕ) : ℤ) ≤ χ) :
    False := by
  obtain ⟨A,B,C,D,E,S,T,P,R,Q,cols,rows,hs,ht,hp,hr,hq,hy,hx⟩ := hi.choosePentagon hrank
  have total := M.entry_sum hd rows
  obtain ⟨hAB,hAC,hAD,hAE,hBC,hBD,hBE,hCD,hCE,hDE⟩ := cols
  obtain ⟨hST,hSP,_,_,_,hTR,_,_,hPQ,hRQ⟩ := rows
  have hs₀ := hs.entry_pos hd hAB hAC
  have ht₀ := ht.entry_pos hd hAC.symm hBC.symm
  have hp₀ := hp.entry_pos hd hBC hBD
  have hr₀ := hr.entry_pos hd hBE hAB.symm
  have hq₀ := hq.entry_pos hd hBD hBE
  have hk₀ := hp.entry_pos hd hCE.symm hDE.symm
  have hh₀ := hr.entry_pos hd hDE hAD.symm
  obtain ⟨μ,hm,hPA⟩ := slope (hp.entry_pos hd hAC hAD) hp₀
  obtain ⟨ν,hn,hRC⟩ := slope (hr.entry_pos hd hCE hAC.symm) hr₀
  let α := M.entry B Q - M.entry A Q
  let β := M.entry B Q - M.entry C Q
  have hQA : M.entry A Q = M.entry B Q - α := (sub_sub_cancel _ _).symm
  have hQC : M.entry C Q = M.entry B Q - β := (sub_sub_cancel _ _).symm
  let y := M.column D S / M.column A S
  let a := M.column D T / M.column C T
  let b := M.column E S / M.column A S
  let x := M.column E T / M.column C T
  have coord := entry_interp hrank hs ht hAB hAC hBC
  have sD : M.entry D S = M.entry A S * y := by
    rw [coord D,hs.entry_zero,hs.flip.entry_zero]
    unfold y
    ring
  have sE : M.entry E S = M.entry A S * b := by
    rw [coord E,hs.entry_zero,hs.flip.entry_zero]
    unfold b
    ring
  have tD : M.entry D T = M.entry C T * a := by
    rw [coord D,ht.entry_zero,ht.flip.entry_zero]
    unfold a
    ring
  have tE : M.entry E T = M.entry C T * x := by
    rw [coord E,ht.entry_zero,ht.flip.entry_zero]
    unfold x
    ring
  have ha : a = 1 + μ*y := by
    apply on_axis hp₀
    have he := coord D P
    rw [hp.flip.entry_zero, hp.entry_zero, hPA] at he
    exact he
  have hb : b = 1 + ν*x := by
    apply on_axis hr₀
    have he := coord E R
    rw [hr.entry_zero, hr.flip.entry_zero, hRC] at he
    unfold x b
    linear_combination he
  have hk : M.entry E P = M.entry B P * (1 + μ - (1 - μ*ν)*x) := by
    have he := coord E P
    rw [hPA, hp.entry_zero] at he
    change M.entry E P = M.entry B P + b*_ + x*_ at he
    rw [hb] at he
    linear_combination he
  have hh : M.entry D R = M.entry B R * (1 + ν - (1 - ν*μ)*y) := by
    have he := coord D R
    rw [hRC, hr.flip.entry_zero] at he
    change M.entry D R = M.entry B R + y*_ + a*_ at he
    rw [ha] at he
    linear_combination he
  have hdet := pentagon_orientation hm hn hx hy ha hb
    (pos_of_mul_pos_right (hk ▸ hk₀) hp₀.le) (pos_of_mul_pos_right (hh ▸ hh₀) hr₀.le)
  have hQD : α*y + β*a = M.entry B Q := by
    have he := coord D Q
    rw [hq.entry_zero, hQA, hQC] at he
    unfold y a
    linear_combination he
  have hQE : α*b + β*x = M.entry B Q := by
    have he := coord E Q
    rw [hq.flip.entry_zero, hQA, hQC] at he
    unfold b x
    linear_combination he
  apply pentagon_impossible hs₀ ht₀ hp₀ hr₀ hq₀ hx hy hm hn ha hb hdet hk hh hk₀ hh₀ hQD hQE
  · simpa only [ht.entry_zero,hr.flip.entry_zero,add_zero,hPA,hQA] using total A
  · simpa only [hs.entry_zero,ht.flip.entry_zero,zero_add] using total B
  · simpa only [hs.flip.entry_zero,hp.entry_zero,zero_add,add_zero,hRC,hQC] using total C
  · simpa only [hp.flip.entry_zero,hq.entry_zero,add_zero,sD,tD] using total D
  · simpa only [hr.entry_zero,hq.flip.entry_zero,add_zero,sE,tE] using total E
  · simpa only [sD,sE] using M.entry_triple hd hχ htriple S hAD hAE hDE
  · simpa only [tD,tE] using M.entry_triple hd hχ htriple T hCE hCD hDE.symm
  · simpa only [hPA] using M.entry_triple hd hχ htriple P hAB.symm hBE hAE
  · simpa only [hRC] using M.entry_triple hd hχ htriple R hBC hBD hCD
  · simpa only [hQA,hQC] using M.entry_triple hd hχ htriple Q hAB.symm hBC hAC
  · simpa only [hPA,hQA] using M.entry_pair hd hχ hpair hAB hPQ
  · simpa only [hRC,hQC] using M.entry_pair hd hχ hpair hBC.symm hRQ
  · simpa only [hRC,tD] using M.entry_pair hd hχ hpair hCD hTR
  · simpa only [sD,sE,tD,tE] using M.entry_pair hd hχ hpair hDE hST
  · simpa only [sE,hPA] using M.entry_pair hd hχ hpair hAE hSP

end SpanningCurves.OrderArray
