-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace SpanningCurves

private theorem slope_pos {slope other width : ℚ}
    (ho : -1 < other) (hs : -1 < slope) (hw : 1 ≤ width)
    (hm : 0 < 1 + slope - (1 - slope * other) * width) : 0 < slope := by
  by_contra! hn
  have hs' : slope * (1 + other) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
  have hp : 0 < 1 - slope * other := by linarith
  nlinarith only [hm, hs', mul_le_mul_of_nonneg_left hw hp.le]

/-- The signs of the two remaining slacks give the orientation at B. -/
theorem pentagon_orientation {μ ν x y a b : ℚ}
    (hm : -1 < μ) (hn : -1 < ν) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : a = 1 + μ*y) (hb : b = 1 + ν*x)
    (hk : 0 < 1 + μ - (1-μ*ν)*x) (hh : 0 < 1 + ν - (1-ν*μ)*y) :
    x*y < a*b := by
  have hμ := slope_pos hn hm hx hk
  have hν := slope_pos hm hn hy hh
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have hb₁ : 1 < b := by linarith only [hb, mul_pos hν hx₀]
  have hl : b-y < a*b-x*y := by
    rw [ha, hb]
    nlinarith only [mul_pos hy₀ hk]
  have hr : a-x < a*b-x*y := by
    rw [ha, hb]
    nlinarith only [mul_pos hx₀ hh]
  by_contra! hf
  have hby : b < y := by linarith only [hl,hf]
  have hax : a < x := by linarith only [hr,hf]
  nlinarith only [hr, mul_pos (sub_pos.mpr hb₁) (sub_pos.mpr hax),
    mul_pos hx₀ (sub_pos.mpr hby)]

private theorem first_positive {s t p r μ ν h x y a b Q α β : ℚ}
    (hQ : 0 < Q) (hp : 0 < p) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hμ : 0 < μ) (hν : 0 < ν) (hb : 0 < b) (hx : 0 < x)
    (hs₁ : s ≤ 1) (hdet : x*y < a*b)
    (hd : α*y + β*a = Q) (he : α*b + β*x = Q)
    (halpha : α = s + μ*p - r)
    (hB : p + r + Q = 5) (hD : s*y + t*a + h = 5)
    (hEA : min r (min (r*(1+ν)) h) ≤ 1)
    (hAB : min (p*(1+μ)) p + min (Q-α) Q < 3)
    (hDE : min (s*y) (s*b) + min (t*a) (t*x) ≤ 3) :
    0 < α ∧ x < a ∧ 1 < μ*p := by
  have ident : α * (a*b-x*y) = Q*(a-x) := by
    linear_combination a * he - x * hd
  rw [min_eq_right (show p ≤ p*(1+μ) by nlinarith only [mul_pos hp hμ])] at hAB
  have pos : 0 < α := by
    by_contra! hn
    rw [min_eq_right (by linarith : Q ≤ Q-α)] at hAB
    have hr₂ : 2 ≤ r := by linarith only [hAB, hB]
    have hh : h ≤ 1 := by
      rw [min_le_iff, min_le_iff] at hEA
      rcases hEA with hr₁ | hr₁ | hh
      · linarith
      · nlinarith only [hr₂, hr₁, mul_pos hr hν]
      · exact hh
    have hax : a ≤ x := by
      by_contra! hax
      linarith only [ident, mul_pos hQ (sub_pos.mpr hax),
        mul_nonpos_of_nonpos_of_nonneg hn (sub_pos.mpr hdet).le]
    have hyb : y < b := by
      by_contra! hby
      exact hdet.not_ge ((mul_le_mul_of_nonneg_right hax hb.le).trans
        (mul_le_mul_of_nonneg_left hby hx.le))
    rw [min_eq_left (mul_le_mul_of_nonneg_left hyb.le hs.le),
      min_eq_left (mul_le_mul_of_nonneg_left hax ht.le)] at hDE
    linarith only [hDE, hh, hD]
  rw [min_eq_left (by linarith : Q-α ≤ Q)] at hAB
  have hxa : x < a := by
    by_contra! hax
    linarith only [ident, mul_pos pos (sub_pos.mpr hdet),
      mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr hax)]
  exact ⟨pos, hxa, by linarith only [hAB, hB, halpha, hs₁]⟩

private theorem small_entry {s t p μ ν k x y a b : ℚ}
    (hp : 0 < p) (hs : 0 < s) (hμ : 0 < μ)
    (hs₁ : s ≤ 1) (hμp : 1 < μ*p)
    (ha : a = 1 + μ*y) (hb : b = 1 + ν*x) (hxa : x < a)
    (hk : k = p*(1 + μ - (1 - μ*ν)*x))
    (hE : s*b + t*x + k = 5)
    (hCD : min p (min (p*(1+μ)) k) ≤ 1)
    (hDE : s*y + t*x ≤ 3) : p ≤ 1 := by
  by_contra! hp₁
  have hk₁ : k ≤ 1 := by
    rw [min_le_iff, min_le_iff] at hCD
    rcases hCD with h₁ | h₂ | h₃
    · linarith
    · nlinarith only [hp₁, hμp, h₂]
    · exact h₃
  have hm : 1 + μ - (1 - μ*ν)*x < μ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← hk, mul_comm p μ]
    exact hk₁.trans_lt hμp
  have hy : ν*x < y := by
    apply lt_of_mul_lt_mul_left _ hμ.le
    nlinarith only [hm, hxa, ha]
  nlinarith only [hDE, hE, hk₁, hs₁, mul_lt_mul_of_pos_left hy hs, congrArg (s * ·) hb]

private theorem far_entry {s p μ ν k x b Q α : ℚ}
    (hs : 0 < s) (hp : 0 < p) (hx : 0 < x) (hμ : 1 < μ) (hν : 1 < ν)
    (hb : b = 1 + ν*x) (hk : k = p*(1 + μ - (1-μ*ν)*x))
    (hA : s + p*(1+μ) + (Q-α) = 5)
    (hAE : min s (s*b) + min (p*(1+μ)) k < 3) : 2 < Q-α := by
  have hb₁ : 1 < b := by nlinarith
  have hprod : 1 < μ*ν := by nlinarith
  have hpk : p*(1+μ) ≤ k := by
    rw [hk]
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith only [mul_pos (sub_pos.mpr hprod) hx]
  rw [min_eq_left (by nlinarith only [mul_pos hs (sub_pos.mpr hb₁)] : s ≤ s*b),
    min_eq_left hpk] at hAE
  linarith only [hAE, hA]

/-- In the coordinates of a least-area triangle, the normalized pentagon
cannot have both a small positive entry on every edge and all adjacent
overlaps strictly below three. The parameters a,b denote the coordinates
of D=(y,a) and E=(b,x), and k,h are the opposite entries of CD,EA. -/
theorem pentagon_impossible
    {s t p r μ ν x y a b Q α β k h : ℚ}
    (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hr : 0 < r) (hQ : 0 < Q)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hm : -1 < μ) (hn : -1 < ν)
    (ha : a = 1 + μ*y) (hb : b = 1 + ν*x) (hdet : x*y < a*b)
    (hk : k = p*(1 + μ - (1-μ*ν)*x)) (hh : h = r*(1 + ν - (1-ν*μ)*y))
    (hk₀ : 0 < k) (hh₀ : 0 < h)
    (hd : α*y + β*a = Q) (he : α*b + β*x = Q)
    (hA : s + p*(1+μ) + (Q-α) = 5) (hB : p+r+Q = 5)
    (hC : t + r*(1+ν) + (Q-β) = 5)
    (hD : s*y + t*a + h = 5) (hE : s*b + t*x + k = 5)
    (hrowBC : min s (min (s*y) (s*b)) ≤ 1)
    (hrowAB : min t (min (t*x) (t*a)) ≤ 1)
    (hrowCD : min p (min (p*(1+μ)) k) ≤ 1)
    (hrowEA : min r (min (r*(1+ν)) h) ≤ 1)
    (hrowDE : min Q (min (Q-α) (Q-β)) ≤ 1)
    (hAB : min (p*(1+μ)) p + min (Q-α) Q < 3)
    (hBC : min (r*(1+ν)) r + min (Q-β) Q < 3)
    (hCD : min t (t*a) + min (r*(1+ν)) h < 3)
    (hDE : min (s*y) (s*b) + min (t*a) (t*x) < 3)
    (hAE : min s (s*b) + min (p*(1+μ)) k < 3) : False := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hy₀ : 0 < y := by linarith only [hy]
  have hμ := slope_pos hn hm hx (pos_of_mul_pos_right (hk ▸ hk₀) hp.le)
  have hν := slope_pos hm hn hy (pos_of_mul_pos_right (hh ▸ hh₀) hr.le)
  have ha₁ : 1 < a := by linarith only [ha, mul_pos hμ hy₀]
  have hb₁ : 1 < b := by linarith only [hb, mul_pos hν hx₀]
  have hs₁ : s ≤ 1 := by
    refine le_trans (le_min le_rfl (le_min ?_ ?_)) hrowBC
    · nlinarith only [mul_le_mul_of_nonneg_left hy hs.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hb₁.le hs.le]
  have ht₁ : t ≤ 1 := by
    refine le_trans (le_min le_rfl (le_min ?_ ?_)) hrowAB
    · nlinarith only [mul_le_mul_of_nonneg_left hx ht.le]
    · nlinarith only [mul_le_mul_of_nonneg_left ha₁.le ht.le]
  obtain ⟨hα, hxa, hμp⟩ := first_positive hQ hp hr hs ht hμ hν
    (by linarith only [hb₁] : 0 < b) hx₀ hs₁ hdet hd he
    (by linarith only [hA, hB]) hB hD hrowEA hAB hDE.le
  obtain ⟨_, hyb, hνr⟩ := first_positive hQ hr hp ht hs hν hμ
    (by linarith only [ha₁] : 0 < a) hy₀ ht₁ (by rw [mul_comm y x, mul_comm b a]; exact hdet)
    (by rw [add_comm]; exact he) (by rw [add_comm]; exact hd)
    (by linarith only [hC, hB]) (by linarith only [hB])
    (by rw [add_comm (t*x)]; exact hE) hrowCD hBC
    (by rw [add_comm, min_comm (t*x), min_comm (s*b)]; exact hDE.le)
  rw [min_eq_left (mul_le_mul_of_nonneg_left hyb.le hs.le),
      min_eq_right (mul_le_mul_of_nonneg_left hxa.le ht.le)] at hDE
  have hp₁ := small_entry hp hs hμ hs₁ hμp ha hb hxa hk hE hrowCD hDE.le
  have hr₁ := small_entry hr ht hν ht₁ hνr hb ha hyb hh
    (by rw [add_comm (t*a)]; exact hD) hrowEA (by rw [add_comm]; exact hDE.le)
  have hμ₁ : 1 < μ := by nlinarith only [hμp, mul_le_mul_of_nonneg_left hp₁ hμ.le]
  have hν₁ : 1 < ν := by nlinarith only [hνr, mul_le_mul_of_nonneg_left hr₁ hν.le]
  have hf := far_entry hs hp hx₀ hμ₁ hν₁ hb hk hA hAE
  have hg := far_entry ht hr hy₀ hν₁ hμ₁ ha hh hC hCD
  rw [min_le_iff, min_le_iff] at hrowDE
  rcases hrowDE with h₁ | h₂ | h₃
  · linarith only [h₁, hα, hf]
  · linarith only [h₂, hf]
  · linarith only [h₃, hg]

end SpanningCurves
