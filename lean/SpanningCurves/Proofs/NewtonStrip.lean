-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.NewtonGap
import Mathlib.Tactic.Linarith

/-! # Endpoint control for extensions

If a gap meets an endpoint, choose the sign at that end opposite the
single old entry in the adjacent triangle. At the upper endpoint the
other entry is outside the entire grid. At the lower endpoint the
corresponding condition can be secured by choosing the direction of
growth, as in the next lemma. -/

@[expose] public section
namespace SpanningCurves.LP

variable {q : Grid} {i b n t l r : ℤ}

private theorem Gap.improves (h : Gap q i b t l r)
    (hi : 0 ≤ i) (hb : 0 ≤ b) (ht : t = n-i) (ho : Optimal n q)
    (e : ℤ) (c : ℝ) (hc : c ≠ 0)
    (hh : nodes n (fill q i l r e c) ≤ nodes n q) : False := by
  have hz := ho.2 _ (h.inside ho.1 hi hb ht) h.preserves hh i l (h.empty l le_rfl h.order)
  exact alt_ne hc e l (by simpa [fill,h.order] using hz)

private theorem Gap.lower (h : Gap q i b t l r)
    (hi : 0 ≤ i) (hb : 0 ≤ b) (ht : t = n-i) (ho : Optimal n q)
    (hfull : ∀ j, b ≤ j → j < t → q (i+1) j ≠ 0)
    (hfar : q (i+1) (b-1) = 0) (hl : l = b) : False := by
  subst l
  have hrt := h.proper rfl
  have hbr := h.order
  have hseed := hfull b le_rfl (hbr.trans_lt hrt)
  have hz := h.empty b le_rfl hbr
  apply h.improves hi hb ht ho b (-q (i+1) b) (neg_ne_zero.mpr hseed)
  apply nodes_exchange i b
  · intro x y hn hm
    obtain ⟨hx,hnew⟩ := h.new_node (neg_ne_zero.mpr hseed) hfull hn hm
    exact ⟨hx,by omega⟩
  · intro _ _
    refine ⟨i+1,b,mem_triangle.mpr ⟨by omega,hb,by omega⟩,?_,?_⟩
    · unfold Node
      rw [add_sub_cancel_right,hfar,hz]
      exact ⟨Or.inl hseed, (le_total 0 (q (i+1) b)).imp
        (fun hpos => ⟨hpos,le_rfl,le_rfl⟩) (fun hneg => ⟨hneg,le_rfl,le_rfl⟩)⟩
    · intro hn
      have hsign := hn.2
      simp only [add_sub_cancel_right,fill,show i+1 ≠ i by omega, false_and, ↓reduceIte,
        and_self, hbr, le_refl, alt, sub_self, Int.zero_emod] at hsign
      apply hseed
      rcases hsign with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ <;> linarith

private theorem Gap.upper (h : Gap q i b t l r)
    (hi : 0 ≤ i) (hb : 0 ≤ b) (ht : t = n-i) (ho : Optimal n q)
    (hfull : ∀ j, b ≤ j → j < t → q (i+1) j ≠ 0)
    (hl : l ≠ b) : False := by
  have hbl := h.left
  have hlr := h.order
  have hrt := h.right
  have hseed := hfull (t-1) (by omega) (by omega)
  apply h.improves hi hb ht ho t (-q (i+1) (t-1)) (neg_ne_zero.mpr hseed)
  apply nodes_exchange i (t+1)
  · intro x y hn hm
    obtain ⟨hx,hnew⟩ := h.new_node (neg_ne_zero.mpr hseed) hfull hn hm
    exact ⟨hx,by omega⟩
  · intro hn hm
    have he := (h.new_node (neg_ne_zero.mpr hseed) hfull hn hm).2
    have heq : r = t := by omega
    subst r
    have hz := h.empty t hlr le_rfl
    have hout : q (i+1) t = 0 := by
      by_contra hne
      have := ho.1 _ _ hne
      omega
    refine ⟨i+1,t,mem_triangle.mpr ⟨by omega,by omega,by omega⟩,?_,?_⟩
    · unfold Node
      rw [add_sub_cancel_right,hout,hz]
      exact ⟨Or.inr (Or.inr hseed), (le_total 0 (q (i+1) (t-1))).imp
        (fun hpos => ⟨le_rfl,le_rfl,hpos⟩) (fun hneg => ⟨le_rfl,le_rfl,hneg⟩)⟩
    · intro hn'
      have hsign := hn'.2
      simp only [add_sub_cancel_right,fill,show i+1 ≠ i by omega, false_and, ↓reduceIte,
        and_self, hlr, le_refl, alt, sub_self, Int.zero_emod] at hsign
      apply hseed
      rcases hsign with ⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩ <;> linarith

/-- An adjacent strip with at least one occupied site must already be full
in an optimal extension, provided its lower end is occupied or unblocked. -/
theorem Optimal.strip (ho : Optimal n q)
    (hi : 0 ≤ i) (hb : 0 ≤ b) (hf : Full n q (i+1) b)
    (hstart : ∃ j, b ≤ j ∧ i+j ≤ n ∧ q i j ≠ 0)
    (hend : q i b ≠ 0 ∨ q (i+1) (b-1) = 0) : Full n q i b := by
  intro x y hx hy hxy
  rcases hx.eq_or_lt with heq | hlt
  · subst x
    intro hz
    obtain ⟨j,hj,hj',hj₀⟩ := hstart
    obtain ⟨l,r,h⟩ := gap_exists (i := i) (t := n-i)
      ⟨j,hj,by omega,hj₀⟩ hy (by omega) hz
    have hfull (v) (hv : b ≤ v) (hv' : v < n-i) : q (i+1) v ≠ 0 :=
      hf _ _ le_rfl hv (by omega)
    by_cases hl : l = b
    · have hz' : q i b = 0 := hl ▸ h.empty l le_rfl h.order
      exact h.lower hi hb rfl ho hfull (hend.resolve_left (not_not.mpr hz')) hl
    · exact h.upper hi hb rfl ho hfull hl
  · exact hf x y (by omega) hy hxy

end SpanningCurves.LP
