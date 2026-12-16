-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.NewtonExtend
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Filling a maximal gap on one strip of the diagram

The strip is the row at coordinate `i`, immediately next to a full
triangle at `i+1`. The second coordinate ranges from `b` to `t = n-i`.
A gap is a maximal interval of zero entries on this strip. -/

@[expose] public section
namespace SpanningCurves.LP
open Finset

structure Gap (q : Grid) (i b t l r : ℤ) : Prop where
  left : b ≤ l
  order : l ≤ r
  right : r ≤ t
  empty : ∀ j, l ≤ j → j ≤ r → q i j = 0
  before : b < l → q i (l-1) ≠ 0
  after : r < t → q i (r+1) ≠ 0
  proper : l = b → r < t

variable {q : Grid} {i b t l r : ℤ}

theorem gap_exists (hn : ∃ j, b ≤ j ∧ j ≤ t ∧ q i j ≠ 0)
    {v : ℤ} (hb : b ≤ v) (ht : v ≤ t) (hz : q i v = 0) :
    ∃ l r, Gap q i b t l r := by
  classical
  let L := (Icc b v).filter (fun a => ∀ j, a ≤ j → j ≤ v → q i j = 0)
  let R := (Icc v t).filter (fun a => ∀ j, v ≤ j → j ≤ a → q i j = 0)
  have hl : L.Nonempty := ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,le_rfl⟩,
    fun j h₁ h₂ => le_antisymm h₁ h₂ ▸ hz⟩⟩
  have hr : R.Nonempty := ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,ht⟩,
    fun j h₁ h₂ => le_antisymm h₁ h₂ ▸ hz⟩⟩
  let l := L.min' hl
  let r := R.max' hr
  obtain ⟨h₁,hleft⟩ := mem_filter.mp (show l ∈ L from min'_mem _ hl)
  obtain ⟨h₂,hright⟩ := mem_filter.mp (show r ∈ R from max'_mem _ hr)
  obtain ⟨hbl,hlv⟩ := mem_Icc.mp h₁
  obtain ⟨hvr,hrt⟩ := mem_Icc.mp h₂
  have he (j) (h₃ : l ≤ j) (h₄ : j ≤ r) : q i j = 0 := by
    rcases le_total j v with hj | hj
    · exact hleft _ h₃ hj
    · exact hright _ hj h₄
  refine ⟨l,r,hbl,hlv.trans hvr,hrt,he,?_,?_,?_⟩
  · intro hlt hzero
    have hp : l-1 ∈ L := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,?_⟩
      intro j hj hj'
      rcases (show j = l-1 ∨ l ≤ j by omega) with rfl | h
      · exact hzero
      · exact hleft j h hj'
    exact (show l ≤ l-1 from min'_le L _ hp).not_gt (by omega)
  · intro hlt hzero
    have hp : r+1 ∈ R := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,?_⟩
      intro j hj hj'
      rcases (show j = r+1 ∨ j ≤ r by omega) with rfl | h
      · exact hzero
      · exact hright j hj h
    exact (show r+1 ≤ r from le_max' R _ hp).not_gt (by omega)
  · intro heq
    obtain ⟨j,hj,hj',hj₀⟩ := hn
    by_contra! h
    exact hj₀ (he j (by omega) (by omega))

noncomputable def alt (c : ℝ) (e j : ℤ) : ℝ :=
  if (j-e) % 2 = 0 then c else -c

private theorem alt_step (c : ℝ) (e j : ℤ) : alt c e j = -alt c e (j-1) := by
  unfold alt
  split <;> split
  · omega
  · simp
  · rfl
  · omega

theorem alt_ne {c : ℝ} (hc : c ≠ 0) (e j : ℤ) : alt c e j ≠ 0 := by
  unfold alt
  split
  · exact hc
  · exact neg_ne_zero.mpr hc

noncomputable def fill (q : Grid) (i l r e : ℤ) (c : ℝ) : Grid :=
  fun x y => if x = i ∧ l ≤ y ∧ y ≤ r then alt c e y else q x y

variable {c : ℝ} {e n : ℤ}

theorem Gap.preserves (h : Gap q i b t l r) : Preserves q (fill q i l r e c) := by
  intro x y hn
  unfold fill
  split
  · rename_i hp
    obtain ⟨rfl,h₁,h₂⟩ := hp
    exact (hn (h.empty _ h₁ h₂)).elim
  · rfl

theorem Gap.inside (h : Gap q i b t l r) (hq : Inside n q)
    (hi : 0 ≤ i) (hb : 0 ≤ b) (ht : t = n-i) :
    Inside n (fill q i l r e c) := by
  intro x y hn
  unfold fill at hn
  split at hn
  · have := h.left
    have := h.right
    omega
  · exact hq x y hn

private theorem Gap.new_position (h : Gap q i b t l r)
    (hfull : ∀ j, b ≤ j → j < t → q (i+1) j ≠ 0)
    {x y : ℤ} (hnew : Node (fill q i l r e c) x y) (hold : ¬Node q x y) :
    x = i ∧ l ≤ y ∧ y ≤ r+1 := by
  obtain ⟨h₁,h₂,h₃⟩ := hnew.old h.preserves hold
  have hor : (x = i ∧ l ≤ y ∧ y ≤ r+1) ∨ (x = i+1 ∧ l ≤ y ∧ y ≤ r) := by
    rcases hnew.1 with hn | hn | hn <;> unfold fill at hn <;> split at hn
    · omega
    · exact (hn h₁).elim
    · omega
    · exact (hn h₂).elim
    · omega
    · exact (hn h₃).elim
  rcases hor with hh | ⟨rfl,hl,hr⟩
  · exact hh
  have := h.left
  have := h.right
  have := h.order
  have := h.proper
  rcases lt_or_ge y t with hyt | hyt
  · exact (hfull y (by omega) hyt h₁).elim
  · exact (hfull (y-1) (by omega) (by omega) h₃).elim

/-- Only a gap touching an endpoint can create a node. -/
theorem Gap.new_node (h : Gap q i b t l r) (hc : c ≠ 0)
    (hfull : ∀ j, b ≤ j → j < t → q (i+1) j ≠ 0)
    {x y : ℤ} (hnew : Node (fill q i l r e c) x y) (hold : ¬Node q x y) :
    x = i ∧ ((l = b ∧ y = b) ∨ (r = t ∧ y = t+1)) := by
  obtain ⟨heq,hl,hr⟩ := h.new_position hfull hnew hold
  subst x
  obtain ⟨h₁,_,h₃⟩ := hnew.old h.preserves hold
  refine ⟨rfl,?_⟩
  by_cases hyl : y = l
  · subst y
    have hbl := h.left
    have heq : l = b := by
      by_contra hne
      exact h.before (by omega) h₃
    exact Or.inl ⟨heq,heq⟩
  by_cases hyr : y = r+1
  · subst y
    have hrt := h.right
    have heq : r = t := by
      by_contra hne
      exact h.after (by omega) h₁
    exact Or.inr ⟨heq,by omega⟩
  have hy : fill q i l r e c i y = alt c e y :=
    by simp [fill,hl,show y ≤ r by omega]
  have hy' : fill q i l r e c i (y-1) = alt c e (y-1) :=
    by simp [fill,show l ≤ y-1 by omega,show y-1 ≤ r by omega]
  exact (alt_ne hc e y ((hy.symm.trans (hnew.compatible (by rw [hy,hy',alt_step]))))).elim

end SpanningCurves.LP
