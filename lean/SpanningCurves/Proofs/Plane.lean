-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The affine plane of order columns -/

@[expose] public section
namespace SpanningCurves.OrderArray
open Finset
variable {B : Type*} [Fintype B] (M : OrderArray B 4)

/-- Interpolate every row at three columns distinguished by two coordinates.
The coordinate projections are surjective on the space of differences,
hence injective by the affine dimension bound. -/
theorem interpolate (hrank : M.affineRank ≤ 2) {a b c : Fin 5} {r s : B}
    (hrb : M.column b r = 0) (hrc : M.column c r = 0)
    (hsa : M.column a s = 0) (hsb : M.column b s = 0)
    (hra : 0 < M.column a r) (hsc : 0 < M.column c s) (v : Fin 5) (t : B) :
    M.column v t = M.column b t +
      (M.column v r / M.column a r)*(M.column a t - M.column b t) +
      (M.column v s / M.column c s)*(M.column c t - M.column b t) := by
  let W := vectorSpan ℚ (Set.range M.column)
  let δ (i : Fin 5) : W := ⟨M.column i - M.column b,
    vsub_mem_vectorSpan ℚ (Set.mem_range_self i) (Set.mem_range_self b)⟩
  let proj : W →ₗ[ℚ] ℚ × ℚ :=
    ((LinearMap.proj r).prod (LinearMap.proj s)).comp W.subtype
  have eval (i : Fin 5) : proj (δ i) = (M.column i r, M.column i s) := by
    change (M.column i r - M.column b r, M.column i s - M.column b s) = _
    rw [hrb, hsb, sub_zero, sub_zero]
  have lift (x y : ℚ) :
      proj ((x / M.column a r) • δ a + (y / M.column c s) • δ c) = (x, y) := by
    rw [map_add, map_smul, map_smul, eval, eval, hrc, hsa]
    ext <;> simp [div_mul_cancel₀ _ hra.ne', div_mul_cancel₀ _ hsc.ne']
  have surj : Function.Surjective proj := fun ⟨x,y⟩ => ⟨_,lift x y⟩
  have he : Module.finrank ℚ W = Module.finrank ℚ (ℚ × ℚ) := by
    have lo := LinearMap.finrank_le_finrank_of_surjective surj
    refine le_antisymm ?_ lo
    rw [Module.finrank_prod, Module.finrank_self]
    exact hrank
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr surj
  have hv := inj ((eval v).trans (lift (M.column v r) (M.column v s)).symm)
  have ht := congrArg (fun w : W => w.val t) hv
  change M.column v t - M.column b t =
    (M.column v r / M.column a r)*(M.column a t - M.column b t) +
    (M.column v s / M.column c s)*(M.column c t - M.column b t) at ht
  linarith only [ht]

/-- Three distinct merged edges cannot meet at one vertex. -/
theorem column_at_most_two (hrank : M.affineRank ≤ 2)
    (hsep : ∀ i j : B, i ≠ j → ∀ a b, a ≠ b →
          M.ord i a = 0 → M.ord i b = 0 → M.ord j a = 0 → M.ord j b = 0 → False)
    (hrow : ∀ i, 2 ≤ (univ.filter fun j => M.ord i j = 0).card)
    (b : Fin 5) : (univ.filter fun i => M.ord i b = 0).card ≤ 2 := by
  by_contra! h
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst⟩ := two_lt_card_iff.mp h
  have hrb := (mem_filter.mp hr).2
  have hsb := (mem_filter.mp hs).2
  have htb := (mem_filter.mp ht).2
  have other (i : B) : ∃ a, a ≠ b ∧ M.ord i a = 0 := by
    obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp (hrow i)
    by_cases hab : a = b
    · exact ⟨c, hab ▸ hac.symm, (mem_filter.mp hc).2⟩
    exact ⟨a, hab, (mem_filter.mp ha).2⟩
  obtain ⟨a,hab,hsa⟩ := other s
  obtain ⟨c,hcb,hrc⟩ := other r
  obtain ⟨v,hvb,htv⟩ := other t
  have hra : M.ord r a ≠ 0 := fun ha => hsep r s hrs a b hab ha hrb hsa hsb
  have hsc : M.ord s c ≠ 0 := fun hc => hsep r s hrs c b hcb hrc hrb hc hsb
  have hta : M.ord t a ≠ 0 := fun ha => hsep s t hst a b hab hsa hsb ha htb
  have hrv : M.ord r v ≠ 0 := fun hv => hsep r t hrt v b hvb hv hrb htv htb
  have hv := M.interpolate hrank (a := a) (b := b) (c := c) (r := r) (s := s)
    (by simp [column, hrb]) (by simp [column, hrc]) (by simp [column, hsa])
    (by simp [column, hsb]) (by unfold column; exact_mod_cast Nat.pos_of_ne_zero hra)
    (by unfold column; exact_mod_cast Nat.pos_of_ne_zero hsc) v t
  simp only [column, htb, htv, Nat.cast_zero, zero_add, sub_zero] at hv
  have h₁ : (0 : ℚ) < M.ord r v := by exact_mod_cast Nat.pos_of_ne_zero hrv
  have h₂ : (0 : ℚ) < M.ord r a := by exact_mod_cast Nat.pos_of_ne_zero hra
  have h₃ : (0 : ℚ) < M.ord t a := by exact_mod_cast Nat.pos_of_ne_zero hta
  exact (add_pos_of_pos_of_nonneg (mul_pos (div_pos h₁ h₂) h₃)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))).ne' hv.symm

end SpanningCurves.OrderArray
