-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.Area
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scaling the order columns to have sum five -/

@[expose] public section
namespace SpanningCurves.OrderArray
open Finset

variable (M : OrderArray (Fin 5) 4) {χ : ℤ}

noncomputable def entry (j i : Fin 5) : ℚ := (5 / (M.d : ℚ)) * M.column j i

theorem entry_sum (hd : 0 < M.d) {s t p r q : Fin 5} (h : Five s t p r q)
    (v : Fin 5) : M.entry v s + M.entry v t + M.entry v p + M.entry v r + M.entry v q = 5 := by
  have he : ∑ i, M.entry v i = 5 := by
    simp only [entry, column, ← mul_sum, ← Nat.cast_sum, M.col_sum]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [← h.cover] at he
  obtain ⟨hst,hsp,hsr,hsq,htp,htr,htq,hpr,hpq,hrq⟩ := h
  simpa [hst,hsp,hsr,hsq,htp,htr,htq,hpr,hpq,hrq,add_assoc] using he

theorem entry_pair (hd : 0 < M.d) (hχ : 5*χ < M.d)
    (hp : ∀ i j, i ≠ j → ((∑ p, min (M.ord p i) (M.ord p j) : ℕ) : ℤ) ≤ 3*χ)
    {a b s t : Fin 5} (hab : a ≠ b) (hst : s ≠ t) :
    min (M.entry a s) (M.entry b s) + min (M.entry a t) (M.entry b t) < 3 := by
  have hle : min (M.ord s a) (M.ord s b) + min (M.ord t a) (M.ord t b) ≤
      ∑ i, min (M.ord i a) (M.ord i b) := by
    simpa [hst] using sum_le_sum_of_subset_of_nonneg
      (f := fun i => min (M.ord i a) (M.ord i b))
      (subset_univ ({s,t} : Finset _)) (fun _ _ _ => Nat.zero_le _)
  have hd' : (0 : ℚ) < M.d := by exact_mod_cast hd
  have hscale : (0 : ℚ) ≤ 5 / (M.d : ℚ) := by positivity
  have hh : (5 : ℤ) * ((min (M.ord s a) (M.ord s b) +
      min (M.ord t a) (M.ord t b) : ℕ) : ℤ) < 3 * M.d := by
    have := hp a b hab
    omega
  simp only [entry, column, ← mul_min_of_nonneg _ _ hscale, ← mul_add]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd']
  exact_mod_cast hh

theorem entry_triple (hd : 0 < M.d) (hχ : 5*χ < M.d)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((∑ p, min (M.ord p i) (min (M.ord p j) (M.ord p k)) : ℕ) : ℤ) ≤ χ)
    (p : Fin 5) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (M.entry a p) (min (M.entry b p) (M.entry c p)) ≤ 1 := by
  have hle := single_le_sum (f := fun i => min (M.ord i a) (min (M.ord i b) (M.ord i c)))
    (fun _ _ => Nat.zero_le _) (mem_univ p)
  have hd' : (0 : ℚ) < M.d := by exact_mod_cast hd
  have hscale : (0 : ℚ) ≤ 5 / (M.d : ℚ) := by positivity
  have hh : (5 : ℤ) * (min (M.ord p a) (min (M.ord p b) (M.ord p c)) : ℕ) ≤ M.d := by
    have := ht a b c hab hac hbc
    omega
  simp only [entry, column, ← mul_min_of_nonneg _ _ hscale]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd', one_mul]
  exact_mod_cast hh

variable {M} {s t a b c : Fin 5}

theorem Edge.entry_zero (h : M.Edge s a b) : M.entry a s = 0 := by
  rw [entry, h.zero, mul_zero]

theorem Edge.entry_pos (h : M.Edge s a b) (hd : 0 < M.d) (hca : c ≠ a) (hcb : c ≠ b) :
    0 < M.entry c s := mul_pos (by positivity) (h.pos hca hcb)

theorem entry_interp (hrank : M.affineRank ≤ 2)
    (hs : M.Edge s b c) (ht : M.Edge t a b) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v i : Fin 5) :
    M.entry v i = M.entry b i + (M.column v s / M.column a s)*(M.entry a i - M.entry b i)
      + (M.column v t / M.column c t)*(M.entry c i - M.entry b i) := by
  have he := M.interpolate hrank hs.zero hs.flip.zero ht.zero ht.flip.zero
    (hs.pos hab hac) (ht.pos hac.symm hbc.symm) v i
  simp only [entry]
  linear_combination (5 / (M.d : ℚ)) * he

end SpanningCurves.OrderArray
