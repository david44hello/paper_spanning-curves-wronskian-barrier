-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

/-! # The signed Newton diagram in two coordinates -/

@[expose] public section
namespace SpanningCurves.LP
open Finset

abbrev Grid := ℤ → ℤ → ℝ

def triangle (n : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc 0 n) ×ˢ (Icc 0 n)).filter (fun p => p.1 + p.2 ≤ n)

theorem mem_triangle {i j n : ℤ} : (i,j) ∈ triangle n ↔ 0 ≤ i ∧ 0 ≤ j ∧ i+j ≤ n := by
  simp only [triangle,mem_filter,mem_product,mem_Icc]
  omega

def Inside (n : ℤ) (q : Grid) : Prop :=
  ∀ i j, q i j ≠ 0 → 0 ≤ i ∧ 0 ≤ j ∧ i+j ≤ n

def Node (q : Grid) (i j : ℤ) : Prop :=
  (q i j ≠ 0 ∨ q (i-1) j ≠ 0 ∨ q i (j-1) ≠ 0) ∧
  ((0 ≤ q i j ∧ 0 ≤ q (i-1) j ∧ 0 ≤ q i (j-1)) ∨
   (q i j ≤ 0 ∧ q (i-1) j ≤ 0 ∧ q i (j-1) ≤ 0))

noncomputable def nodes (n : ℤ) (q : Grid) : ℕ := by
  classical
  exact ((triangle (n+1)).filter (fun p => Node q p.1 p.2)).card

def Seed (n : ℤ) (q : Grid) (a b : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a+b = n ∧ q a b ≠ 0 ∧
  ∀ u v : ℤ, 0 ≤ u → u ≤ a → 0 ≤ v → v ≤ b → 0 < u+v →
    (0 < u ∧ ∃ j, v ≤ j ∧ (u-1)+j ≤ n ∧ q (u-1) j ≠ 0) ∨
    (0 < v ∧ ∃ i, u ≤ i ∧ i+(v-1) ≤ n ∧ q i (v-1) ≠ 0)

def Full (n : ℤ) (q : Grid) (a b : ℤ) : Prop :=
  ∀ i j, a ≤ i → b ≤ j → i+j ≤ n → q i j ≠ 0

end SpanningCurves.LP
