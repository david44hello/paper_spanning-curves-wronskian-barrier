-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Proofs.NewtonGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nodes of a full triangular Newton diagram

For [LP11, Lemma 3.3], compare adjacent signs in each row with their common parent.
A change gives one agreement with that parent. Counting the agreements by child
instead shows that each comes from a change in the parent row or a node.
This bounds the increase of variation by twice the number of new nodes.
On the final row the variation and twice the number of nodes above it together
contribute at least `n + 4`, including two nodes at the ends.
-/

@[expose] public section

namespace SpanningCurves.LP

open Finset

noncomputable section

/-- Node indicator, with the child first and its two parents next. -/
private def mark (c l r : ℝ) : ℕ :=
  if (c ≠ 0 ∨ l ≠ 0 ∨ r ≠ 0) ∧
    ((0 ≤ c ∧ 0 ≤ l ∧ 0 ≤ r) ∨ (c ≤ 0 ∧ l ≤ 0 ∧ r ≤ 0)) then 1 else 0

private def agree (x y : ℝ) : ℕ := if (0 < x ↔ 0 < y) then 1 else 0

private def jump (x y : ℝ) : ℕ := if (0 < x ↔ 0 < y) then 0 else 1

private lemma jump_le (x y p : ℝ) :
    jump x y ≤ agree y p + agree x p := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hp : 0 < p <;>
    simp [jump, agree, hx, hy, hp]

private lemma marked {c l r : ℝ} (s : ℝ) (hn : c ≠ 0 ∨ l ≠ 0 ∨ r ≠ 0)
    (hc : c = 0 ∨ (0 < c ↔ 0 < s)) (hl : l = 0 ∨ (0 < l ↔ 0 < s))
    (hr : r = 0 ∨ (0 < r ↔ 0 < s)) : mark c l r = 1 := by
  apply ite_eq_left
  refine ⟨hn, ?_⟩
  by_cases hs : 0 < s
  · simp only [hs, iff_true] at hc hl hr
    exact Or.inl ⟨hc.elim (fun h => h.ge) le_of_lt, hl.elim (fun h => h.ge) le_of_lt,
      hr.elim (fun h => h.ge) le_of_lt⟩
  · simp only [hs, iff_false, not_lt] at hc hl hr
    exact Or.inr ⟨hc.elim (fun h => h.le) id, hl.elim (fun h => h.le) id,
      hr.elim (fun h => h.le) id⟩

/-- With equal parent signs a matching child makes a node. With opposite signs
it matches just one parent. -/
private lemma interior (c l r : ℝ) (hl : l ≠ 0) :
    agree c l + agree c r ≤ jump l r + 2 * mark c l r := by
  by_cases h : (0 < c ↔ 0 < l) ∧ (0 < c ↔ 0 < r)
  · have hm : mark c l r = 1 :=
      marked c (.inr (.inl hl)) (.inr Iff.rfl) (.inr h.1.symm) (.inr h.2.symm)
    rw [agree, agree, ite_eq_left h.1, ite_eq_left h.2, hm]
    omega
  · by_cases hc : 0 < c <;> by_cases ha : 0 < l <;> by_cases hb : 0 < r <;>
      simp [agree, jump, hc, ha, hb] at h ⊢

private lemma sides (c p : ℝ) (hp : p ≠ 0) :
    agree c p ≤ 2 * mark c p 0 ∧ agree c p ≤ 2 * mark c 0 p := by
  unfold agree
  split
  next h =>
    rw [marked p (.inr (.inl hp)) (.inr h) (.inr Iff.rfl) (.inl rfl),
        marked p (.inr (.inr hp)) (.inr h) (.inl rfl) (.inr Iff.rfl)]
    decide
  next => exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private lemma top_interior (l r : ℝ) (hl : l ≠ 0) :
    1 ≤ jump l r + 2 * mark 0 l r := by
  unfold jump
  split
  next h =>
    rw [marked l (.inr (.inl hl)) (.inl rfl) (.inr Iff.rfl) (.inr h.symm)]
    decide
  next => omega

private def row (q : Grid) (k i : ℕ) : ℝ := q i ((k : ℤ) - i)

private def variation (q : Grid) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, jump (row q k i) (row q k (i + 1))

private def hit (q : Grid) (k i : ℕ) : ℕ :=
  mark (row q k i) (q (i - 1 : ℤ) ((k : ℤ) - i)) (q i ((k : ℤ) - i - 1))

private def level (q : Grid) (k : ℕ) : ℕ := ∑ i ∈ range (k + 1), hit q k i

/-- The coordinates `(k, i) ↦ (i, k - i)` enumerate the triangle through level `n + 1`. -/
private lemma sum_levels (q : Grid) (n : ℕ) :
    (∑ k ∈ range (n + 2), level q k) = nodes (n : ℤ) q := by
  classical
  have h : nodes (n : ℤ) q =
      ∑ p ∈ triangle ((n : ℤ) + 1), if Node q p.1 p.2 then 1 else 0 := by
    simp [nodes]
  unfold level
  rw [h, sum_sigma' (σ := fun _ => ℕ)]
  refine sum_nbij (fun p => ((p.2 : ℤ), (p.1 : ℤ) - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hi
    simp only [mem_sigma, mem_range] at hi
    simp only [mem_triangle]
    omega
  · rintro ⟨k, i⟩ _ ⟨l, j⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain rfl : k = l := by omega
    obtain rfl : i = j := by omega
    rfl
  · rintro ⟨i, j⟩ hp
    rw [mem_coe, mem_triangle] at hp
    refine ⟨⟨(i + j).toNat, i.toNat⟩, ?_, ?_⟩
    · simp only [mem_coe, mem_sigma, mem_range]
      omega
    · simp only [Prod.mk.injEq]
      omega
  · intro p _
    unfold hit row mark Node
    split_ifs <;> rfl

variable {n : ℕ} {q : Grid}

private lemma outside (inside : Inside (n : ℤ) q) {i j : ℤ}
    (h : ¬ (0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ n)) : q i j = 0 := by
  by_contra hn
  exact h (inside i j hn)

private lemma row_ne (full : Full (n : ℤ) q 0 0) {k i : ℕ}
    (hk : k ≤ n) (hi : i ≤ k) : row q k i ≠ 0 :=
  full _ _ (by omega) (by omega) (by omega)

private lemma level_zero (inside : Inside (n : ℤ) q) (full : Full (n : ℤ) q 0 0) :
    level q 0 = 1 := by
  change (∑ i ∈ range 1, hit q 0 i) = 1
  rw [sum_range_one]
  exact marked (q 0 0) (.inl (full 0 0 le_rfl le_rfl (by omega))) (.inr Iff.rfl)
    (.inl (outside inside (by omega))) (.inl (outside inside (by omega)))

/-- Group the old row's changes with the new nodes between the corresponding
parents. The two ends of the new row each have only one parent. -/
private lemma next_level (inside : Inside (n : ℤ) q) (k : ℕ) :
    variation q k + 2 * level q (k + 1) =
      (∑ i ∈ range k, (jump (row q k i) (row q k (i + 1)) +
        2 * mark (row q (k + 1) (i + 1)) (row q k i) (row q k (i + 1)))) +
      2 * mark (row q (k + 1) (k + 1)) (row q k k) 0 +
      2 * mark (row q (k + 1) 0) 0 (row q k 0) := by
  have mid (i : ℕ) : hit q (k + 1) (i + 1) =
      mark (row q (k + 1) (i + 1)) (row q k i) (row q k (i + 1)) := by
    unfold hit row
    congr 1 <;> congr 1 <;> omega
  have last : hit q (k + 1) (k + 1) = mark (row q (k + 1) (k + 1)) (row q k k) 0 := by
    unfold hit row
    congr 1
    · congr 1 <;> omega
    · exact outside inside (by omega)
  have first : hit q (k + 1) 0 = mark (row q (k + 1) 0) 0 (row q k 0) := by
    unfold hit row
    congr 1
    · exact outside inside (by omega)
    · congr 1
      omega
  unfold level variation
  rw [sum_range_succ _ (k + 1), sum_range_succ' (hit q (k + 1)) k, last, first]
  simp only [mid, sum_add_distrib, ← mul_sum]
  omega

/-- A sign change between children contributes one agreement with their shared
parent. Regrouping by child bounds the increase by twice the new node count. -/
private lemma variation_step (inside : Inside (n : ℤ) q) (full : Full (n : ℤ) q 0 0)
    {k : ℕ} (hk : k ≤ n) :
    variation q (k + 1) ≤ variation q k + 2 * level q (k + 1) := by
  let a := row q k
  let b := row q (k + 1)
  rw [next_level inside]
  calc
    variation q (k + 1)
        ≤ ∑ i ∈ range (k + 1), (agree (b (i + 1)) (a i) + agree (b i) (a i)) :=
      sum_le_sum fun i _ => jump_le (b i) (b (i + 1)) (a i)
    _ = (∑ i ∈ range k, (agree (b (i + 1)) (a i) + agree (b (i + 1)) (a (i + 1)))) +
          agree (b (k + 1)) (a k) + agree (b 0) (a 0) := by
      rw [sum_add_distrib, sum_range_succ _ k, sum_range_succ' (fun i => agree (b i) (a i)) k,
        sum_add_distrib]
      omega
    _ ≤ _ := by
      refine Nat.add_le_add (Nat.add_le_add (sum_le_sum ?_) ?_) ?_
      · intro i hi
        exact interior _ _ _ (row_ne full hk (mem_range.mp hi).le)
      · exact (sides _ _ (row_ne full hk le_rfl)).1
      · exact (sides _ _ (row_ne full hk (Nat.zero_le k))).2

private lemma variation_bound (inside : Inside (n : ℤ) q) (full : Full (n : ℤ) q 0 0)
    (k : ℕ) (hk : k ≤ n) :
    variation q k + 2 ≤ 2 * ∑ i ∈ range (k + 1), level q i := by
  induction k with
  | zero => simp [variation, level_zero inside full]
  | succ k ih =>
    have step := variation_step inside full (k := k) (by omega)
    specialize ih (by omega)
    rw [sum_range_succ _ (k + 1)]
    omega

/-- Above the last nonzero row, both ends are nodes and every pair of
consecutive parents gives either a change or a node. -/
private lemma top_bound (inside : Inside (n : ℤ) q) (full : Full (n : ℤ) q 0 0) :
    n + 4 ≤ variation q n + 2 * level q (n + 1) := by
  have hz (i : ℕ) : row q (n + 1) i = 0 := outside inside (by omega)
  have last : mark 0 (row q n n) 0 = 1 :=
    marked (row q n n) (.inr (.inl (row_ne full le_rfl le_rfl)))
      (.inl rfl) (.inr Iff.rfl) (.inl rfl)
  have first : mark 0 0 (row q n 0) = 1 :=
    marked (row q n 0) (.inr (.inr (row_ne full le_rfl (Nat.zero_le n))))
      (.inl rfl) (.inl rfl) (.inr Iff.rfl)
  rw [next_level inside]
  simp only [hz, last, first]
  calc
    n + 4 = (∑ _i ∈ range n, (1 : ℕ)) + 2 * 1 + 2 * 1 := by simp [Nat.add_assoc]
    _ ≤ _ := by
      refine Nat.add_le_add (Nat.add_le_add (sum_le_sum ?_) le_rfl) le_rfl
      intro i hi
      exact top_interior _ _ (row_ne full le_rfl (mem_range.mp hi).le)

/-- The node bound of [LP11, Lemma 3.3] for a full triangle of size `n + 1`. -/
theorem full_count (n : ℕ) (q : Grid) (inside : Inside (n : ℤ) q) (full : Full (n : ℤ) q 0 0) :
    n + 6 ≤ 2 * nodes (n : ℤ) q := by
  have lower := variation_bound inside full n le_rfl
  have upper := top_bound inside full
  rw [← sum_levels, sum_range_succ _ (n + 1)]
  omega

end

end SpanningCurves.LP
