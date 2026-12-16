-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Proofs.QuadFrame
import Mathlib.Tactic.Linarith

/-!
# The quadrilateral case of Theorem 4

The row names are chosen from the signs of a relation on the four coordinates.
We treat the four-vertex and missing-vertex cases of Appendix C. The same
overlap estimate applies to the last two columns in either case.
-/

@[expose] public section

namespace SpanningCurves

open Finset

namespace Quadrilateral
namespace Frame

/-- Exchange the two coordinates on the left. -/
private def swap (F : Frame) : Frame where
  A := F.B
  B := F.A
  C := F.C
  D := F.D
  a := F.b
  b := F.a
  c := F.c
  e := F.e
  d := F.d
  k := F.k
  ha := F.hb
  hb := F.ha
  hc := F.hc
  he := F.he
  hd := F.hd
  hk := F.hk
  rowA := F.rowB
  rowB := F.rowA
  rowC := F.rowC
  rowD := F.rowD
  sepAC := F.sepBC
  sepAD := F.sepBD
  sepBC := F.sepAC
  sepBD := F.sepAD
  total i := by linarith only [F.total i]
  rel i := by linarith only [F.rel i]
  pair i j hij := by linarith only [F.pair i j hij]

/-- Exchange the sides of the relation. -/
private def turn (F : Frame) : Frame where
  A := F.C
  B := F.D
  C := F.A
  D := F.B
  a := F.c
  b := F.e
  c := F.a
  e := F.b
  d := F.d
  k := F.k
  ha := F.hc
  hb := F.he
  hc := F.ha
  he := F.hb
  hd := F.hd
  hk := F.hk
  rowA := F.rowC
  rowB := F.rowD
  rowC := F.rowA
  rowD := F.rowB
  sepAC := F.sepAC.symm
  sepAD := F.sepBC.symm
  sepBC := F.sepAD.symm
  sepBD := F.sepBD.symm
  total i := by linarith only [F.total i]
  rel i := (F.rel i).symm
  pair i j hij := by linarith only [F.pair i j hij]

variable (F : Frame) {x y z p q : Fin 5}

private theorem posB {i : Fin 5} (h : F.A i = 0) : 0 < F.B i := by
  by_contra! hb
  have hr := F.rel i
  rw [h, hb.antisymm (F.rowB.nn i), mul_zero, mul_zero] at hr
  have hnC := mul_nonneg F.hc.le (F.rowC.nn i)
  have hnD := mul_nonneg F.he.le (F.rowD.nn i)
  have hc : F.C i = 0 := by
    apply (mul_eq_zero.mp (show F.c * F.C i = 0 by linarith only [hr, hnC, hnD])).resolve_left
    exact F.hc.ne'
  have hd : F.D i = 0 := by
    apply (mul_eq_zero.mp (show F.e * F.D i = 0 by linarith only [hr, hnC, hnD])).resolve_left
    exact F.he.ne'
  linarith only [F.total i, h, hb, hc, hd, F.hd, F.hk]

private theorem posA {i : Fin 5} (h : F.B i = 0) : 0 < F.A i := F.swap.posB h

private theorem posC {i : Fin 5} (h : F.D i = 0) : 0 < F.C i := F.turn.posA h

private theorem different {U : Fin 5 → ℚ} {i j : Fin 5} (hi : 0 < U i) (hj : U j = 0) :
    i ≠ j := fun hij => hi.ne' ((congrArg U hij).trans hj)

/-- The three vertices AC, AD, BC, with the fourth vertex left unspecified. -/
private structure Three (F : Frame) (x y z : Fin 5) : Prop where
  xB : F.B x = 0
  xD : F.D x = 0
  yB : F.B y = 0
  yC : F.C y = 0
  zA : F.A z = 0
  zD : F.D z = 0

private theorem Three.turn {F : Frame} (h : Three F x y z) : Three F.turn x z y :=
  ⟨h.xD, h.xB, h.zD, h.zA, h.yC, h.yB⟩

/-- Compare B coordinates by bounding the opposite side of the relation
above and below by the same multiple of the sum of its coordinates. -/
private theorem compareB {i j : Fin 5} {t : ℚ} (ht : 0 < t) (hj : F.A j = 0)
    (hi' : F.c * F.C i + F.e * F.D i ≤ t * (F.C i + F.D i))
    (hj' : t * (F.C j + F.D j) ≤ F.c * F.C j + F.e * F.D j) :
    F.B i ≤ F.B j := by
  have h := F.rel j
  rw [hj, mul_zero] at h
  have hs : F.A i + F.B i + F.C i + F.D i = F.B j + F.C j + F.D j := by
    linarith only [F.total i, F.total j, hj]
  apply le_of_mul_le_mul_left _ (add_pos F.hb ht)
  linarith only [F.rel i, h, hi', hj', congrArg (t * ·) hs,
    mul_nonneg (add_pos F.ha ht).le (F.rowA.nn i)]

/-- Comparison of the A coordinates of AC and AD, with denominators cleared. -/
private theorem compareA (hce : F.c ≤ F.e) (hxD : F.D x = 0)
    (hyB : F.B y = 0) (hyC : F.C y = 0) : F.A x ≤ F.A y := by
  apply F.swap.compareB F.hc hyB
  · simp [swap, hxD]
  · simpa [swap, hyC] using mul_le_mul_of_nonneg_right hce (F.rowD.nn y)

private theorem pairA (i j : Fin 5) (hij : i ≠ j) : min (F.A i) (F.A j) ≤ 3 * F.k := by
  linarith only [F.pair i j hij, le_min (F.rowB.nn i) (F.rowB.nn j),
    le_min (F.rowC.nn i) (F.rowC.nn j), le_min (F.rowD.nn i) (F.rowD.nn j)]

private theorem smallA (h : Three F x y z) (hab : F.a ≤ F.b) (hce : F.c ≤ F.e)
    (hxq : x ≠ q) (hyq : y ≠ q) : F.A q ≤ F.k := by
  have hxy := different (F.posC h.xD) h.yC
  have hxz := different (F.posA h.xB) h.zA
  have hc : F.C x ≤ F.C z := F.turn.compareA hab h.xB h.zD h.zA
  have hc' : F.C x ≤ 3 * F.k := by
    rw [← min_eq_left hc]
    exact F.turn.pairA x z hxz
  have ha : F.k < F.A x := by
    linarith only [hc', F.total x, h.xB, h.xD, F.hd, F.hk]
  have hy := ha.trans_le (F.compareA hce h.xD h.yB h.yC)
  by_contra! hq
  exact (F.rowA.triple x y q hxy hxq hyq).not_gt (lt_min ha (lt_min hy hq))

/-- Upper bound on B at every column, in terms of the vertex BD. -/
private theorem boundB (hce : F.c ≤ F.e) (i : Fin 5) :
    (F.b + F.e) * F.B i ≤ F.e * F.d := by
  linarith only [F.rel i, congrArg (F.e * ·) (F.total i),
    mul_le_mul_of_nonneg_right hce (F.rowC.nn i),
    mul_nonneg (add_pos F.ha F.he).le (F.rowA.nn i)]

/-- The smaller B and D coordinates together lose at most the total
A and C coordinates of the two columns. -/
private theorem overlap (hab : F.a ≤ F.b) (hce : F.c ≤ F.e) (hpq : p ≠ q)
    (hsmall : F.A p + F.C p + F.A q + F.C q ≤ 2 * F.k) : False := by
  have cross (i j : Fin 5) : F.B i + F.D j ≤ F.d := by
    have hD : (F.e + F.b) * F.D j ≤ F.b * F.d := F.turn.boundB hab j
    apply le_of_mul_le_mul_left _ (add_pos F.hb F.he)
    linarith only [F.boundB hce i, hD]
  have hmin : F.d - 2 * F.k ≤ min (F.B p) (F.B q) + min (F.D p) (F.D q) := by
    rcases min_choice (F.B p) (F.B q) with hb | hb <;>
      rcases min_choice (F.D p) (F.D q) with hd | hd <;>
        linarith only [hb, hd, F.total p, F.total q, hsmall, cross p q, cross q p,
          cross p p, cross q q]
  linarith only [F.hd, F.pair p q hpq, hmin, le_min (F.rowA.nn p) (F.rowA.nn q),
    le_min (F.rowC.nn p) (F.rowC.nn q)]

/-- When all four vertices occur, compare BD to a column outside the four. -/
private theorem full (hab : F.a ≤ F.b) (hce : F.c ≤ F.e) (h : Three F x y z)
    (hpA : F.A p = 0) (hpC : F.C p = 0) : False := by
  have hcard : ({x, y, z, p} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card :=
    card_le_four.trans_lt (by simp)
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, mem_singleton, not_or] at hq
  have ha := F.smallA h hab hce (Ne.symm hq.1) (Ne.symm hq.2.1)
  have hc : F.C q ≤ F.k := F.turn.smallA h.turn hce hab (Ne.symm hq.1) (Ne.symm hq.2.2.1)
  apply F.overlap hab hce (Ne.symm hq.2.2.2)
  linarith only [hpA, hpC, ha, hc]

/-- A point on the edge A = 0 has B at least the smaller of B at BC
and B at a point on the edge C = 0. -/
private theorem betweenB (hzD : F.D z = 0) (hpA : F.A p = 0) (hqC : F.C q = 0) :
    min (F.B z) (F.B q) ≤ F.B p := by
  rcases le_total F.c F.e with h | h
  · apply (min_le_left _ _).trans
    apply F.compareB F.hc hpA
    · simp [hzD]
    · rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (F.rowD.nn p))
  · apply (min_le_right _ _).trans
    apply F.compareB F.he hpA
    · simp [hqC]
    · rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h (F.rowC.nn p)) le_rfl

/-- If BD is missing, the overlaps on the two incident edges force the
coefficient order. Otherwise the row B has three entries larger than k. -/
private theorem ordered (h : Three F x y z) (hpA : F.A p = 0) (hqC : F.C q = 0)
    (hyq : y ≠ q) (hzp : z ≠ p) (hpq : p ≠ q) : F.a ≤ F.b := by
  by_contra! hba
  have hc : F.C z ≤ F.C x := F.swap.turn.compareA hba.le h.zA h.xD h.xB
  have hxz := different (F.posA h.xB) h.zA
  have hc' : F.C z ≤ 3 * F.k := by
    rw [← min_eq_left hc]
    exact F.turn.pairA z x hxz.symm
  have hz : F.k < F.B z := by
    linarith only [hc', F.total z, h.zA, h.zD, F.hd, F.hk]
  have ha : F.A q ≤ F.A y := by
    apply F.swap.compareB F.he h.yB
    · simp [swap, hqC]
    · simp [swap, h.yC]
  have hd : F.D q ≤ F.D y := by
    apply F.turn.compareB F.ha h.yC
    · simp only [turn, mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hba.le (F.rowB.nn q))
    · simp [turn, h.yB]
  have hpair := F.pair q y hyq.symm
  rw [min_eq_left ha, min_eq_left hd] at hpair
  have hq : F.k < F.B q := by
    linarith only [hpair, F.total q, hqC, F.hd, F.hk, le_min (F.rowB.nn q) (F.rowB.nn y),
      le_min (F.rowC.nn q) (F.rowC.nn y)]
  have hp := (lt_min hz hq).trans_le (F.betweenB h.zD hpA hqC)
  have hzq : z ≠ q := different (F.posC h.zD) hqC
  exact (F.rowB.triple z p q hzp hzq hpq).not_gt (lt_min hz (lt_min hp hq))

/-- The two extra columns are on the edges A = 0 and C = 0 respectively. -/
private theorem edges (h : Three F x y z) (hpA : F.A p = 0) (hqC : F.C q = 0)
    (hyq : y ≠ q) (hzp : z ≠ p) (hpq : p ≠ q) : False := by
  have hab := F.ordered h hpA hqC hyq hzp hpq
  have hce : F.c ≤ F.e := F.turn.ordered h.turn hqC hpA hzp hyq hpq.symm
  have ha := F.smallA h hab hce (different (F.posC h.xD) hqC) hyq
  have hc : F.C p ≤ F.k := F.turn.smallA h.turn hce hab (different (F.posA h.xB) hpA) hzp
  apply F.overlap hab hce hpq
  linarith only [ha, hc, hpA, hqC]

private theorem other {U : Fin 5 → ℚ} {k : ℚ} (h : Row k U) (i : Fin 5) :
    ∃ j, i ≠ j ∧ U j = 0 := by
  obtain ⟨s, t, hst, hs, ht⟩ := h.two
  by_cases his : i = s
  · exact ⟨t, his ▸ hst, ht⟩
  · exact ⟨s, his, hs⟩

private theorem count {U : Fin 5 → ℚ} {k : ℚ} (h : Row k U) :
    2 ≤ (univ.filter fun i => U i = 0).card := by
  obtain ⟨s, t, hst, hs, ht⟩ := h.two
  exact one_lt_card_iff.mpr ⟨s, t, by simp [hs], by simp [ht], hst⟩

/-- When BD is absent, the zero sets of A and C are disjoint, each of size
at least two. Hence at most one column lies outside their union. -/
private theorem unique_outside (hn : ¬ ∃ i, F.A i = 0 ∧ F.C i = 0)
    {i j : Fin 5} (hiA : F.A i ≠ 0) (hiC : F.C i ≠ 0)
    (hjA : F.A j ≠ 0) (hjC : F.C j ≠ 0) : i = j := by
  let S := univ.filter fun i => F.A i = 0
  let T := univ.filter fun i => F.C i = 0
  have hst : Disjoint S T := disjoint_left.mpr fun r hs ht =>
    hn ⟨r, (mem_filter.mp hs).2, (mem_filter.mp ht).2⟩
  have hcard : (univ \ (S ∪ T)).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hst,
      card_univ, Fintype.card_fin]
    have hs : 2 ≤ S.card := count F.rowA
    have ht : 2 ≤ T.card := count F.rowC
    omega
  apply card_le_one.mp hcard
  · simp [S, T, hiA, hiC]
  · simp [S, T, hjA, hjC]

/-- BD must occur. Otherwise AC is the unique column off both edges,
and the second zeros of B and D give AD and BC. -/
private theorem vertex : ∃ i, F.A i = 0 ∧ F.C i = 0 := by
  by_contra hn
  obtain ⟨x, hxB, hxC⟩ := F.sepBC.1
  obtain ⟨w, hwD, hwA⟩ := F.sepAD.2
  have hxA := F.posA hxB
  have hxw := F.unique_outside hn hxA.ne' hxC.ne' hwA.ne' (F.posC hwD).ne'
  subst w
  obtain ⟨y, hxy, hyB⟩ := other F.rowB x
  obtain ⟨z, hxz, hzD⟩ := other F.rowD x
  have hyC : F.C y = 0 := by
    by_contra hy
    exact hxy (F.unique_outside hn hxA.ne' hxC.ne' (F.posA hyB).ne' hy)
  have hzA : F.A z = 0 := by
    by_contra hz
    exact hxz (F.unique_outside hn hxA.ne' hxC.ne' hz (F.posC hzD).ne')
  obtain ⟨p, hzp, hpA⟩ := other F.rowA z
  obtain ⟨q, hyq, hqC⟩ := other F.rowC y
  have hpq : p ≠ q := fun heq => hn ⟨q, heq ▸ hpA, hqC⟩
  exact F.edges ⟨hxB, hwD, hyB, hyC, hzA, hzD⟩ hpA hqC hyq hzp hpq

/-- Obtain all four vertices by renaming the coordinates. -/
private theorem impossible (hab : F.a ≤ F.b) (hce : F.c ≤ F.e) : False := by
  obtain ⟨x, hxD, hxB⟩ := F.swap.turn.swap.vertex
  obtain ⟨y, hyB, hyC⟩ := F.swap.vertex
  obtain ⟨z, hzD, hzA⟩ := F.turn.swap.vertex
  obtain ⟨p, hpA, hpC⟩ := F.vertex
  exact F.full hab hce ⟨hxB, hxD, hyB, hyC, hzA, hzD⟩ hpA hpC

end Frame
end Quadrilateral

/-- The four merged rows case of Theorem 4, Appendix C. The row and overlap
hypotheses already supply the needed consequences of the Wronskian bounds.
The row zeros, separation and rank give the quadrilateral configuration. -/
theorem four_merged_bound (M : OrderArray (Fin 4) 4) (χ : ℤ)
    (hrank : M.affineRank ≤ 2)
    (hsep : ∀ i j : Fin 4, i ≠ j → ∀ a b, a ≠ b →
          M.ord i a = 0 → M.ord i b = 0 → M.ord j a = 0 → M.ord j b = 0 → False)
    (hrow : ∀ i, 2 ≤ (univ.filter fun j => M.ord i j = 0).card)
    (hχ : 0 < χ) (hd : 5 * χ < (M.d : ℤ))
    (hp : ∀ i j, i ≠ j → ((∑ p, min (M.ord p i) (M.ord p j) : ℕ) : ℤ) ≤ 3*χ)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((∑ p, min (M.ord p i) (min (M.ord p j) (M.ord p k)) : ℕ) : ℤ) ≤ χ) :
    False := by
  obtain ⟨F, hab, hce⟩ := Quadrilateral.exists_frame M χ hrank hsep hrow hχ hd hp ht
  exact F.impossible hab hce

end SpanningCurves
