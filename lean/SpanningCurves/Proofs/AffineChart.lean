-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Defs.P1Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary forms in one affine chart

Choose a direction `[1 : u]` outside the union of the zero loci. After the shear
`(x,y) ↦ (x,y + u x)`, restricting to `y = 1` preserves each degree and all
linear relations. Homogenizing divisibilities in the chart identifies the
orders of the binary forms with root multiplicities.
-/

@[expose] public section

namespace SpanningCurves

open Polynomial Finset
open scoped LinearAlgebra.Projectivization

namespace AffineChart

variable {k : Type*} [Field k] {d : ℕ}

noncomputable def den (u : k) (p : ℙ k (Fin 2 → k)) : k :=
  p.rep 1 - u * p.rep 0

noncomputable def coord (u : k) (p : ℙ k (Fin 2 → k)) : k :=
  p.rep 0 / den u p

/-- There is a direction at infinity missing all the given points. -/
theorem exists_direction [Infinite k] (B : Finset (ℙ k (Fin 2 → k))) :
    ∃ u : k, ∀ p ∈ B, den u p ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (B.image fun p ↦ p.rep 1 / p.rep 0)
  refine ⟨u, fun p hp h ↦ hu (mem_image.mpr ⟨p, hp, ?_⟩)⟩
  have he : p.rep 1 = u * p.rep 0 := sub_eq_zero.mp h
  have hn : p.rep 0 ≠ 0 := by
    intro hz
    apply p.rep_nonzero
    funext i
    fin_cases i <;> simp [he, hz]
  exact (div_eq_iff hn).mpr he

theorem coord_injOn {u : k} {B : Finset (ℙ k (Fin 2 → k))}
    (hu : ∀ p ∈ B, den u p ≠ 0) : Set.InjOn (coord u) (B : Set _) := by
  have normalize (p : ℙ k (Fin 2 → k)) (hp : p ∈ B) :
      den u p • ![coord u p, 1 + u * coord u p] = p.rep := by
    have h : den u p * coord u p = p.rep 0 := mul_div_cancel₀ _ (hu p hp)
    funext i
    fin_cases i
    · exact h
    · change den u p * (1 + u * coord u p) = p.rep 1
      rw [mul_add, mul_one, mul_left_comm (den u p), h]
      exact sub_add_cancel _ _
  intro p hp q hq he
  have he' : (den u p / den u q) • q.rep = p.rep := by
    calc
      _ = (den u p / den u q) • (den u q • ![coord u q, 1 + u * coord u q]) :=
        congrArg ((den u p / den u q) • ·) (normalize q hq).symm
      _ = p.rep := by rw [smul_smul, div_mul_cancel₀ _ (hu q hq), ← he, normalize p hp]
  simpa only [Projectivization.mk_rep] using
    (Projectivization.mk_eq_mk_iff' k p.rep q.rep p.rep_nonzero q.rep_nonzero).mpr ⟨_, he'⟩

/-- Shearing the second variable fixes the first. -/
noncomputable def shear (u : k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C u * MvPolynomial.X 0]

theorem shear_cancel (u : k) (f : MvPolynomial (Fin 2) k) :
    shear (-u) (shear u f) = f := by
  have hi : (shear (-u)).comp (shear u) = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    ext i
    fin_cases i <;> simp [shear, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun hi f

theorem shear_homogeneous (u : k) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) :
    (shear u f).IsHomogeneous d := by
  unfold shear
  have h : ∀ i : Fin 2, (![MvPolynomial.X 0,
      MvPolynomial.X 1 + MvPolynomial.C u * MvPolynomial.X 0] i :
        MvPolynomial (Fin 2) k).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  simpa only [one_mul] using hf.aeval _ h

/-- Restrict to the line parametrized by `(t, 1 + u t)`. -/
noncomputable def chart (u : k) : MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
  (MvPolynomial.aeval ![X, 1]).comp (shear u)

theorem recover (u : k) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) :
    (chart u f).homogenize d = shear u f :=
  homogenize_eq_of_isHomogeneous (shear_homogeneous u hf) rfl

theorem chart_eq_zero_iff (u : k) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) :
    chart u f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  rw [← shear_cancel u f, ← recover u hf, h, homogenize_zero, map_zero]

theorem chart_degree_le (u : k) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) :
    (chart u f).natDegree ≤ d := by
  let q := shear u f
  have hq : q.IsHomogeneous d := shear_homogeneous u hf
  change (MvPolynomial.aeval ![X, 1] q : k[X]).natDegree ≤ d
  rw [q.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hd : m 0 + m 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hq (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, ← C_eq_algebraMap]
  simpa [Finsupp.prod_fintype, Fin.prod_univ_two] using
    (natDegree_C_mul_X_pow_le (q.coeff m) (m 0)).trans ((Nat.le_add_right _ _).trans hd.le)

theorem eval_shear (u : k) (p : ℙ k (Fin 2 → k)) (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval ![p.rep 0, den u p] (shear u f) = MvPolynomial.eval p.rep f := by
  change MvPolynomial.aeval ![p.rep 0, den u p] (shear u f) = MvPolynomial.aeval p.rep f
  unfold shear
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext j
  fin_cases j <;> simp [den]

theorem homogenize_pad {g : k[X]} (h : g.natDegree ≤ d) :
    g.homogenize d =
      g.homogenize g.natDegree * MvPolynomial.X 1 ^ (d - g.natDegree) := by
  simpa only [mul_one, Nat.add_sub_of_le h, homogenize_one] using
    homogenize_mul g 1 le_rfl (show (1 : k[X]).natDegree ≤ d - g.natDegree by simp)

/-- If the degree drops, every term of the homogenization has a factor of
the second variable, so the original form vanishes at `[1 : u]`. -/
theorem chart_degree {u : k} {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d)
    (hu : ∀ p, VanishesAt f p → den u p ≠ 0) :
    (chart u f).natDegree = d := by
  have hle := chart_degree_le u hf
  refine hle.eq_or_lt.resolve_right fun hlt ↦ ?_
  have hw : (![1, u] : Fin 2 → k) ≠ 0 := by
    intro hw
    exact one_ne_zero (congrFun hw 0)
  let p := Projectivization.mk k ![1, u] hw
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k ![1, u] hw
  have hp : den u p = 0 := by
    unfold den p
    rw [← hc]
    simp
  refine hu p ?_ hp
  unfold VanishesAt
  rw [← eval_shear u p, ← recover u hf, homogenize_pad hle]
  simp [hp, zero_pow (Nat.sub_pos_of_lt hlt).ne']

/-- Every affine root gives a projective zero with that coordinate. -/
theorem exists_coord_of_root (u : k) {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d)
    {t : k} (ht : (chart u f).IsRoot t) :
    ∃ p, VanishesAt f p ∧ coord u p = t := by
  have hw : (![t, 1 + u * t] : Fin 2 → k) ≠ 0 := by
    intro hw
    have h0 : t = 0 := congrFun hw 0
    have h1 : 1 + u * t = 0 := congrFun hw 1
    simp [h0] at h1
  let p := Projectivization.mk k ![t, 1 + u * t] hw
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k ![t, 1 + u * t] hw
  have hp : den u p = (c : k) := by
    unfold den p
    rw [← hc]
    change (c : k) * (1 + u * t) - u * ((c : k) * t) = (c : k)
    ring
  have he : coord u p = t := by
    rw [coord, hp, div_eq_iff c.ne_zero]
    unfold p
    rw [← hc]
    exact mul_comm (c : k) t
  refine ⟨p, ?_, he⟩
  have hne : den u p ≠ 0 := hp.symm ▸ c.ne_zero
  unfold VanishesAt
  rw [← eval_shear u p, ← recover u hf, eval_homogenize (chart_degree_le u hf) _ hne]
  change (chart u f).eval (coord u p) * den u p ^ d = 0
  rw [he, show (chart u f).eval t = 0 from ht, zero_mul]

theorem chart_linForm {u : k} {p : ℙ k (Fin 2 → k)} (hp : den u p ≠ 0) :
    chart u (linForm p) = C (den u p) * (X - C (coord u p)) := by
  have he : (C (den u p) : k[X]) * C (coord u p) = C (p.rep 0) := by
    rw [← map_mul, coord, mul_div_cancel₀ _ hp]
  rw [mul_sub, he]
  simp [chart, shear, linForm, den, MvPolynomial.algebraMap_eq]
  ring

/-- A divisor whose degree survives in the chart lifts by homogenization.
Any degree lost by the dividend gives extra factors of the second variable. -/
theorem reflect_dvd (u : k) {f l : MvPolynomial (Fin 2) k} {m : ℕ}
    (hf : f.IsHomogeneous d) (hl : l.IsHomogeneous m)
    (hm : (chart u l).natDegree = m) (h : chart u l ∣ chart u f) : l ∣ f := by
  have hd := homogenize_dvd h
  rw [hm, recover u hl] at hd
  have hs : shear u l ∣ shear u f := by
    rw [← recover u hf, homogenize_pad (chart_degree_le u hf)]
    exact dvd_mul_of_dvd_left hd _
  simpa only [shear_cancel] using _root_.map_dvd (shear (-u)) hs

theorem pow_dvd_iff {u : k} {p : ℙ k (Fin 2 → k)} (hp : den u p ≠ 0)
    {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) (m : ℕ) :
    linForm p ^ m ∣ f ↔ (X - C (coord u p)) ^ m ∣ chart u f := by
  have ha : Associated (chart u (linForm p)) (X - C (coord u p)) := by
    rw [chart_linForm hp]
    exact associated_unit_mul_left _ _ (hp.isUnit.map C)
  have ha' : Associated (chart u (linForm p ^ m)) ((X - C (coord u p)) ^ m) := by
    rw [map_pow]
    exact ha.pow_pow
  rw [← ha'.dvd_iff_dvd_left]
  have hl : (linForm p).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hm : (chart u (linForm p ^ m)).natDegree = 1 * m := by
    rw [map_pow, natDegree_pow, chart_linForm hp, natDegree_C_mul hp, natDegree_X_sub_C,
      mul_one, one_mul]
  exact ⟨_root_.map_dvd (chart u), reflect_dvd u hf (hl.pow m) hm⟩

/-- The projective order at a finite point equals its affine root multiplicity. -/
theorem ordAt_eq {u : k} {p : ℙ k (Fin 2 → k)} (hp : den u p ≠ 0)
    {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d) (hne : f ≠ 0) :
    ordAt f p = rootMultiplicity (coord u p) (chart u f) := by
  have hg := (chart_eq_zero_iff u hf).not.mpr hne
  exact multiplicity_eq_of_dvd_of_not_dvd
    ((pow_dvd_iff hp hf _).mpr (pow_rootMultiplicity_dvd _ _))
    (fun h ↦ pow_rootMultiplicity_not_dvd hg _ ((pow_dvd_iff hp hf _).mp h))

/-- Summing orders over any finite set containing the zero locus counts
each affine root with its multiplicity, hence gives the degree. -/
theorem sum_ordAt [IsAlgClosed k] {u : k} {B : Finset (ℙ k (Fin 2 → k))}
    (hu : ∀ p ∈ B, den u p ≠ 0) {f : MvPolynomial (Fin 2) k}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) (hsupp : ∀ p, VanishesAt f p → p ∈ B) :
    ∑ p ∈ B, ordAt f p = d := by
  classical
  let g := chart u f
  have hs : ∀ t ∈ g.roots, t ∈ B.image (coord u) := by
    intro t ht
    obtain ⟨p, hp, he⟩ := exists_coord_of_root u hf (isRoot_of_mem_roots ht)
    exact mem_image.mpr ⟨p, hsupp p hp, he⟩
  calc
    _ = ∑ p ∈ B, g.roots.count (coord u p) := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [count_roots]
      exact ordAt_eq (hu p hp) hf hne
    _ = ∑ t ∈ B.image (coord u), g.roots.count t := by rw [sum_image (coord_injOn hu)]
    _ = g.roots.card := Multiset.sum_count_eq_card hs
    _ = g.natDegree := (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
    _ = d := chart_degree hf fun p hp ↦ hu p (hsupp p hp)

end AffineChart

open AffineChart in
/-- Put all marks into one affine chart. The columns have sum `d`, the
prescribed powers divide the restricted forms, and linear relations are preserved
and reflected. -/
theorem binary_to_chart {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ}
    (T : P1Tuple k n d) (B : Finset (ℙ k (Fin 2 → k)))
    (hB : (B : Set (ℙ k (Fin 2 → k))) = T.marks) :
    (∀ i, ∑ p ∈ B, ordAt (T.f i) p = d) ∧
    ∃ (g : Fin (n+1) → k[X]) (z : ↥B → k),
       Function.Injective z ∧ (∀ i, (g i).natDegree ≤ d) ∧
       (∀ p : ↥B, ∀ i, (X - C (z p)) ^ ordAt (T.f i) p.val ∣ g i) ∧
       (∀ c : Fin (n+1) → k, ∑ i, c i • g i = 0 ↔ ∑ i, c i • T.f i = 0) := by
  obtain ⟨u, hu⟩ := exists_direction B
  refine ⟨?_, fun i ↦ chart u (T.f i), fun p ↦ coord u p.val, ?_,
    fun i ↦ chart_degree_le u (T.homog i), ?_, ?_⟩
  · intro i
    apply sum_ordAt hu (T.homog i) (T.ne_zero i)
    intro p hp
    change p ∈ (B : Set _)
    rw [hB]
    exact ⟨i, hp⟩
  · exact fun p q h ↦ Subtype.ext (coord_injOn hu p.property q.property h)
  · intro p i
    exact (pow_dvd_iff (hu p.val p.property) (T.homog i) _).mp (pow_multiplicity_dvd _ _)
  · intro c
    have hs : (∑ i, c i • T.f i).IsHomogeneous d := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      rw [MvPolynomial.smul_eq_C_mul]
      exact (T.homog i).C_mul _
    simpa only [map_sum, map_smul] using chart_eq_zero_iff u hs

end SpanningCurves
