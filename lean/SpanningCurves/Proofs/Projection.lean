-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Denumerable

@[expose] public section
namespace SpanningCurves

open Finset

/-- A finite collection of nonzero vectors can be separated from zero by
one functional. At each induction step, perturb along a line and avoid
the finitely many bad parameters. -/
private theorem separate_finite {V : Type*} [AddCommGroup V] [Module ℚ V]
    (targets : Finset V) :
    ∃ f : Module.Dual ℚ V, ∀ v ∈ targets, v ≠ 0 → f v ≠ 0 := by
  classical
  induction targets using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x rest _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hx : x = 0
    · exact ⟨f, by simpa [hx] using hf⟩
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ hx
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert x rest).image fun v => -f v / g v)
    refine ⟨f + t • g, ?_⟩
    intro v hv hv₀ hbad
    change f v + t * g v = 0 at hbad
    by_cases hz : g v = 0
    · have hne : v ≠ x := fun he => hg (he ▸ hz)
      exact hf v (mem_of_mem_insert_of_ne hv hne) hv₀ (by simpa [hz] using hbad)
    · apply ht
      refine mem_image.mpr ⟨v,hv,?_⟩
      exact (div_eq_iff hz).mpr (neg_eq_of_add_eq_zero_right hbad)

/-- For a rational matrix and coefficients over any characteristic-zero
field, project to rational coefficients without changing the support or
the family of vanishing subsums. Rows may be infinite. -/
theorem project_coefficients {K ι J : Type*} [Field K] [CharZero K] [Fintype ι]
    (M : J → ι → ℚ) (c : ι → K) :
    ∃ f : K →ₗ[ℚ] ℚ,
      (∀ i, f (c i) = 0 ↔ c i = 0) ∧
      ∀ S : Finset ι, (∀ j, ∑ i ∈ S, M j i * f (c i) = 0) ↔
        (∀ j, ∑ i ∈ S, (M j i : K) * c i = 0) := by
  classical
  let v (S : Finset ι) (j : J) := ∑ i ∈ S, (M j i : K) * c i
  let nz := {S : Finset ι // ∃ j, v S j ≠ 0}
  choose row hrow using (fun S : nz => S.property)
  let targets := univ.image c ∪ univ.image (fun S : nz => v S.val (row S))
  obtain ⟨f,hf⟩ := separate_finite targets
  have transport (S : Finset ι) (j : J) : f (v S j) = ∑ i ∈ S, M j i * f (c i) := by
    unfold v
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    simpa only [Rat.smul_def, smul_eq_mul, Rat.cast_id] using
      f.map_smul (M j i) (c i)
  refine ⟨f, fun i => ⟨fun he => ?_, fun he => by rw [he, map_zero]⟩, fun S => ?_⟩
  · by_contra hn
    exact hf _ (mem_union_left _ (mem_image_of_mem c (mem_univ i))) hn he
  · constructor
    · intro hz j
      by_contra hj
      let R : nz := ⟨S,j,hj⟩
      have hv : v S (row R) ∈ targets :=
        mem_union_right _ (mem_image_of_mem (fun T : nz => v T.val (row T)) (mem_univ R))
      exact hf _ hv (hrow R) ((transport S (row R)).trans (hz _))
    · intro hz j
      rw [← transport]
      exact (congrArg f (hz j)).trans (map_zero f)

/-- Group repeated columns and descend to the rationals. For monomials,
the labels are exponent triples and the rows are coefficients of their
restrictions to the sum hyperplane. -/
theorem rational_support_reduction {K ι J A : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq A] (label : ι → A) (M : J → A → ℚ) (c : ι → K)
    (hdist : ∃ i j, label i ≠ label j)
    (hzero : ∀ S : Finset ι, (∀ j, ∑ i ∈ S, (M j (label i) : K) * c i = 0) ↔
      S = ∅ ∨ S = univ) :
    ∃ r : A → ℚ, (∀ a ∈ univ.image label, r a ≠ 0) ∧
      ∀ T ⊆ univ.image label, (∀ j, ∑ a ∈ T, M j a * r a = 0) ↔
        T = ∅ ∨ T = univ.image label := by
  classical
  obtain ⟨f, _, hf⟩ := project_coefficients (fun j i => M j (label i)) c
  let r (a : A) := ∑ i : ι with label i = a, f (c i)
  have group (T : Finset A) (j : J) :
      ∑ a ∈ T, M j a * r a =
        ∑ i : ι with label i ∈ T, M j (label i) * f (c i) := by
    rw [← sum_fiberwise_eq_sum_filter]
    refine sum_congr rfl fun a _ => ?_
    unfold r
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have preserved (T : Finset A) (hT : T ⊆ univ.image label) :
      (∀ j, ∑ a ∈ T, M j a * r a = 0) ↔ T = ∅ ∨ T = univ.image label := by
    simp_rw [group]
    rw [hf, hzero]
    constructor
    · rintro (hem | hall)
      · left
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hT ha)
        have hin : i ∈ univ.filter fun i => label i ∈ T :=
          mem_filter.mpr ⟨mem_univ i,ha⟩
        rw [hem] at hin
        exact notMem_empty _ hin
      · right
        apply Subset.antisymm hT
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp (hall.symm ▸ hi : i ∈ univ.filter fun i => label i ∈ T)).2
    · rintro (rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr (filter_true_of_mem fun _ hi => mem_image_of_mem label hi)
  refine ⟨r, ?_, preserved⟩
  intro a ha hz
  have hs := (preserved {a} (singleton_subset_iff.mpr ha)).mp (by simp [hz])
  rcases hs with hem | him
  · exact singleton_ne_empty a hem
  · obtain ⟨i,j,hij⟩ := hdist
    have same (u : ι) : label u = a := by
      apply mem_singleton.mp
      rw [him]
      exact mem_image_of_mem label (mem_univ _)
    exact hij ((same i).trans (same j).symm)

end SpanningCurves
