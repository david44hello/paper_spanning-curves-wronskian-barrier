-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import SpanningCurves.Proofs.ThreeForms
import SpanningCurves.Proofs.Projection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FinCases

/-! # Three marks and the Lebl–Peters inequality

The restriction to the sum hyperplane is written over the rationals.
Preserving its coefficient rows preserves the vanishing of every
partial sum, even if the original coefficients are transcendental. -/

@[expose] public section
namespace SpanningCurves
open Finset MvPolynomial

noncomputable section
private abbrev Exp3 := Fin 3 →₀ ℕ

private def forms : Fin 3 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1, -(X 0 + X 1)]

private def restriction (m : Exp3) : MvPolynomial (Fin 2) ℚ :=
  eval₂ C forms (monomial m 1)

private def restrictionRow (j : Fin 2 →₀ ℕ) (m : Exp3) : ℚ :=
  (restriction m).coeff j

variable {K : Type*} [Field K] [CharZero K]

private theorem eval_restriction (y : Fin 2 → K) (m : Exp3) (c : K) :
    eval y (MvPolynomial.map (Rat.castHom K) (restriction m) * C c) =
      eval ![y 0,y 1,-(y 0 + y 1)] (monomial m c) := by
  have hf : (MvPolynomial.map (Rat.castHom K) ∘ forms) =
      (![X 0, X 1, -(X 0 + X 1)] : Fin 3 → MvPolynomial (Fin 2) K) := by
    funext i
    fin_cases i <;> simp [forms]
  have he : (eval y ∘ (![X 0, X 1, -(X 0 + X 1)] : Fin 3 → MvPolynomial (Fin 2) K)) =
      ![y 0,y 1,-(y 0 + y 1)] := by
    funext i
    fin_cases i <;> simp
  rw [map_mul, eval_C, restriction, map_eval₂, hf, map_monomial, map_one,
    eval₂_comp_right, he, map_monomial, map_one]
  simp only [eval₂_monomial, map_one, one_mul, eval_monomial, mul_comm]

private theorem restrict_iff {ι : Type*} (S : Finset ι) (e : ι → Exp3) (c : ι → K) :
    (∀ x : Fin 3 → K, x 0 + x 1 + x 2 = 0 →
      ∑ i ∈ S, eval x (monomial (e i) (c i)) = 0) ↔
    (∀ j, ∑ i ∈ S, (restrictionRow j (e i) : K) * c i = 0) := by
  let P : MvPolynomial (Fin 2) K :=
    ∑ i ∈ S, MvPolynomial.map (Rat.castHom K) (restriction (e i)) * C (c i)
  have evalP (y : Fin 2 → K) : eval y P =
      ∑ i ∈ S, eval ![y 0,y 1,-(y 0 + y 1)] (monomial (e i) (c i)) := by
    simp only [P, map_sum, eval_restriction]
  have coeffP (j : Fin 2 →₀ ℕ) : P.coeff j =
      ∑ i ∈ S, (restrictionRow j (e i) : K) * c i := by
    unfold P
    rw [coeff_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, coeff_C_mul, mul_comm]
    exact congrArg (· * c i) (coeff_map (Rat.castHom K) (restriction (e i)) j)
  constructor
  · intro hz j
    have he : P = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [evalP, map_zero]
      exact hz _ (by simp)
    rw [← coeffP, he]
    simp
  · intro hz x hx
    have he : P = 0 := MvPolynomial.ext _ _ (fun j => by rw [coeffP, hz]; simp)
    have hrep : (![x 0,x 1,-(x 0 + x 1)] : Fin 3 → K) = x := by
      funext i
      fin_cases i <;> simp [neg_eq_of_add_eq_zero_right hx]
    have h := evalP ![x 0, x 1]
    change eval _ P = ∑ i ∈ S, eval ![x 0,x 1,-(x 0 + x 1)] (monomial (e i) (c i)) at h
    rw [he, map_zero, hrep] at h
    exact h.symm

/- A disjoint decomposition of the real polynomial determines an actual
   subset of its support, with all coefficients unchanged. -/
private theorem no_decomposition (P : MvPolynomial (Fin 3) ℝ)
    (h : ∀ T ⊆ P.support, (∀ x : Fin 3 → ℝ, x 0 + x 1 + x 2 = 0 →
      ∑ m ∈ T, eval x (monomial m (P.coeff m)) = 0) → T = ∅ ∨ T = P.support) :
    LPIndecomposable P := by
  rintro ⟨U,V,hU,_,hu,hv,hdis,heq⟩
  have same (m : Exp3) (hm : m ∈ U.support) : P.coeff m = U.coeff m := by
    have hvm := notMem_support_iff.mp (disjoint_left.mp hdis hm)
    rw [heq]
    simp [hvm]
  have hsub : U.support ⊆ P.support := by
    intro m hm
    rw [mem_support_iff, same m hm]
    exact mem_support_iff.mp hm
  have hsum : ∑ m ∈ U.support, monomial m (P.coeff m) = U := by
    calc
      _ = ∑ m ∈ U.support, monomial m (U.coeff m) :=
        sum_congr rfl fun m hm => by rw [same m hm]
      _ = _ := support_sum_monomial_coeff U
  have hz := h U.support hsub (fun x hx => by rw [← map_sum, hsum]; exact hU.2 x hx)
  rcases hz with h₀ | hall
  · exact hu (support_eq_empty.mp h₀)
  · rw [hall,support_sum_monomial_coeff] at hsum
    exact hv (add_left_cancel (show U + V = U + 0 by rw [← heq, hsum, add_zero]))

private theorem degree_without_factor {d : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (hP : P.IsHomogeneous d) (hne : P ≠ 0)
    (hfree : ∀ r, ∃ m ∈ P.support, m r = 0)
    (α : Exp3) (R : MvPolynomial (Fin 3) ℝ) (hPR : P = monomial α 1 * R) :
    R.totalDegree = d := by
  have ha : α = 0 := by
    ext r
    obtain ⟨m,hm,hr⟩ := hfree r
    have hle : α ≤ m := by
      by_contra hn
      have hne' := mem_support_iff.mp hm
      rw [hPR, coeff_monomial_mul', ite_eq_right hn] at hne'
      exact hne' rfl
    exact Nat.eq_zero_of_le_zero (hr ▸ hle r)
  rw [ha, ← C_apply, map_one, one_mul] at hPR
  rw [← hPR]
  exact hP.totalDegree hne

private theorem real_bound (hLP : LeblPetersTheorem24) {d : ℕ}
    (U : Finset Exp3) (w : Exp3 → ℝ) (hw : ∀ m ∈ U, w m ≠ 0)
    (hdeg : ∀ m ∈ U, m.degree = d) (hfree : ∀ r, ∃ m ∈ U, m r = 0)
    (hzero : ∀ T ⊆ U, (∀ x : Fin 3 → ℝ, x 0 + x 1 + x 2 = 0 →
      ∑ m ∈ T, eval x (monomial m (w m)) = 0) ↔ T = ∅ ∨ T = U) :
    d + 5 ≤ 2 * U.card := by
  classical
  let P : MvPolynomial (Fin 3) ℝ := ∑ m ∈ U, monomial m (w m)
  have hc (m : Exp3) : P.coeff m = if m ∈ U then w m else 0 := by
    simp [P, coeff_monomial]
  have hs : P.support = U := by
    ext m
    rw [mem_support_iff, hc]
    by_cases hm : m ∈ U <;> simp [hm, hw]
  have hP : P.IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ (fun m hm => isHomogeneous_monomial _ (hdeg m hm))
  have hne : P ≠ 0 := by
    obtain ⟨m,hm,_⟩ := hfree 0
    exact fun he => (mem_support_iff.mp (hs.symm ▸ hm : m ∈ P.support)) (by simp [he])
  have hI : LPIdeal P := by
    refine ⟨⟨d,hP⟩,fun x hx => ?_⟩
    unfold P
    rw [map_sum]
    exact (hzero U (Subset.refl U)).mpr (.inr rfl) x hx
  have hind : LPIndecomposable P := by
    apply no_decomposition
    rw [hs]
    intro T hT hz
    apply (hzero T hT).mp
    intro x hx
    refine Eq.trans (sum_congr rfl ?_) (hz x hx)
    intro m hm
    rw [hc, ite_eq_left (hT hm)]
  obtain ⟨α,R,hPR,hbound⟩ := hLP P hI hne hind
  rw [degree_without_factor P hP hne (by rw [hs]; exact hfree) α R hPR, hs] at hbound
  exact hbound

private theorem characteristic_zero_bound (hLP : LeblPetersTheorem24)
    {n d : ℕ} (hd : 0 < d) (e : Fin (n+1) → Exp3) (c : Fin (n+1) → K)
    (hdeg : ∀ i, (e i).degree = d) (hfree : ∀ r : Fin 3, ∃ i, e i r = 0)
    (hzero : ∀ S : Finset (Fin (n+1)), (∀ x : Fin 3 → K, x 0 + x 1 + x 2 = 0 →
        ∑ i ∈ S, eval x (monomial (e i) (c i)) = 0) ↔ S = ∅ ∨ S = univ) :
    d + 3 ≤ 2*n := by
  classical
  have hdist : ∃ i j, e i ≠ e j := by
    by_contra! hall
    have he : e 0 = 0 := by
      ext r
      obtain ⟨i,hi⟩ := hfree r
      rw [hall 0 i]
      exact hi
    have hg := hdeg 0
    simp [he] at hg
    omega
  obtain ⟨r,hr,hsubs⟩ := rational_support_reduction e restrictionRow c hdist
    (fun S => (restrict_iff S e c).symm.trans (hzero S))
  let U := univ.image e
  have hdegU : ∀ m ∈ U, m.degree = d := by
    intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact hdeg i
  have hfreeU : ∀ j, ∃ m ∈ U, m j = 0 := by
    intro j
    obtain ⟨i,hi⟩ := hfree j
    exact ⟨e i,mem_image_of_mem e (mem_univ i),hi⟩
  have hbound : d + 5 ≤ 2 * U.card := by
    refine real_bound hLP U (fun m => (r m : ℝ)) (fun m hm => ?_) hdegU hfreeU ?_
    · exact_mod_cast hr m hm
    intro T hT
    refine (restrict_iff T id (fun m => (r m : ℝ))).trans ?_
    refine Iff.trans ?_ (hsubs T hT)
    apply forall_congr'
    intro j
    change (∑ m ∈ T, (restrictionRow j m : ℝ) * (r m : ℝ)) = 0 ↔ _
    norm_cast
  have hcard : U.card ≤ n + 1 :=
    le_trans card_image_le (by rw [card_univ,Fintype.card_fin])
  omega

end

/-- Theorem 2. Reduce the three marks to linear forms, descend the relation
to rational coefficients and apply Lebl–Peters over the reals. -/
theorem thm2_bound_proved (hLP : LeblPetersTheorem24) {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {n d : ℕ} (_hn : 2 ≤ n) (hd : 0 < d) (T : P1Tuple k n d) (hT : T.Nondegenerate)
    (hB : T.marks.ncard = 3) : d + 3 ≤ 2 * n := by
  obtain ⟨e,c,hdeg,hfree,hzero⟩ := three_forms T hT hB
  exact characteristic_zero_bound hLP hd e c hdeg hfree hzero

end SpanningCurves
