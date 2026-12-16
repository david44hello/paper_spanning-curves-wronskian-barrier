-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three marks on the projective line

For the bound in Theorem 2, choose coordinates in which the three marks are
infinity, zero and minus one. Factor the restrictions of the forms to the
affine chart and homogenize back to the original degree.
-/

@[expose] public section

namespace SpanningCurves

open Finset MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace ThreeForms

variable {k : Type*} [Field k] {n d : ℕ}

private theorem eval_scale {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d)
    (a : k) (w : Fin 2 → k) : eval (a • w) f = a ^ d * eval w f := by
  rw [f.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, hf.degree_eq_sum_deg_support hm]
  ring

private theorem span_pair {u v : Fin 2 → k} (h : LinearIndependent k ![u, v])
    (w : Fin 2 → k) : ∃ a b : k, a • u + b • v = w := by
  classical
  let B := basisOfPiSpaceOfLinearIndependent h
  refine ⟨B.repr w 0, B.repr w 1, ?_⟩
  simpa [Fin.sum_univ_two, B] using B.sum_repr w

private theorem vanishes_of_zero {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous d)
    {w : Fin 2 → k} (hw : w ≠ 0) (hz : eval w f = 0) :
    VanishesAt f (Projectivization.mk k w hw) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k w hw
  unfold VanishesAt
  rw [← hc]
  change eval ((c : k) • w) f = 0
  rw [eval_scale hf, hz, mul_zero]

private theorem smul_of_mk {w : Fin 2 → k} {hw : w ≠ 0}
    {p : ℙ k (Fin 2 → k)} (hp : Projectivization.mk k w hw = p) :
    ∃ c : k, c • p.rep = w := by
  apply (Projectivization.mk_eq_mk_iff' k w p.rep hw p.rep_nonzero).mp
  rwa [Projectivization.mk_rep]

/-- Write the third representative in the basis given by the first two.
Rescaling the two basis vectors puts it at coordinates `(-1, 1)`. -/
private theorem coordinates (T : P1Tuple k n d) (hB : T.marks.ncard = 3) :
    ∃ u v : Fin 2 → k, LinearIndependent k ![u, v] ∧
      ∀ i t, eval (t • u + v) (T.f i) = 0 → t = (0 : k) ∨ t = -1 := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hmarks⟩ := Set.ncard_eq_three.mp hB
  have h := Projectivization.linearIndependent_pair_iff_ne.mpr hpq
  obtain ⟨a, b, hr⟩ := span_pair h r.rep
  have ha : a ≠ 0 := by
    intro ha
    exact LinearIndependent.pair_iff' q.rep_nonzero
      |>.mp (Projectivization.linearIndependent_pair_iff_ne.mpr hqr) b (by simpa [ha] using hr)
  have hb : b ≠ 0 := by
    intro hb
    exact LinearIndependent.pair_iff' p.rep_nonzero
      |>.mp (Projectivization.linearIndependent_pair_iff_ne.mpr hpr) a (by simpa [hb] using hr)
  have hi : LinearIndependent k ![(-a) • p.rep, b • q.rep] :=
    (LinearIndependent.pair_smul_smul_iff (neg_ne_zero.mpr ha).isUnit hb.isUnit).mpr h
  refine ⟨_, _, hi, ?_⟩
  intro i t ht
  have hw : t • ((-a) • p.rep) + b • q.rep ≠ 0 := by
    intro hw
    exact one_ne_zero (hi.eq_zero_of_pair (s := t) (t := 1) (by simpa using hw)).2
  have hm : Projectivization.mk k _ hw ∈ T.marks := ⟨i, vanishes_of_zero (T.homog i) hw ht⟩
  rw [hmarks, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hp | hq | hr'
  · obtain ⟨c, hc⟩ := smul_of_mk hp
    rw [smul_smul] at hc
    exact (hb (h.eq_of_pair (s := t * -a) (s' := c) (t' := 0) (by simpa using hc.symm)).2).elim
  · obtain ⟨c, hc⟩ := smul_of_mk hq
    rw [smul_smul] at hc
    have ht' := (h.eq_of_pair (s := t * -a) (t := b) (s' := 0) (t' := c)
      (by simpa using hc.symm)).1
    exact Or.inl ((mul_eq_zero.mp ht').resolve_right (neg_ne_zero.mpr ha))
  · obtain ⟨c, hc⟩ := smul_of_mk hr'
    rw [← hr, smul_add, smul_smul, smul_smul, smul_smul] at hc
    obtain ⟨he, he'⟩ := h.eq_of_pair hc
    have hc1 : c = 1 := mul_right_cancel₀ hb (by simpa using he')
    subst c
    right
    apply mul_right_cancel₀ (neg_ne_zero.mpr ha)
    simpa using he.symm

private theorem chart_degree {g : MvPolynomial (Fin 2) k} (hg : g.IsHomogeneous d) :
    (aeval ![Polynomial.X, 1] g : Polynomial k).natDegree ≤ d := by
  rw [g.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hd : m 0 + m 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hg (mem_support_iff.mp hm)
  rw [aeval_monomial, ← Polynomial.C_eq_algebraMap]
  simpa [Finsupp.prod_fintype, Fin.prod_univ_two] using
    (Polynomial.natDegree_C_mul_X_pow_le (g.coeff m) (m 0)).trans
      ((Nat.le_add_right _ _).trans hd.le)

private theorem chart_eval (g : MvPolynomial (Fin 2) k) (t : k) :
    Polynomial.eval t (aeval ![Polynomial.X, 1] g) = eval ![t, (1 : k)] g := by
  change Polynomial.aeval t (aeval ![Polynomial.X, 1] g) = aeval ![t, (1 : k)] g
  rw [comp_aeval_apply]
  congr 1
  ext j
  fin_cases j <;> simp

private theorem factor_roots (s : Multiset k) (h : ∀ t ∈ s, t = 0 ∨ t = -1) :
    ∃ a b : ℕ, a + b = s.card ∧ (s.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod =
      Polynomial.X ^ a * (Polynomial.X + 1) ^ b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @cons z s ih =>
    obtain ⟨a, b, hab, he⟩ := ih fun t ht ↦ h t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, he]
    rcases h z (Multiset.mem_cons_self ..) with rfl | rfl
    · refine ⟨a + 1, b, by omega, ?_⟩
      simp [pow_succ, mul_assoc, mul_comm]
    · refine ⟨a, b + 1, by omega, ?_⟩
      simp [pow_succ, mul_comm, mul_left_comm]

/-- Factoring on the affine chart accounts for two of the three powers.
The gap between the chart degree and `d` gives the power at infinity. -/
private theorem binary_shape [IsAlgClosed k] {g : MvPolynomial (Fin 2) k}
    (hg : g.IsHomogeneous d) (hz : ∀ t : k, eval ![t, 1] g = 0 → t = 0 ∨ t = -1) :
    ∃ (a b c : ℕ) (l : k), a + b + c = d ∧
      g = C l * X 0 ^ a * X 1 ^ b * (X 0 + X 1) ^ c := by
  let p : Polynomial k := aeval ![Polynomial.X, 1] g
  have hs := IsAlgClosed.splits p
  have hr : ∀ t ∈ p.roots, t = 0 ∨ t = -1 := by
    intro t ht
    apply hz
    rw [← chart_eval]
    exact Polynomial.isRoot_of_mem_roots ht
  obtain ⟨a, c, hac, hprod⟩ := factor_roots p.roots hr
  let b := d - p.natDegree
  have hd : a + b + c = d := by
    have hle : p.natDegree ≤ d := chart_degree hg
    have he := hs.natDegree_eq_card_roots
    omega
  refine ⟨a, b, c, p.leadingCoeff, hd, ?_⟩
  let G : MvPolynomial (Fin 2) k := C p.leadingCoeff * X 0 ^ a * X 1 ^ b * (X 0 + X 1) ^ c
  have hG : G.IsHomogeneous d := by
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 1 :=
      (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    simpa only [one_mul, hd] using ((isHomogeneous_C_mul_X_pow p.leadingCoeff 0 a).mul
      (isHomogeneous_X_pow 1 b)).mul (hsum.pow c)
  have heval : aeval ![Polynomial.X, 1] G = p := by
    symm
    refine hs.eq_prod_roots.trans ?_
    rw [hprod]
    simp [G, Polynomial.C_eq_algebraMap, mul_assoc]
  exact (Polynomial.homogenize_eq_of_isHomogeneous hg rfl).symm.trans
    (Polynomial.homogenize_eq_of_isHomogeneous hG heval)

/-- The three variables on the plane evaluate to the two coordinates and
the negative of their sum. Absorb the sign of the third power into the coefficient. -/
private theorem representation [IsAlgClosed k] {f : MvPolynomial (Fin 2) k}
    (hf : f.IsHomogeneous d) {u v : Fin 2 → k}
    (hz : ∀ t : k, eval (t • u + v) f = 0 → t = 0 ∨ t = -1) :
    ∃ (e : Fin 3 →₀ ℕ) (l : k), e.degree = d ∧
      ∀ x : Fin 3 → k, x 0 + x 1 + x 2 = 0 →
        eval x (monomial e l) = eval (x 0 • u + x 1 • v) f := by
  let L : Fin 2 → MvPolynomial (Fin 2) k := fun j ↦ C (u j) * X 0 + C (v j) * X 1
  let g := aeval L f
  have hg : g.IsHomogeneous d := by
    simpa only [one_mul] using hf.aeval L fun j ↦
      (isHomogeneous_C_mul_X (u j) 0).add (isHomogeneous_C_mul_X (v j) 1)
  have ev (z : Fin 2 → k) : eval z g = eval (z 0 • u + z 1 • v) f := by
    change aeval z (aeval L f) = aeval (z 0 • u + z 1 • v) f
    rw [comp_aeval_apply]
    congr 1
    ext j
    simp [L, mul_comm]
  obtain ⟨a, b, c, l, hd, hshape⟩ := binary_shape hg fun t ht ↦
    hz t (by simpa [ev] using ht)
  refine ⟨Finsupp.equivFunOnFinite.symm ![a, b, c], l * (-1) ^ c, ?_, ?_⟩
  · simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hd
  intro x hx
  have hx' : -x 2 = x 0 + x 1 := (eq_neg_of_add_eq_zero_left hx).symm
  have he := ev ![x 0, x 1]
  rw [hshape] at he
  simp at he
  rw [← he, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  change l * (-1) ^ c * (x 0 ^ a * x 1 ^ b * x 2 ^ c) = _
  rw [← hx', ← neg_one_mul (x 2), mul_pow]
  ring

private theorem test_point (r : Fin 3) :
    ∃ x : Fin 3 → k, x 0 + x 1 + x 2 = 0 ∧ x r = 0 ∧ (x 0 ≠ 0 ∨ x 1 ≠ 0) := by
  fin_cases r
  · exact ⟨![0, 1, -1], by simp⟩
  · exact ⟨![1, 0, -1], by simp⟩
  · exact ⟨![-1, 1, 0], by simp⟩

private theorem eval_zero_of_pos {x : Fin 3 → k} {r : Fin 3} (hr : x r = 0)
    {e : Fin 3 →₀ ℕ} (he : e r ≠ 0) (l : k) : eval x (monomial e l) = 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  have h : x r ^ e r = 0 := by rw [hr, zero_pow he]
  rw [Finset.prod_eq_zero (mem_univ r) h, mul_zero]

end ThreeForms

open ThreeForms

/-- Theorem 2, three-mark reduction. The degree-`d` monomials have no common
variable factor, and exactly the empty and full subsums vanish on the plane. -/
theorem three_forms {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {n d : ℕ} (T : P1Tuple k n d) (hT : T.Nondegenerate)
    (hB : T.marks.ncard = 3) :
    ∃ (e : Fin (n+1) → Fin 3 →₀ ℕ) (c : Fin (n+1) → k),
      (∀ i, (e i).degree = d) ∧ (∀ r : Fin 3, ∃ i, e i r = 0) ∧
      ∀ S : Finset (Fin (n+1)), (∀ x : Fin 3 → k, x 0 + x 1 + x 2 = 0 →
        ∑ i ∈ S, eval x (monomial (e i) (c i)) = 0) ↔ S = ∅ ∨ S = univ := by
  obtain ⟨u, v, huv, hz⟩ := coordinates T hB
  choose e c he using fun i ↦ representation (T.homog i) (hz i)
  refine ⟨e, c, fun i ↦ (he i).1, ?_, ?_⟩
  · intro r
    obtain ⟨x, hx, hr, hne⟩ := test_point (k := k) r
    have hw : x 0 • u + x 1 • v ≠ 0 := by
      intro hw
      obtain ⟨h₀, h₁⟩ := huv.eq_zero_of_pair hw
      exact hne.elim (fun h ↦ h h₀) (fun h ↦ h h₁)
    obtain ⟨i, hi⟩ := T.no_common_zero (Projectivization.mk k _ hw)
    refine ⟨i, ?_⟩
    by_contra hp
    apply hi
    apply vanishes_of_zero (T.homog i) hw
    rw [← (he i).2 x hx]
    exact eval_zero_of_pos hr hp _
  · intro S
    have hsum (x : Fin 3 → k) (hx : x 0 + x 1 + x 2 = 0) :
        ∑ i ∈ S, eval x (monomial (e i) (c i)) =
          eval (x 0 • u + x 1 • v) (∑ i ∈ S, T.f i) := by
      rw [map_sum]
      exact sum_congr rfl fun i _ ↦ (he i).2 x hx
    constructor
    · intro h
      by_cases hS : S = ∅
      · exact Or.inl hS
      right
      by_contra hU
      apply hT S (Finset.nonempty_iff_ne_empty.mpr hS) hU
      apply (IsHomogeneous.sum S T.f d (fun i _ ↦ T.homog i)).eq_zero_of_forall_eval_eq_zero
      intro w
      obtain ⟨a, b, rfl⟩ := span_pair huv w
      have hx : a + b + -(a + b) = 0 := add_neg_cancel _
      exact (hsum ![a, b, -(a + b)] hx).symm.trans (h _ hx)
    · intro h x hx
      rw [hsum x hx]
      rcases h with rfl | rfl
      · simp
      · rw [T.sum_eq_zero, map_zero]

end SpanningCurves
