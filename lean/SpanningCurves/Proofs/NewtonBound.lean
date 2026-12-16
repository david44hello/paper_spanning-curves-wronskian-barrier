-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import SpanningCurves.Proofs.NewtonFactor
import SpanningCurves.Proofs.NewtonSeed
import SpanningCurves.Proofs.NewtonGrow
import SpanningCurves.Proofs.NewtonFull

/-! # Lebl–Peters, Theorem 2.4

J. Lebl and H. Peters, *Polynomials constant on a hyperplane and CR maps
of hyperquadrics*, Moscow Mathematical Journal 11 (2011), 285–315,
Definition 2.1, Lemma 2.8 and Section 3.

We use the Newton diagram after dividing out the sum of the three
variables and the common monomial. For connectivity it suffices to
consider cuts along two coordinate thresholds. A filled subtriangle
touching the outer edge grows across one of these two thresholds.
The resulting full diagram admits the sign variation count. -/

@[expose] public section
namespace SpanningCurves
open LP

/-- An indecomposable nonzero homogeneous polynomial over the reals
vanishing on the ternary sum hyperplane has projective degree at most
twice the number of monomials minus five. -/
theorem lebl_peters_theorem_2_4_proved : LeblPetersTheorem24 := by
  intro P hI hne hi
  obtain ⟨α,R,Q,n,hP,hdeg,hcard,hR,hfac,hQ,touch⟩ := lp_factor P hI hne hi
  obtain ⟨q,a,b,inside,seed,hnum⟩ := lp_seed R Q n hR hfac hQ touch
  obtain ⟨r,hin,hfull,hle⟩ := extend_grid n q inside seed
  have hc := full_count n r hin hfull
  exact ⟨α,R,hP,by omega⟩

end SpanningCurves
