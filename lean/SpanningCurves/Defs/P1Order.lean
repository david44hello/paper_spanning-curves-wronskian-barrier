-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
public import Mathlib.RingTheory.Multiplicity

/-!
# Orders of vanishing of binary forms on `ℙ¹`

`ordAt f p` is the order of vanishing `ord_p(f)` of a binary form `f` at a point `p ∈ ℙ¹(k)`: the
multiplicity of the linear form `ℓ_p` (which vanishes exactly at `p`) as a factor of `f`.
-/

@[expose] public section

namespace SpanningCurves

open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k]

/-- The linear form `ℓ_p = p₁ X₀ - p₀ X₁`, which vanishes at `p = [p₀ : p₁] ∈ ℙ¹(k)`. -/
noncomputable def linForm (p : ℙ k (Fin 2 → k)) : MvPolynomial (Fin 2) k :=
  MvPolynomial.C (p.rep 1) * MvPolynomial.X 0 - MvPolynomial.C (p.rep 0) * MvPolynomial.X 1

/-- `ord_p(f)`: the order of vanishing of a nonzero binary form `f` at `p ∈ ℙ¹(k)`, i.e. the
largest `m` with `ℓ_p^m ∣ f`. -/
noncomputable def ordAt (f : MvPolynomial (Fin 2) k) (p : ℙ k (Fin 2 → k)) : ℕ :=
  multiplicity (linForm p) f

end SpanningCurves
