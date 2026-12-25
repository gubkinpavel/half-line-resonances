module

public import HalfLine.Defs
public import HalfLine.Eigenvalues
public import HalfLine.Jost
public import HalfLine.JostBounds
public import HalfLine.Uniqueness

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library `HalfLine`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine


/-! ### The Jost function -/

/-- The Jost function is well defined and entire: for every `z` the Jost solution exists and its
value at zero is unique. -/
theorem jostFunction_spec (q : ℝ → ℝ) (hq : IsPotential q) :
    Differentiable ℂ (jostFunction q) ∧ ∀ z : ℂ,
      (∃ f g : ℝ → ℂ, IsJostSolution q z f g ∧ f 0 = jostFunction q z) ∧
      ∀ f g : ℝ → ℂ, IsJostSolution q z f g → f 0 = jostFunction q z := by
  exact jostFunction_spec_main q hq

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function. -/
theorem isEigenvalue_iff (q : ℝ → ℝ) (hq : IsPotential q) (E : ℝ) :
    IsEigenvalue q E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction q (κ * I) = 0 := by
  exact isEigenvalue_iff_main q hq E

/-- There are no eigenvalues if and only if `w` has no zeros in the upper half-plane. -/
theorem noEigenvalues_iff (q : ℝ → ℝ) (hq : IsPotential q) :
    NoEigenvalues q ↔ ∀ z : ℂ, 0 < z.im → jostFunction q z ≠ 0 := by
  exact noEigenvalues_iff_main q hq



/-- **Theorem A**, uniqueness. The Jost function determines the potential. -/
theorem jost_injective (q₁ q₂ : ℝ → ℝ) (h₁ : IsPotential q₁) (h₂ : IsPotential q₂)
    (h : jostFunction q₁ = jostFunction q₂) : q₁ =ᵐ[volume.restrict (Set.Ioi 0)] q₂ := by
  exact jost_injective_main q₁ q₂ h₁ h₂ h


/-! ### Theorem 1.1 -/






/-! ### Theorem 1.2 -/





/-! ### Theorem 1.3 -/



/-! ### Section 6: perturbations of the Dirichlet spectrum -/

/-- Formula (6.1): `E_q(z) = z u(1,z) + i u'(1,z) = i e^{-iz} w(z)` for the solution with
`u(0,z) = 0`, `u'(0,z) = 1`. -/
theorem regular_solution (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (z : ℂ)
    (u u' : ℝ → ℂ) (hu : IsSolution q (z ^ 2) u u') (h0 : u 0 = 0) (h1 : u' 0 = 1) :
    z * u 1 + I * u' 1 = I * cexp (-I * z) * jostFunction q z := by
  exact regular_solution_main q hq hℓ z u u' hu h0 h1





/-! ### Appendix A: bound states -/




end HalfLine
