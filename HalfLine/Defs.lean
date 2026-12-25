module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine
/-! ### Potentials and solutions -/

/-- `q` is a real compactly supported potential in `L²(ℝ₊)`. -/
def IsPotential (q : ℝ → ℝ) : Prop :=
  MemLp q 2 (volume.restrict (Set.Ioi 0)) ∧
    ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioi 0), R ≤ x → q x = 0

/-- `ℓ(q)`, the right endpoint of the essential support of `q` in `[0,∞)`. It is `0` when `q = 0`
almost everywhere. -/
def supportEnd (q : ℝ → ℝ) : ℝ :=
  sInf {R | 0 ≤ R ∧ ∀ᵐ x ∂volume.restrict (Set.Ioi 0), R ≤ x → q x = 0}

/-- `f` solves `-f'' + q f = E f` on `[0,∞)` and `g = f'`. Since `q` is only square integrable, this
means that `f` and `g` are continuous, `f` is an antiderivative of `g` and `g` is an antiderivative
of `(q - E) f`. -/
def IsSolution (q : ℝ → ℝ) (E : ℂ) (f g : ℝ → ℂ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ContinuousOn g (Set.Ici 0) ∧ ∀ x : ℝ, 0 ≤ x →
    f x = f 0 + ∫ t in (0 : ℝ)..x, g t ∧ g x = g 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - E) * f t

/-- `f` is the Jost solution `ψ(·,z)`: it solves `-f'' + q f = z² f` and `f(x) = e^{izx}` for all
large `x`; `g = f'`. -/
def IsJostSolution (q : ℝ → ℝ) (z : ℂ) (f g : ℝ → ℂ) : Prop :=
  IsSolution q (z ^ 2) f g ∧ ∃ R : ℝ, ∀ x : ℝ, R ≤ x → f x = cexp (I * z * x)

/-- The Jost function `w(z) = ψ(0,z)`. By `jostFunction_spec` the Jost solution exists and its value
at zero is unique, so the choice is immaterial. -/
def jostFunction (q : ℝ → ℝ) (z : ℂ) : ℂ :=
  Classical.epsilon fun c : ℂ => ∃ f g : ℝ → ℂ, IsJostSolution q z f g ∧ f 0 = c

/-- `E` is an eigenvalue of `H_q = -d²/dx² + q` in `L²(ℝ₊)` with the Dirichlet condition at zero. -/
def IsEigenvalue (q : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ f g : ℝ → ℂ, IsSolution q E f g ∧ f 0 = 0 ∧ (∃ x : ℝ, 0 ≤ x ∧ f x ≠ 0) ∧
    MemLp f 2 (volume.restrict (Set.Ioi 0))

/-- `H_q` has no eigenvalues. -/
def NoEigenvalues (q : ℝ → ℝ) : Prop := ∀ E : ℝ, ¬ IsEigenvalue q E

/-- The eigenvalues of `H_q` are exactly the numbers `-κ²`, `κ ∈ K`. -/
def HasEigenvalues (q : ℝ → ℝ) (K : Finset ℝ) : Prop :=
  ∀ E : ℝ, IsEigenvalue q E ↔ ∃ κ ∈ K, E = -κ ^ 2

/-! ### Multisets of resonances -/

/-- The multiplicity of `z` in the multiset `Res(q)` of the zeros of `w` in the open lower
half-plane. -/
def resonanceMult (q : ℝ → ℝ) (z : ℂ) : ℕ∞ :=
  if z.im < 0 then analyticOrderAt (jostFunction q) z else 0

/-- `Res(q) = S`. -/
def HasResonanceSet (q : ℝ → ℝ) (S : ℂ → ℕ) : Prop := ∀ z : ℂ, resonanceMult q z = S z

/-- `S ⊂ Res(q)`, with multiplicities. -/
def InResonanceSet (S : ℂ → ℕ) (q : ℝ → ℝ) : Prop := ∀ z : ℂ, (S z : ℕ∞) ≤ resonanceMult q z

/-- The multiset `S` lies in the open lower half-plane. -/
def InLowerHalfPlane (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S z ≠ 0 → z.im < 0

/-- The multiset `S` is symmetric with respect to the imaginary axis. -/
def IsSymmetric (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S (-conj z) = S z

/-- The Poisson density (1.1), `P_S(x) = ∑_{λ ∈ S} |Im λ| / |x - λ|²`, with values in `[0,∞]`. -/
def poisson (S : ℂ → ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' z : ℂ, (S z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2)

/-- `D(S) = sup_x P_S(x)`. -/
def poissonSup (S : ℂ → ℕ) : ℝ≥0∞ := ⨆ x : ℝ, poisson S x

/-- `S` is disjoint from the forbidden domain (1.2), `{-Im z < c log(e + |z|)}`. -/
def OutsideLogStrip (S : ℂ → ℕ) (c : ℝ) : Prop :=
  ∀ z : ℂ, S z ≠ 0 → c * Real.log (Real.exp 1 + ‖z‖) ≤ -z.im

/-- The function `Q(x) = P_S(x) + m/(1+x²) - ℓ` of Theorem 1.1. If `P_S(x) = ∞`, the first term is
replaced by zero. The conditions of the manuscript on `Q` imply that `P_S` is finite almost
everywhere, and the theorems that use them as a hypothesis state this separately. -/
def phaseQ (S : ℂ → ℕ) (m : ℕ) (ℓ x : ℝ) : ℝ := (poisson S x).toReal + m / (1 + x ^ 2) - ℓ

/-- Conditions (1.3) and (1.4) on `Q`: `(1+x²)^{1/2} Q(x) ∈ L²(ℝ)` and
`x ∫_x^∞ Q(t) dt - β ∈ L²(ℝ)`. The first one implies that `Q` is integrable. -/
def PhaseCondition (Q : ℝ → ℝ) (β : ℝ) : Prop :=
  MemLp (fun x : ℝ => √(1 + x ^ 2) * Q x) 2 ∧
    MemLp (fun x : ℝ => x * (∫ t in Set.Ioi x, Q t) - β) 2

/-! ### Entire functions -/

/-- `G ∈ PW([a,b])`: `G(z) = ∫_a^b g(t) e^{itz} dt` with `g ∈ L²(a,b)`. -/
def IsPaleyWiener (G : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℂ, MemLp g 2 (volume.restrict (Set.Icc a b)) ∧
    ∀ z : ℂ, G z = ∫ t in a..b, g t * cexp (I * t * z)

/-- The exponential type of `F` is `τ`: `limsup_{|z| → ∞} log|F(z)| / |z| = τ`, with
`log 0 = -∞`. -/
def HasExpType (F : ℂ → ℂ) (τ : ℝ) : Prop :=
  limsup (fun z : ℂ => ((‖z‖⁻¹ : ℝ) : EReal) * ENNReal.log ‖F z‖ₑ) (cocompact ℂ) = (τ : EReal)

/-! ### Perturbations of the Dirichlet spectrum -/

/-- The spectrum `σ_DD` on `[0,1]` for the boundary conditions `u(0) = u(1) = 0`. -/
def spectrumDD (q : ℝ → ℝ) : Set ℝ :=
  {E | ∃ f g : ℝ → ℂ, IsSolution q E f g ∧ f 0 = 0 ∧ g 0 ≠ 0 ∧ f 1 = 0}

/-- The spectrum `σ_DN` on `[0,1]` for the boundary conditions `u(0) = u'(1) = 0`. -/
def spectrumDN (q : ℝ → ℝ) : Set ℝ :=
  {E | ∃ f g : ℝ → ℂ, IsSolution q E f g ∧ f 0 = 0 ∧ g 0 ≠ 0 ∧ g 1 = 0}

/-- The sum (6.3), `S(z) = ∑_j 2d_j / (z² - a_j²)`, where `a_j = π k_j`. -/
def pertS {ι : Type} (k : ι → ℕ) (d : ι → ℝ) (z : ℂ) : ℂ :=
  ∑' j, 2 * (d j : ℂ) / (z ^ 2 - (Real.pi * k j : ℂ) ^ 2)

/-- The Jost function of `q` is (6.5), `w(z) = 1 + ½ (1 - e^{2iz}) S(z)`, off the poles of `S`. By
`regular_solution` this is the same as `E_q = E` with `E(z) = (1 + S(z)) sin z + i cos z`. -/
def IsPerturbation {ι : Type} (q : ℝ → ℝ) (k : ι → ℕ) (d : ι → ℝ) : Prop :=
  ∀ z : ℂ, (∀ j, z ^ 2 ≠ (Real.pi * k j : ℂ) ^ 2) →
    jostFunction q z = 1 + 1 / 2 * (1 - cexp (2 * I * z)) * pertS k d z

/-! ### Bound states -/

/-- The number of points of `S` on the open segment between `-ia` and `-ib`, with multiplicities.
Under the conditions in which it is used the sum is finite. -/
def axisCount (S : ℂ → ℕ) (a b : ℝ) : ℕ := ∑ᶠ t ∈ Set.Ioo a b, S (-(t * I))

/-- Condition (1) of Theorem A.1. None of the points `-iκ`, `κ ∈ K`, belongs to `S`; the number of
points of `S` between two neighbouring points `-iκ`, `-iκ'` is odd; the number of points between the
one closest to zero and zero, plus `m`, is even. -/
def ParityCondition (S : ℂ → ℕ) (K : Finset ℝ) (m : ℕ) : Prop :=
  (∀ κ ∈ K, S (-(κ * I)) = 0) ∧
  (∀ κ' ∈ K, ∀ κ ∈ K, κ' < κ → (∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) → Odd (axisCount S κ' κ)) ∧
  ∀ κ ∈ K, (∀ t ∈ K, κ ≤ t) → Even (axisCount S 0 κ + m)

/-- The function `Q` of Theorem A.1. -/
def phaseQEigen (S : ℂ → ℕ) (K : Finset ℝ) (m : ℕ) (ℓ x : ℝ) : ℝ :=
  phaseQ S m ℓ x + ∑ κ ∈ K, κ / (x ^ 2 + κ ^ 2)

end HalfLine
