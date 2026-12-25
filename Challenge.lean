module

public import Mathlib

/-!
# Resonance sets and the logarithmic strip on the half-line: statements

Main results of `resonances_half_line.tex` ("Resonance sets and the logarithmic strip for
Schrödinger operators on the half-line", Yu. Belov and P. Gubkin).

For a real compactly supported `q ∈ L²(ℝ₊)` let `w(z) = ψ(0,z)` be the Jost function of
`H_q = -d²/dx² + q` with the Dirichlet condition at zero. The resonances are the zeros of `w` in the
open lower half-plane, with multiplicities. The resonance sets are characterized by the Poisson
density (`full_iff`); a multiset is contained in a resonance set if and only if its Poisson density
is bounded and it avoids a logarithmic strip (`incl_iff`); the width of the strip for potentials on
`[0,1]` is found up to an arbitrarily slowly growing term (`strip_lower`, `strip_sharp`).
Korotyaev's characterization of the Jost functions, which the manuscript quotes, is proved as well
(`jost_iff`, `jost_iff_eigen`).

Multisets in `ℂ` are represented by their multiplicity functions `S : ℂ → ℕ`. Potentials are
functions `ℝ → ℝ` of which only the restriction to `(0,∞)` matters, up to null sets.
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

/-! ### The Jost function -/

/-- The Jost function is well defined and entire: for every `z` the Jost solution exists and its
value at zero is unique. -/
theorem jostFunction_spec (q : ℝ → ℝ) (hq : IsPotential q) :
    Differentiable ℂ (jostFunction q) ∧ ∀ z : ℂ,
      (∃ f g : ℝ → ℂ, IsJostSolution q z f g ∧ f 0 = jostFunction q z) ∧
      ∀ f g : ℝ → ℂ, IsJostSolution q z f g → f 0 = jostFunction q z := by
  sorry

/-- The eigenvalues are the numbers `-κ²`, where `iκ`, `κ > 0`, is a zero of the Jost function. -/
theorem isEigenvalue_iff (q : ℝ → ℝ) (hq : IsPotential q) (E : ℝ) :
    IsEigenvalue q E ↔ ∃ κ : ℝ, 0 < κ ∧ E = -κ ^ 2 ∧ jostFunction q (κ * I) = 0 := by
  sorry

/-- There are no eigenvalues if and only if `w` has no zeros in the upper half-plane. -/
theorem noEigenvalues_iff (q : ℝ → ℝ) (hq : IsPotential q) :
    NoEigenvalues q ↔ ∀ z : ℂ, 0 < z.im → jostFunction q z ≠ 0 := by
  sorry

/-- **Theorem A** (Korotyaev), characterization of the Jost functions. -/
theorem jost_iff (ℓ : ℝ) (hℓ : 0 < ℓ) (F : ℂ → ℂ) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ NoEigenvalues q ∧ jostFunction q = F) ↔
      Differentiable ℂ F ∧ (∀ z, F (-conj z) = conj (F z)) ∧ (∀ z : ℂ, 0 < z.im → F z ≠ 0) ∧
      (∀ x : ℝ, x ≠ 0 → F x ≠ 0) ∧ analyticOrderAt F 0 ≤ 1 ∧
      ∃ b : ℝ, IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ) := by
  sorry

/-- **Theorem A** with eigenvalues, as used in Appendix A. The zeros of `F` in the upper half-plane
are the points `iκ`, `κ ∈ K`; they are simple and satisfy (A.1), `(-1)^j F(-iκ_j) > 0`, where `j` is
the number of points of `K` in `[κ_j,∞)`. -/
theorem jost_iff_eigen (ℓ : ℝ) (hℓ : 0 < ℓ) (K : Finset ℝ) (hK : ∀ κ ∈ K, 0 < κ) (F : ℂ → ℂ) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ HasEigenvalues q K ∧ jostFunction q = F) ↔
      Differentiable ℂ F ∧ (∀ z, F (-conj z) = conj (F z)) ∧
      (∀ z : ℂ, 0 < z.im → (F z = 0 ↔ ∃ κ ∈ K, z = κ * I)) ∧
      (∀ κ ∈ K, analyticOrderAt F (κ * I) = 1) ∧
      (∀ κ ∈ K, 0 < (-1 : ℝ) ^ (K.filter (κ ≤ ·)).card * (F (-(κ * I))).re) ∧
      (∀ x : ℝ, x ≠ 0 → F x ≠ 0) ∧ analyticOrderAt F 0 ≤ 1 ∧
      ∃ b : ℝ, IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ) := by
  sorry

/-- **Theorem A**, uniqueness. The Jost function determines the potential. -/
theorem jost_injective (q₁ q₂ : ℝ → ℝ) (h₁ : IsPotential q₁) (h₂ : IsPotential q₂)
    (h : jostFunction q₁ = jostFunction q₂) : q₁ =ᵐ[volume.restrict (Set.Ioi 0)] q₂ := by
  sorry

/-- **Theorem A**, last part: `type w = 2ℓ(q)` and `2b = ∫ q`. -/
theorem jost_type (q : ℝ → ℝ) (hq : IsPotential q) :
    HasExpType (jostFunction q) (2 * supportEnd q) ∧ ∀ ℓ b : ℝ, 0 ≤ ℓ →
      IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * b) 0 (2 * ℓ) →
      2 * b = ∫ t in Set.Ioi 0, q t := by
  sorry

/-! ### Theorem 1.1 -/

/-- **Lemma 3.1**. If `w(0) ≠ 0`, then `Im (w'(x)/w(x)) = ℓ(q) - P(x)` on the real line, where `P` is
the Poisson density of the resonances, and `P` is bounded. -/
theorem phase_derivative (q : ℝ → ℝ) (hq : IsPotential q) (hne : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) (S : ℂ → ℕ) (hS : HasResonanceSet q S) :
    poissonSup S < ⊤ ∧ ∀ x : ℝ,
      (deriv (jostFunction q) x / jostFunction q x).im = supportEnd q - (poisson S x).toReal := by
  sorry

/-- **Theorem 1.1**, criterion. The manuscript also assumes that the multiset is discrete; this
follows from either side. -/
theorem full_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S) ↔
      ∃ (ℓ β : ℝ) (m : ℕ), 0 < ℓ ∧ m ≤ 1 ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
        PhaseCondition (phaseQ S m ℓ) β := by
  sorry

/-- **Theorem 1.1**, second part. The potential is unique, and `ℓ`, `m`, `β` are the right endpoint
of its support, the order of the zero of `w` at the origin and `m + ½ ∫ q`. -/
theorem full_unique (S : ℂ → ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hR : HasResonanceSet q S) (hne : ∃ z, S z ≠ 0) :
    (∀ (ℓ β : ℝ) (m : ℕ), m ≤ 1 → PhaseCondition (phaseQ S m ℓ) β →
      ℓ = supportEnd q ∧ analyticOrderAt (jostFunction q) 0 = m ∧
        β = m + 1 / 2 * ∫ t in Set.Ioi 0, q t) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → NoEigenvalues q' → HasResonanceSet q' S →
      q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  sorry

/-- A remark in Section 3.2: a nonzero potential has infinitely many resonances. -/
theorem resonances_infinite (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hℓ : 0 < supportEnd q) : {z : ℂ | resonanceMult q z ≠ 0}.Infinite := by
  sorry

/-- **Corollary 3.2**, a simple sufficient condition. -/
theorem full_of_simple (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) (ℓ β : ℝ)
    (hℓ : 0 < ℓ) (hfin : ∀ᵐ x : ℝ, poisson S x < ⊤)
    (h1 : Integrable (phaseQ S 0 ℓ)) (h2 : MemLp (phaseQ S 0 ℓ) 2)
    (h0 : ∫ x, phaseQ S 0 ℓ x = 0) (hx : MemLp (fun x : ℝ => x ^ 2 * phaseQ S 0 ℓ x - β) 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S ∧ supportEnd q = ℓ ∧
      jostFunction q 0 ≠ 0 := by
  sorry

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2**, criterion. -/
theorem incl_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  sorry

/-- **Theorem 1.2**, second part: the potential can be supported on `[0,ℓ]` with
`ℓ = C (1 + D(S) + 1/c)`, where `C` is an absolute constant. -/
theorem incl_length : ∃ C : ℝ, 0 < C ∧ ∀ S : ℂ → ℕ, InLowerHalfPlane S → poissonSup S < ⊤ →
    ∀ c : ℝ, 0 < c → OutsideLogStrip S c →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        supportEnd q ≤ C * (1 + (poissonSup S).toReal + 1 / c) := by
  sorry

/-- **Section 5**, the interpolation problem (5.1), from which the second proof of Theorem 1.2
follows. There is a type `τ` such that for every large `σ` some `g ∈ PW([-τ,τ])` satisfies
`g(0) = 0` and `g(z) = z e^{-iσz}` on `S` with multiplicities; its `L²` norm tends to zero as
`σ → ∞`. -/
theorem interpolation (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hD : poissonSup S < ⊤) (c : ℝ)
    (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ g : ℂ → ℂ, IsPaleyWiener g (-τ) τ ∧ (∫ x : ℝ, ‖g x‖ ^ 2) ≤ η ∧ g 0 = 0 ∧
        ∀ z : ℂ, (S z : ℕ∞) ≤ analyticOrderAt (fun u => g u - u * cexp (-I * σ * u)) z := by
  sorry

/-- **Section 5**, conclusion: the second proof of sufficiency in Theorem 1.2, which does not use
Theorem 1.1. For every large `σ` the potential can be chosen so that
`z (w(z) - 1) ∈ PW([σ-τ,σ+τ])`, that is, (2.1) holds with `b = 0`. -/
theorem interpolation_inclusion (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hD : poissonSup S < ⊤)
    (c : ℝ) (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ σ₀ : ℝ, 0 < τ ∧ τ < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        IsPaleyWiener (fun z => z * (jostFunction q z - 1)) (σ - τ) (σ + τ) := by
  sorry

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3**, lower bound. As noted in Appendix A, eigenvalues are allowed. -/
theorem strip_lower (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (C : ℝ) :
    {z : ℂ | resonanceMult q z ≠ 0 ∧
      -z.im < 1 / 2 * Real.log ‖z‖ + 1 / 4 * Real.log (Real.log ‖z‖) + C}.Finite := by
  sorry

/-- **Theorem 1.3**, sharpness. -/
theorem strip_sharp (ω : ℝ → ℝ) (hmono : MonotoneOn ω (Set.Ici 0))
    (hunb : Tendsto ω atTop atTop) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ n, resonanceMult q (z n) ≠ 0) ∧ Tendsto (fun n => ‖z n‖) atTop atTop ∧
      ∀ n, -(z n).im <
        1 / 2 * Real.log ‖z n‖ + 1 / 4 * Real.log (Real.log ‖z n‖) + ω ‖z n‖ := by
  sorry

/-! ### Section 6: perturbations of the Dirichlet spectrum -/

/-- Formula (6.1): `E_q(z) = z u(1,z) + i u'(1,z) = i e^{-iz} w(z)` for the solution with
`u(0,z) = 0`, `u'(0,z) = 1`. -/
theorem regular_solution (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (z : ℂ)
    (u u' : ℝ → ℂ) (hu : IsSolution q (z ^ 2) u u') (h0 : u 0 = 0) (h1 : u' 0 = 1) :
    z * u 1 + I * u' 1 = I * cexp (-I * z) * jostFunction q z := by
  sorry

/-- **Lemma 6.1**. The sequence `a_j = π k_j` may be finite or infinite. -/
theorem realize {ι : Type} [Nonempty ι] (k : ι → ℕ) (d : ι → ℝ) (hk : Function.Injective k)
    (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j) (hd2 : Summable fun j => d j ^ 2)
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧
      (∀ z : ℂ, 0 ≤ z.im → jostFunction q z ≠ 0) ∧ IsPerturbation q k d ∧
      spectrumDN q = {E | ∃ n : ℕ, E = Real.pi ^ 2 * (n + 1 / 2) ^ 2} ∧
      ∃ α : ι → ℝ,
        (∀ j, Real.pi * k j - Real.pi / 2 < α j ∧ α j < Real.pi * k j ∧
          (Real.pi * k j) ^ 2 - α j ^ 2 = 2 * d j /
            (1 + ∑' i : {i // i ≠ j}, 2 * d i / (α j ^ 2 - (Real.pi * k i) ^ 2))) ∧
        spectrumDD q = {E | ∃ n : ℕ, 0 < n ∧ n ∉ Set.range k ∧ E = Real.pi ^ 2 * n ^ 2} ∪
          Set.range fun j => α j ^ 2 := by
  sorry

/-- **Proposition 6.2**, isolated changes. The sequences are numbered from zero. -/
theorem single (k : ℕ → ℕ) (d Y : ℕ → ℝ) (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1))
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd2 : Summable fun n => d n ^ 2)
    (hgrow : Tendsto (fun n => Real.pi * k n * d n / Real.log (Real.pi * k n) ^ 2) atTop atTop)
    (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * (Real.pi * k n) / d n) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ IsPerturbation q k d ∧
      Tendsto (fun n => Y n - (1 / 2 * Real.log (Real.pi * k n / d n) +
        1 / 2 * Real.log (Real.log (Real.pi * k n / d n)))) atTop (𝓝 0) ∧
      ∃ z : ℕ → ℂ, (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧
        Tendsto (fun n => z n - (Real.pi * k n - Real.pi / 4 - I * Y n)) atTop (𝓝 0) := by
  sorry

/-- The first example after **Proposition 6.2**: resonances with
`-Im z = (½ + θ) log Re z + ½ log((1+2θ)/θ) + o(1)`. -/
theorem example_power (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧ Tendsto (fun n => (z n).re) atTop atTop ∧
      Tendsto (fun n => -(z n).im - ((1 / 2 + θ) * Real.log (z n).re +
        1 / 2 * Real.log ((1 + 2 * θ) / θ))) atTop (𝓝 0) := by
  sorry

/-- The second example after **Proposition 6.2**: a single potential with resonances at
`-Im z_n = ½ log x_n + ½ log log x_n + ½ log n + o(1)`, where `x_n = Re z_n` and
`log n = log log log x_n + O(1)`. -/
theorem example_log :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧ Tendsto (fun n => (z n).re) atTop atTop ∧
      Tendsto (fun n : ℕ => -(z n).im - (1 / 2 * Real.log (z n).re +
        1 / 2 * Real.log (Real.log (z n).re) + 1 / 2 * Real.log n)) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        |Real.log n - Real.log (Real.log (Real.log (z n).re))| ≤ C := by
  sorry

/-! ### Appendix A: bound states -/

/-- **Theorem A.1**, criterion. -/
theorem eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ)
    (hm : m ≤ 1) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ HasResonanceSet q S ∧ HasEigenvalues q K ∧
      analyticOrderAt (jostFunction q) 0 = m) ↔
    ParityCondition S K m ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
      ∃ ℓ β : ℝ, 0 < ℓ ∧ PhaseCondition (phaseQEigen S K m ℓ) β := by
  sorry

/-- **Theorem A.1**, second part: uniqueness and the values of `ℓ` and `β`. -/
theorem eigen_unique (S : ℂ → ℕ) (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty)
    (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hR : HasResonanceSet q S)
    (hE : HasEigenvalues q K) (hm : analyticOrderAt (jostFunction q) 0 = m) :
    (∀ ℓ β : ℝ, PhaseCondition (phaseQEigen S K m ℓ) β →
      ℓ = supportEnd q ∧ β = 1 / 2 * (∫ t in Set.Ioi 0, q t) + 2 * ∑ κ ∈ K, κ + m) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → HasResonanceSet q' S → HasEigenvalues q' K →
      analyticOrderAt (jostFunction q') 0 = m → q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  sorry

/-- **Theorem A.2**. Allowing eigenvalues does not change the class of multisets contained in
resonance sets. -/
theorem incl_eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  sorry

end HalfLine
