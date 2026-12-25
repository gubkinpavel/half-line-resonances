module

public import HalfLine.Blocks
public import HalfLine.CompletionMain
public import HalfLine.Defs
public import HalfLine.EigenMain
public import HalfLine.Eigenvalues
public import HalfLine.ExamplesLog
public import HalfLine.ExamplesPower
public import HalfLine.ExpType
public import HalfLine.FullMain
public import HalfLine.FullNecessity
public import HalfLine.Interpolation
public import HalfLine.InterpolationInclusion
public import HalfLine.Jost
public import HalfLine.JostBounds
public import HalfLine.PerturbMain
public import HalfLine.Phase
public import HalfLine.Simple
public import HalfLine.Single
public import HalfLine.StripLower
public import HalfLine.TheoremA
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

/-- **Theorem A** (Korotyaev), characterization of the Jost functions. -/
theorem jost_iff (ℓ : ℝ) (hℓ : 0 < ℓ) (F : ℂ → ℂ) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ supportEnd q ≤ ℓ ∧ NoEigenvalues q ∧ jostFunction q = F) ↔
      Differentiable ℂ F ∧ (∀ z, F (-conj z) = conj (F z)) ∧ (∀ z : ℂ, 0 < z.im → F z ≠ 0) ∧
      (∀ x : ℝ, x ≠ 0 → F x ≠ 0) ∧ analyticOrderAt F 0 ≤ 1 ∧
      ∃ b : ℝ, IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 (2 * ℓ) := by
  exact jost_iff_main ℓ hℓ F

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
  exact jost_iff_eigen_main ℓ hℓ K hK F

/-- **Theorem A**, uniqueness. The Jost function determines the potential. -/
theorem jost_injective (q₁ q₂ : ℝ → ℝ) (h₁ : IsPotential q₁) (h₂ : IsPotential q₂)
    (h : jostFunction q₁ = jostFunction q₂) : q₁ =ᵐ[volume.restrict (Set.Ioi 0)] q₂ := by
  exact jost_injective_main q₁ q₂ h₁ h₂ h

/-- **Theorem A**, last part: `type w = 2ℓ(q)` and `2b = ∫ q`. -/
theorem jost_type (q : ℝ → ℝ) (hq : IsPotential q) :
    HasExpType (jostFunction q) (2 * supportEnd q) ∧ ∀ ℓ b : ℝ, 0 ≤ ℓ →
      IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * b) 0 (2 * ℓ) →
      2 * b = ∫ t in Set.Ioi 0, q t := by
  exact jost_type_main q hq

/-! ### Theorem 1.1 -/

/-- **Lemma 3.1**. If `w(0) ≠ 0`, then `Im (w'(x)/w(x)) = ℓ(q) - P(x)` on the real line, where `P` is
the Poisson density of the resonances, and `P` is bounded. -/
theorem phase_derivative (q : ℝ → ℝ) (hq : IsPotential q) (hne : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) (S : ℂ → ℕ) (hS : HasResonanceSet q S) :
    poissonSup S < ⊤ ∧ ∀ x : ℝ,
      (deriv (jostFunction q) x / jostFunction q x).im = supportEnd q - (poisson S x).toReal := by
  exact phase_derivative_main q hq hne h0 S hS

/-- **Theorem 1.1**, criterion. The manuscript also assumes that the multiset is discrete; this
follows from either side. -/
theorem full_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S) ↔
      ∃ (ℓ β : ℝ) (m : ℕ), 0 < ℓ ∧ m ≤ 1 ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
        PhaseCondition (phaseQ S m ℓ) β := by
  exact full_iff_main S hS hsymm hne

/-- **Theorem 1.1**, second part. The potential is unique, and `ℓ`, `m`, `β` are the right endpoint
of its support, the order of the zero of `w` at the origin and `m + ½ ∫ q`. -/
theorem full_unique (S : ℂ → ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hR : HasResonanceSet q S) (hne : ∃ z, S z ≠ 0) :
    (∀ (ℓ β : ℝ) (m : ℕ), m ≤ 1 → PhaseCondition (phaseQ S m ℓ) β →
      ℓ = supportEnd q ∧ analyticOrderAt (jostFunction q) 0 = m ∧
        β = m + 1 / 2 * ∫ t in Set.Ioi 0, q t) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → NoEigenvalues q' → HasResonanceSet q' S →
      q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  exact full_unique_main S q hq hE hR hne

/-- A remark in Section 3.2: a nonzero potential has infinitely many resonances. -/
theorem resonances_infinite (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hℓ : 0 < supportEnd q) : {z : ℂ | resonanceMult q z ≠ 0}.Infinite := by
  exact resonances_infinite_main q hq hE hℓ

/-- **Corollary 3.2**, a simple sufficient condition. -/
theorem full_of_simple (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) (ℓ β : ℝ)
    (hℓ : 0 < ℓ) (hfin : ∀ᵐ x : ℝ, poisson S x < ⊤)
    (h1 : Integrable (phaseQ S 0 ℓ)) (h2 : MemLp (phaseQ S 0 ℓ) 2)
    (h0 : ∫ x, phaseQ S 0 ℓ x = 0) (hx : MemLp (fun x : ℝ => x ^ 2 * phaseQ S 0 ℓ x - β) 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S ∧ supportEnd q = ℓ ∧
      jostFunction q 0 ≠ 0 := by
  exact full_of_simple_main S hS hsymm ℓ β hℓ hfin h1 h2 h0 hx

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2**, criterion. -/
theorem incl_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  exact incl_iff_main S hS

/-- **Theorem 1.2**, second part: the potential can be supported on `[0,ℓ]` with
`ℓ = C (1 + D(S) + 1/c)`, where `C` is an absolute constant. -/
theorem incl_length : ∃ C : ℝ, 0 < C ∧ ∀ S : ℂ → ℕ, InLowerHalfPlane S → poissonSup S < ⊤ →
    ∀ c : ℝ, 0 < c → OutsideLogStrip S c →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        supportEnd q ≤ C * (1 + (poissonSup S).toReal + 1 / c) := by
  exact incl_length_main

/-- **Section 5**, the interpolation problem (5.1), from which the second proof of Theorem 1.2
follows. There is a type `τ` such that for every large `σ` some `g ∈ PW([-τ,τ])` satisfies
`g(0) = 0` and `g(z) = z e^{-iσz}` on `S` with multiplicities; its `L²` norm tends to zero as
`σ → ∞`. -/
theorem interpolation (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hD : poissonSup S < ⊤) (c : ℝ)
    (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ g : ℂ → ℂ, IsPaleyWiener g (-τ) τ ∧ (∫ x : ℝ, ‖g x‖ ^ 2) ≤ η ∧ g 0 = 0 ∧
        ∀ z : ℂ, (S z : ℕ∞) ≤ analyticOrderAt (fun u => g u - u * cexp (-I * σ * u)) z := by
  exact interpolation_main S hS hD c hc hstrip

/-- **Section 5**, conclusion: the second proof of sufficiency in Theorem 1.2, which does not use
Theorem 1.1. For every large `σ` the potential can be chosen so that
`z (w(z) - 1) ∈ PW([σ-τ,σ+τ])`, that is, (2.1) holds with `b = 0`. -/
theorem interpolation_inclusion (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hD : poissonSup S < ⊤)
    (c : ℝ) (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ σ₀ : ℝ, 0 < τ ∧ τ < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ InResonanceSet S q ∧
        IsPaleyWiener (fun z => z * (jostFunction q z - 1)) (σ - τ) (σ + τ) := by
  exact interpolation_inclusion_main S hS hD c hc hstrip

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3**, lower bound. As noted in Appendix A, eigenvalues are allowed. -/
theorem strip_lower (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (C : ℝ) :
    {z : ℂ | resonanceMult q z ≠ 0 ∧
      -z.im < 1 / 2 * Real.log ‖z‖ + 1 / 4 * Real.log (Real.log ‖z‖) + C}.Finite := by
  exact strip_lower_main q hq hℓ C

/-- **Theorem 1.3**, sharpness. -/
theorem strip_sharp (ω : ℝ → ℝ) (hmono : MonotoneOn ω (Set.Ici 0))
    (hunb : Tendsto ω atTop atTop) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ n, resonanceMult q (z n) ≠ 0) ∧ Tendsto (fun n => ‖z n‖) atTop atTop ∧
      ∀ n, -(z n).im <
        1 / 2 * Real.log ‖z n‖ + 1 / 4 * Real.log (Real.log ‖z n‖) + ω ‖z n‖ := by
  exact strip_sharp_main ω hmono hunb

/-! ### Section 6: perturbations of the Dirichlet spectrum -/

/-- Formula (6.1): `E_q(z) = z u(1,z) + i u'(1,z) = i e^{-iz} w(z)` for the solution with
`u(0,z) = 0`, `u'(0,z) = 1`. -/
theorem regular_solution (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (z : ℂ)
    (u u' : ℝ → ℂ) (hu : IsSolution q (z ^ 2) u u') (h0 : u 0 = 0) (h1 : u' 0 = 1) :
    z * u 1 + I * u' 1 = I * cexp (-I * z) * jostFunction q z := by
  exact regular_solution_main q hq hℓ z u u' hu h0 h1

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
  exact realize_main k d hk hk0 hd hd2 hsmall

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
  exact single_main k d Y hk0 hk hd hd2 hgrow hY

/-- The first example after **Proposition 6.2**: resonances with
`-Im z = (½ + θ) log Re z + ½ log((1+2θ)/θ) + o(1)`. -/
theorem example_power (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧ Tendsto (fun n => (z n).re) atTop atTop ∧
      Tendsto (fun n => -(z n).im - ((1 / 2 + θ) * Real.log (z n).re +
        1 / 2 * Real.log ((1 + 2 * θ) / θ))) atTop (𝓝 0) := by
  exact example_power_main θ hθ hθ'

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
  exact example_log_main

/-! ### Appendix A: bound states -/

/-- **Theorem A.1**, criterion. -/
theorem eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S)
    (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty) (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ)
    (hm : m ≤ 1) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ HasResonanceSet q S ∧ HasEigenvalues q K ∧
      analyticOrderAt (jostFunction q) 0 = m) ↔
    ParityCondition S K m ∧ (∀ᵐ x : ℝ, poisson S x < ⊤) ∧
      ∃ ℓ β : ℝ, 0 < ℓ ∧ PhaseCondition (phaseQEigen S K m ℓ) β := by
  exact eigen_iff_main S hS hsymm hne K hK hpos m hm

/-- **Theorem A.1**, second part: uniqueness and the values of `ℓ` and `β`. -/
theorem eigen_unique (S : ℂ → ℕ) (hne : ∃ z, S z ≠ 0) (K : Finset ℝ) (hK : K.Nonempty)
    (hpos : ∀ κ ∈ K, 0 < κ) (m : ℕ) (q : ℝ → ℝ) (hq : IsPotential q) (hR : HasResonanceSet q S)
    (hE : HasEigenvalues q K) (hm : analyticOrderAt (jostFunction q) 0 = m) :
    (∀ ℓ β : ℝ, PhaseCondition (phaseQEigen S K m ℓ) β →
      ℓ = supportEnd q ∧ β = 1 / 2 * (∫ t in Set.Ioi 0, q t) + 2 * ∑ κ ∈ K, κ + m) ∧
    ∀ q' : ℝ → ℝ, IsPotential q' → HasResonanceSet q' S → HasEigenvalues q' K →
      analyticOrderAt (jostFunction q') 0 = m → q' =ᵐ[volume.restrict (Set.Ioi 0)] q := by
  exact eigen_unique_main S hne K hK hpos m q hq hR hE hm

/-- **Theorem A.2**. Allowing eigenvalues does not change the class of multisets contained in
resonance sets. -/
theorem incl_eigen_iff (S : ℂ → ℕ) (hS : InLowerHalfPlane S) :
    (∃ q : ℝ → ℝ, IsPotential q ∧ InResonanceSet S q) ↔
      poissonSup S < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ OutsideLogStrip S c := by
  exact incl_eigen_iff_main S hS

end HalfLine
