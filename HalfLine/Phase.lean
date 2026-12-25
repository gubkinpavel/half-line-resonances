module

public import HalfLine.RemoveZero
public import HalfLine.LogPhase

/-!
# The phase on the real line: Lemma 3.1

If `w(0) ≠ 0`, then `Im (w'(x)/w(x)) = ℓ(q) - P(x)` on the real line, where `P` is the Poisson density
of the resonances, and `P` is bounded.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- `w'(-x) = -conj (w'(x))` on the real line. -/
theorem deriv_neg_real {F : ℂ → ℂ} (dF : Differentiable ℂ F)
    (hs : ∀ z, F (-conj z) = conj (F z)) (x : ℝ) : deriv F (-x) = -conj (deriv F x) := by
  have h1 : HasDerivAt (fun t : ℝ => F (-t)) (-deriv F (-x)) x := by
    have := ((dF (-x)).hasDerivAt.comp (x : ℂ) (hasDerivAt_neg (x : ℂ))).comp_ofReal
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => conj (F t)) (conj (deriv F x)) x :=
    (dF x).hasDerivAt.comp_ofReal.star
  have h3 : (fun t : ℝ => F (-t)) = fun t : ℝ => conj (F t) := funext fun t => by
    have := hs t
    rwa [conj_ofReal] at this
  rw [h3] at h1
  rw [← h1.unique h2, neg_neg]

/-- **Lemma 3.1**. If `w(0) ≠ 0`, then `Im (w'(x)/w(x)) = ℓ(q) - P(x)` on the real line, where `P` is
the Poisson density of the resonances, and `P` is bounded. -/
theorem phase_derivative_main (q : ℝ → ℝ) (hq : IsPotential q) (hne : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) (S : ℂ → ℕ) (hS : HasResonanceSet q S) :
    poissonSup S < ⊤ ∧ ∀ x : ℝ,
      (deriv (jostFunction q) x / jostFunction q x).im = supportEnd q - (poisson S x).toReal := by
  have hB := blaschkeSet_resonances hq hne hS
  have dw := (jostFunction_spec_main q hq).1
  have hw0 : ∀ z : ℂ, 0 ≤ z.im → jostFunction q z ≠ 0 := fun z hz =>
    jost_ne_zero_of_im_nonneg hq hne h0 hz
  have hfac := fun x : ℝ => jost_eq_blaschke hq hne h0 hS (z := x) (by simp)
  have hsx : ∀ x : ℝ, jostFunction q (-x) = conj (jostFunction q x) := fun x => by
    have := jost_symm hq x
    rwa [conj_ofReal] at this
  have main : ∀ x : ℝ,
      (deriv (jostFunction q) x / jostFunction q x).im = supportEnd q - (poisson S x).toReal := by
    intro x
    set w := jostFunction q
    set ℓ := supportEnd q
    set P := (poisson S x).toReal
    -- differentiate `w(x) = e^{2iℓx} B(x) w(-x)` along the real line
    have d1 : HasDerivAt (fun z : ℂ => cexp (2 * I * ℓ * z)) (cexp (2 * I * ℓ * x) * (2 * I * ℓ))
        x := by
      have := ((hasDerivAt_id (x : ℂ)).const_mul (2 * I * (ℓ : ℂ))).cexp
      simpa using this
    have d2 : HasDerivAt (fun z : ℂ => w (-z)) (-deriv w (-x)) x := by
      simpa [Function.comp_def] using
        (dw (-x)).hasDerivAt.comp (x : ℂ) (hasDerivAt_neg (x : ℂ))
    have d3 := ((d1.fun_mul (hasDerivAt_blaschke_real hB x)).fun_mul d2).comp_ofReal
    have d4 := (dw x).hasDerivAt.comp_ofReal
    rw [show (fun y : ℝ => w y) = fun y : ℝ => cexp (2 * I * ℓ * y) * blaschke S y * w (-y) from
      funext hfac] at d4
    have h1 := d4.unique d3
    rw [deriv_neg_real dw (jost_symm hq), neg_neg] at h1
    have h2 := hfac x
    have h3 : w x ≠ 0 := hw0 x (by simp)
    have h4 : conj (w x) ≠ 0 := (map_ne_zero _).2 h3
    have h5 : cexp (2 * I * ℓ * x) * blaschke S x = w x / conj (w x) := by
      rw [eq_div_iff h4, ← hsx]; exact h2.symm
    have h6 : deriv w x / w x = 2 * I * ((ℓ - P : ℝ) : ℂ) + conj (deriv w x / w x) := by
      rw [div_eq_iff h3]
      refine h1.trans ?_
      rw [map_div₀, hsx,
        show cexp (2 * I * ℓ * x) * (2 * I * ℓ) * blaschke S x +
          cexp (2 * I * ℓ * x) * (-2 * I * P * blaschke S x) =
          (cexp (2 * I * ℓ * x) * blaschke S x) * (2 * I * ((ℓ - P : ℝ) : ℂ)) by push_cast; ring, h5]
      field_simp
    have h7 := congrArg Complex.im h6
    rw [add_im, conj_im, mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, im_ofReal_mul,
      I_mul_im, ofReal_re] at h7
    linarith
  refine ⟨?_, main⟩
  have hℓ := supportEnd_nonneg q
  obtain ⟨C, -, hC⟩ := norm_logDeriv_le_of_pw (by positivity) dw (jost_pw hq) hw0
  refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := supportEnd q + C))
  rw [← ENNReal.ofReal_toReal (poisson_lt_top hB x).ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := main x
  have h2 := (abs_le.1 (abs_im_le_norm (deriv (jostFunction q) x / jostFunction q x))).1
  have h3 := (le_mul_of_one_le_left (norm_nonneg (deriv (jostFunction q) x / jostFunction q x))
    (by linarith [norm_nonneg (x : ℂ)] : 1 ≤ 1 + ‖(x : ℂ)‖)).trans (hC x (by simp))
  linarith

end HalfLine
