module

public import HalfLine.WeightCutoff
public import HalfLine.WeightPsi

/-!
# The right hand side of the `∂̄`-equation

`p_σ(z) = (z+i) e^{-iσ(z+i)}` and the function `χ p_σ`. The integrals of `|∂̄(χ p_σ)|² κ⁻¹ e^{-Ψ_δ}` and
of `|χ p_σ|²` over the plane tend to zero as `σ → ∞`, uniformly in `δ`. On the support of `χ` one has
`t = s - 1 ≥ h(x)`, all the other factors are at most `C e^{bt}`, and `|p_σ|² = |z+i|² e^{-2σt}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ContDiff

namespace HalfLine

namespace Hormander

/-- The function `p_σ(z) = (z+i) e^{-iσ(z+i)}`. -/
def pSig (σ : ℝ) (z : ℂ) : ℂ := (z + I) * cexp (-I * σ * (z + I))

/-- The function `χ p_σ`. -/
def src (ε σ : ℝ) (z : ℂ) : ℂ := (cut ε z : ℂ) * pSig σ z

theorem differentiable_pSig (σ : ℝ) : Differentiable ℂ (pSig σ) := by unfold pSig; fun_prop

theorem norm_pSig (σ : ℝ) (z : ℂ) :
    ‖pSig σ z‖ = ‖z + I‖ * Real.exp (-(σ * (-z.im - 1))) := by
  rw [pSig, norm_mul, norm_exp]
  congr 2
  simp; ring

theorem norm_pSig_sq_le (σ : ℝ) (z : ℂ) :
    ‖pSig σ z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 * Real.exp (-(2 * σ * (-z.im - 1))) := by
  have h1 : ‖z + I‖ ≤ 1 + ‖z‖ := by
    have := norm_add_le z I
    rw [norm_I] at this; linarith
  rw [norm_pSig, mul_pow, ← Real.exp_natCast_mul]
  have h2 : ((2 : ℕ) : ℝ) * -(σ * (-z.im - 1)) = -(2 * σ * (-z.im - 1)) := by push_cast; ring
  rw [h2]
  gcongr

variable {ε : ℝ}

theorem contDiff_src (hε : 0 < ε) (σ : ℝ) : ContDiff ℝ ∞ (src ε σ) := by
  have h1 : ContDiff ℝ ∞ fun z => (cut ε z : ℂ) := ofRealCLM.contDiff.comp (contDiff_cut hε)
  have h2 : ContDiff ℝ ∞ (pSig σ) :=
    ((differentiable_pSig σ).contDiff (n := ∞)).restrict_scalars ℝ
  exact h1.mul h2

/-- `∂̄(χ p_σ) = p_σ ∂̄χ`. -/
theorem dbar_src (hε : 0 < ε) (σ : ℝ) (z : ℂ) : dbar (src ε σ) z =
    pSig σ z * ((fderiv ℝ (cut ε) z 1 : ℂ) + I * (fderiv ℝ (cut ε) z I : ℂ)) := by
  have h1 : HasFDerivAt (fun z => (cut ε z : ℂ)) (ofRealCLM.comp (fderiv ℝ (cut ε) z)) z :=
    ofRealCLM.hasFDerivAt.comp z ((contDiff_cut hε).differentiable (by simp) z).hasFDerivAt
  have h2 := ((differentiable_pSig σ) z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 : fderiv ℝ (src ε σ) z = _ := (h1.mul h2).fderiv
  rw [dbar, h3]
  simp
  linear_combination ((cut ε z : ℂ) * deriv (pSig σ) z) * I_mul_I

/-- `1 + |z| ≤ 4 e^{at}` where `t = s - 1 ≥ h(x)` and `a = 1 + 1/(2ε)`. -/
theorem one_add_norm_le (hε : 0 < ε) {z : ℂ} (h : prof ε z.re ≤ -z.im - 1) :
    1 + ‖z‖ ≤ 4 * Real.exp ((1 + 1 / (2 * ε)) * (-z.im - 1)) := by
  set t := -z.im - 1 with ht
  have ht0 : 0 < t := (prof_pos hε _).trans_le h
  have hr : 0 < 1 / (2 * ε) := by positivity
  have e1 : Real.exp t ≤ Real.exp ((1 + 1 / (2 * ε)) * t) := by gcongr; nlinarith
  have e2 : |z.re| ≤ Real.exp ((1 + 1 / (2 * ε)) * t) := by
    have h1 : Real.log (Real.exp 2 + z.re ^ 2) / 2 ≤ 1 / (2 * ε) * t := by
      rw [prof] at h
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    have h2 : |z.re| ≤ Real.exp (Real.log (Real.exp 2 + z.re ^ 2) / 2) := by
      refine abs_le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [← Real.exp_natCast_mul]
      have : ((2 : ℕ) : ℝ) * (Real.log (Real.exp 2 + z.re ^ 2) / 2) =
        Real.log (Real.exp 2 + z.re ^ 2) := by push_cast; ring
      rw [this, Real.exp_log (by positivity)]
      linarith [Real.exp_pos 2]
    exact h2.trans (Real.exp_le_exp.2 (by nlinarith))
  have h3 := norm_le_abs_re_add_abs_im z
  have h4 : |z.im| = t + 1 := by rw [abs_of_neg (by linarith)]; linarith
  have h5 := Real.add_one_le_exp t
  linarith

/-- The final form of the pointwise bounds. -/
theorem decay_of_le (hε : 0 < ε) {z : ℂ} (h : prof ε z.re ≤ -z.im - 1) {X C₁ b₁ σ : ℝ}
    (hC₁ : 0 ≤ C₁) (hX : X ≤ C₁ * (1 + ‖z‖) ^ 5 * Real.exp (b₁ * (-z.im - 1)) *
      Real.exp (-(2 * σ * (-z.im - 1))))
    (hσ : 9 * (1 + 1 / (2 * ε)) + b₁ ≤ 2 * σ) :
    X ≤ C₁ * 4 ^ 9 * Real.exp (-(2 * ε * (2 * σ - (9 * (1 + 1 / (2 * ε)) + b₁)))) *
      (1 + ‖z‖) ^ (-(4 : ℝ)) := by
  have h1 := one_add_norm_le hε h
  have h2 := (two_mul_le_prof hε.le z.re).trans h
  set t := -z.im - 1
  set a := 1 + 1 / (2 * ε)
  have hn : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h4 : (1 + ‖z‖) ^ (4 : ℝ) = (1 + ‖z‖) ^ 4 := by exact_mod_cast Real.rpow_natCast (1 + ‖z‖) 4
  rw [h4]
  calc X * (1 + ‖z‖) ^ 4 ≤ (C₁ * (1 + ‖z‖) ^ 5 * Real.exp (b₁ * t) * Real.exp (-(2 * σ * t))) *
        (1 + ‖z‖) ^ 4 := by gcongr
    _ = C₁ * (1 + ‖z‖) ^ 9 * (Real.exp (b₁ * t) * Real.exp (-(2 * σ * t))) := by ring
    _ ≤ C₁ * (4 * Real.exp (a * t)) ^ 9 * (Real.exp (b₁ * t) * Real.exp (-(2 * σ * t))) := by
        gcongr
    _ = C₁ * 4 ^ 9 * Real.exp (-((2 * σ - (9 * a + b₁)) * t)) := by
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_add,
          show -((2 * σ - (9 * a + b₁)) * t) = ((9 : ℕ) : ℝ) * (a * t) + (b₁ * t + -(2 * σ * t)) by
            push_cast; ring, Real.exp_add (((9 : ℕ) : ℝ) * (a * t))]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        rw [mul_comm (2 * ε)]
        exact mul_le_mul_of_nonneg_left h2 (by linarith)

theorem norm_src_sq_le (hε : 0 < ε) (σ : ℝ) (z : ℂ)
    (hσ : 9 * (1 + 1 / (2 * ε)) + 0 ≤ 2 * σ) :
    ‖src ε σ z‖ ^ 2 ≤ 1 * 4 ^ 9 * Real.exp (-(2 * ε * (2 * σ - (9 * (1 + 1 / (2 * ε)) + 0)))) *
      (1 + ‖z‖) ^ (-(4 : ℝ)) := by
  by_cases h : -z.im - 1 ≤ prof ε z.re
  · rw [src, cut_eq_zero hε h]; simp; positivity
  · push Not at h
    refine decay_of_le hε h.le zero_le_one ?_ hσ
    rw [src, norm_mul, mul_pow, norm_real, Real.norm_eq_abs]
    have h1 := pow_le_one₀ (n := 2) (abs_nonneg _) (abs_cut_le (ε := ε) z)
    have h2 : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 5 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num)
    calc _ ≤ 1 * ((1 + ‖z‖) ^ 5 * Real.exp (-(2 * σ * (-z.im - 1)))) := by
          gcongr
          exact (norm_pSig_sq_le σ z).trans (by gcongr)
      _ = _ := by simp

theorem inv_lapBound_le (z : ℂ) : (lapBound z)⁻¹ ≤ (1 + ‖z‖) ^ 3 := by
  rw [lapBound, inv_div]
  have h1 : rt z.im ≤ 1 + ‖z‖ := (rt_le _).trans (by gcongr; exact abs_im_le_norm z)
  have h2 := rt_pos z.im
  calc rt z.im ^ 3 / 2 ≤ rt z.im ^ 3 := by
        have : 0 < rt z.im ^ 3 := by positivity
        linarith
    _ ≤ _ := by gcongr

variable {S : ℂ → ℕ} {c : ℝ}

/-- The pointwise bound for the right hand side of Hörmander's estimate. -/
theorem dbar_src_le (hD : poissonSup S < ⊤) (hc : 0 < c) (hS : OutsideLogStrip S c)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hεc : ε ≤ c / 8) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C₁ b₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ b₁ ∧ ∀ σ δ : ℝ, 0 < δ → δ ≤ 1 →
      9 * (1 + 1 / (2 * ε)) + b₁ ≤ 2 * σ → ∀ z : ℂ,
        ‖dbar (src ε σ) z‖ ^ 2 * (lapBound z)⁻¹ * Real.exp (-psiReg (shiftSet S) A δ z) ≤
          C₁ * 4 ^ 9 * Real.exp (-(2 * ε * (2 * σ - (9 * (1 + 1 / (2 * ε)) + b₁)))) *
            (1 + ‖z‖) ^ (-(4 : ℝ)) := by
  obtain ⟨E, hE0, hE⟩ := exists_dbar_cut_bound hε hε'
  have hDV := poissonSup_shiftSet_lt_top hD hc hS
  have hV := blaschkeSet_of_poissonSup (fun z hz => shiftSet_im_le hc hS hz) hDV
  set D := (poissonSup (shiftSet S)).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ sepK ε := by unfold sepK; positivity
  refine ⟨E ^ 2 * (2 * Real.exp (4 * sepK ε * D)), 4 * sepK ε * D, by positivity, by positivity,
    fun σ δ hδ hδ1 hσ z => ?_⟩
  by_cases h : prof ε z.re ≤ -z.im - 1 ∧ -z.im - 1 ≤ 2 * prof ε z.re
  · refine decay_of_le hε h.1 (by positivity) ?_ hσ
    have hp := prof_pos hε z.re
    have hs : 0 ≤ -z.im := by linarith [h.1]
    have h1 := exp_le_norm_blaschke hV (x := z.re) (s := -z.im) hs hK0 fun l hl =>
      separation hc hε hε' hεc hS h.1 h.2 hl
    have h2 : ((z.re : ℂ) - (-z.im : ℝ) * I) = z := by apply Complex.ext <;> simp
    rw [h2] at h1
    have h3 : (poisson (shiftSet S) z.re).toReal ≤ D :=
      ENNReal.toReal_mono hDV.ne (le_iSup (poisson (shiftSet S)) z.re)
    have h4 : Real.exp (-(2 * sepK ε * -z.im * D)) ≤ ‖blaschke (shiftSet S) z‖ :=
      le_trans (by gcongr) h1
    have h5 := exp_neg_psiReg_le (A := A) hA hδ hδ1 (by linarith [h.1] : z.im < 0)
      (Real.exp_pos _) h4
    have h6 : 2 * (Real.exp (-(2 * sepK ε * -z.im * D)) ^ 2)⁻¹ =
        2 * Real.exp (4 * sepK ε * D) * Real.exp (4 * sepK ε * D * (-z.im - 1)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg, mul_assoc 2 (Real.exp _), ← Real.exp_add]
      congr 2; push_cast; ring
    rw [h6] at h5
    have h7 : ‖dbar (src ε σ) z‖ ^ 2 ≤
        (1 + ‖z‖) ^ 2 * Real.exp (-(2 * σ * (-z.im - 1))) * E ^ 2 := by
      rw [dbar_src hε, norm_mul, mul_pow]
      have := (hE z).1
      gcongr
      exact norm_pSig_sq_le σ z
    have h8 : 0 ≤ (lapBound z)⁻¹ := by
      rw [lapBound]; have := rt_pos z.im; positivity
    calc _ ≤ ((1 + ‖z‖) ^ 2 * Real.exp (-(2 * σ * (-z.im - 1))) * E ^ 2) * (1 + ‖z‖) ^ 3 *
          (2 * Real.exp (4 * sepK ε * D) * Real.exp (4 * sepK ε * D * (-z.im - 1))) := by
          gcongr
          exact inv_lapBound_le z
      _ = _ := by ring
  · rw [dbar_src hε, (hE z).2 h]
    simp
    positivity

/-- Exponential decay of the integrals. -/
theorem lintegral_small {ε b C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ F : ℂ → ℝ,
      (∀ z, F z ≤ C * Real.exp (-(2 * ε * (2 * σ - b))) * (1 + ‖z‖) ^ (-(4 : ℝ))) →
        ∫⁻ z, ENNReal.ofReal (F z) ≤ ENNReal.ofReal η := by
  have hi : Integrable fun z : ℂ => (1 + ‖z‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by rw [finrank_real_complex]; norm_num)
  set J := ∫ z : ℂ, (1 + ‖z‖) ^ (-(4 : ℝ))
  have hJ : 0 ≤ J := integral_nonneg fun z => by positivity
  have hlim : Tendsto (fun σ : ℝ => C * Real.exp (-(2 * ε * (2 * σ - b))) * J) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ => 2 * ε * (2 * σ - b)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos))
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C).mul_const J
  obtain ⟨σ₀, h0⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hη))
  refine ⟨σ₀, fun σ hσ F hF => ?_⟩
  calc ∫⁻ z, ENNReal.ofReal (F z)
      ≤ ∫⁻ z : ℂ, ENNReal.ofReal (C * Real.exp (-(2 * ε * (2 * σ - b))) *
          (1 + ‖z‖) ^ (-(4 : ℝ))) := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hF z)
    _ = ENNReal.ofReal (C * Real.exp (-(2 * ε * (2 * σ - b))) * J) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (.of_forall fun z => by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h0 σ hσ)

/-- The `o(1)` estimates of Section 5.2. -/
theorem src_small (hD : poissonSup S < ⊤) (hc : 0 < c) (hS : OutsideLogStrip S c)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hεc : ε ≤ c / 8) {A : ℝ} (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ →
      (∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ z, ENNReal.ofReal (‖dbar (src ε σ) z‖ ^ 2 * (lapBound z)⁻¹ *
        Real.exp (-psiReg (shiftSet S) A δ z)) ≤ ENNReal.ofReal η) ∧
      ∫⁻ z, ENNReal.ofReal (‖src ε σ z‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨C₁, b₁, hC₁, -, h1⟩ := dbar_src_le hD hc hS hε hε' hεc hA
  obtain ⟨σ₁, h2⟩ := lintegral_small (b := 9 * (1 + 1 / (2 * ε)) + b₁) hε
    (by positivity : 0 ≤ C₁ * 4 ^ 9) hη
  obtain ⟨σ₂, h3⟩ := lintegral_small (b := 9 * (1 + 1 / (2 * ε)) + 0) hε
    (by positivity : (0 : ℝ) ≤ 1 * 4 ^ 9) hη
  refine ⟨max (max σ₁ σ₂) (max ((9 * (1 + 1 / (2 * ε)) + b₁) / 2)
    ((9 * (1 + 1 / (2 * ε)) + 0) / 2)), fun σ hσ => ?_⟩
  simp only [max_le_iff] at hσ
  obtain ⟨⟨hσ1, hσ2⟩, hσ3, hσ4⟩ := hσ
  refine ⟨fun δ hδ hδ1 => h2 σ hσ1 _ fun z => ?_, h3 σ hσ2 _ fun z => ?_⟩
  · exact h1 σ δ hδ hδ1 (by linarith) z
  · exact norm_src_sq_le hε σ z (by linarith)

end Hormander

end HalfLine
