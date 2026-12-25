module

public import HalfLine.DbarNormal
public import HalfLine.HormanderWeight

/-!
# Weyl's lemma for the Cauchy-Riemann operator

A locally integrable function with `dbar f = 0` in the weak sense coincides almost everywhere with
an entire function. The convolutions with smooth bump functions are entire and locally uniformly
bounded, so one can pass to the limit by Montel's theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace HalfLine

namespace Hormander

/-- The Cauchy-Riemann equation `dbar f = 0` implies complex differentiability. -/
theorem differentiable_of_dbar_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (h : ∀ z, dbar f z = 0) : Differentiable ℂ f := fun z => by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hf z, ?_⟩
  have h1 : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 := h z
  rw [smul_eq_mul]
  linear_combination (-I) * h1 + fderiv ℝ f z I * I_mul_I

variable (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ}

/-- The mollification of `f`. -/
def molly (φ : ContDiffBump (0 : ℂ)) (f : ℂ → ℂ) : ℂ → ℂ := φ.normed volume ⋆[lsmul ℝ ℝ] f

theorem molly_apply (z : ℂ) : molly φ f z = ∫ t, φ.normed volume t • f (z - t) := rfl

theorem fderiv_molly (hf : LocallyIntegrable f) (z v : ℂ) :
    DifferentiableAt ℝ (molly φ f) z ∧
      fderiv ℝ (molly φ f) z v = ∫ t, fderiv ℝ (φ.normed volume) (z - t) v • f t := by
  have hc : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have h := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left (μ := volume) (lsmul ℝ ℝ) hc hf z
  refine ⟨h.differentiableAt, ?_⟩
  have hi : ConvolutionExistsAt (fderiv ℝ (φ.normed volume)) f z
      ((lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ) volume :=
    (φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left _ (hc.continuous_fderiv one_ne_zero) hf z
  change fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ] f) z v = _
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi,
    ← integral_sub_left_eq_self _ _ z]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp

theorem dbar_molly_eq_zero (hf : LocallyIntegrable f)
    (hw : ∀ γ : ℂ → ℂ, ContDiff ℝ ∞ γ → HasCompactSupport γ → ∫ z, f z * dbar γ z = 0) (z : ℂ) :
    dbar (molly φ f) z = 0 := by
  have hc : ContDiff ℝ ∞ (φ.normed (volume : Measure ℂ)) := φ.contDiff_normed
  have hd : Differentiable ℝ (φ.normed (volume : Measure ℂ)) := hc.differentiable (by simp)
  set γ : ℂ → ℂ := fun t => (φ.normed volume (z - t) : ℂ)
  have hγ : ContDiff ℝ ∞ γ := ofRealCLM.contDiff.comp (hc.comp (contDiff_const.sub contDiff_id))
  have hγs : HasCompactSupport γ := by
    have h1 : HasCompactSupport fun t => φ.normed (volume : Measure ℂ) (z - t) :=
      φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
    exact h1.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero
  have hder : ∀ t v : ℂ, fderiv ℝ γ t v = -(fderiv ℝ (φ.normed volume) (z - t) v : ℂ) := by
    intro t v
    have h1 : HasFDerivAt (fun t : ℂ => z - t) (-(ContinuousLinearMap.id ℝ ℂ)) t :=
      (hasFDerivAt_id t).const_sub z
    have h2 := (ofRealCLM.hasFDerivAt).comp t ((hd (z - t)).hasFDerivAt.comp t h1)
    have h3 : fderiv ℝ γ t = _ := h2.fderiv
    rw [h3]; simp
  have key := hw γ hγ hγs
  have hi : ∀ v : ℂ, Integrable fun t => fderiv ℝ (φ.normed volume) (z - t) v • f t := fun v => by
    have h1 : Continuous fun t => fderiv ℝ (φ.normed volume) (z - t) v :=
      ((hc.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    refine hf.integrable_smul_left_of_hasCompactSupport h1 ?_
    have h2 := (φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ
    exact (h2.comp_homeomorph (Homeomorph.subLeft z)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) rfl
  rw [dbar, (fderiv_molly φ hf z 1).2, (fderiv_molly φ hf z I).2, ← integral_const_mul,
    ← integral_add (hi 1) ((hi I).const_mul I)]
  rw [← neg_eq_zero, ← integral_neg]
  refine Eq.trans ?_ key
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [dbar, hder, real_smul]
  ring

theorem lintegral_ball_molly_le (hf : LocallyIntegrable f) (hr : φ.rOut ≤ 1) (z : ℂ) :
    ∫⁻ w in ball z 1, ‖molly φ f w‖ₑ ≤ ∫⁻ w in ball z 2, ‖f w‖ₑ := by
  have hφc : Continuous (φ.normed (volume : Measure ℂ)) := φ.continuous_normed
  have hm : AEMeasurable (fun p : ℂ × ℂ => ‖φ.normed volume p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ)
      ((volume.restrict (ball z 1)).prod volume) := by
    refine AEMeasurable.mul (hφc.comp continuous_snd).eNorm.measurable.aemeasurable ?_
    refine AEStronglyMeasurable.eNorm ?_
    have h1 : AEStronglyMeasurable (fun p : ℂ × ℂ => f (p.1 - p.2)) (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mono_ac (Measure.restrict_le_self.absolutelyContinuous.prod .rfl)
  calc ∫⁻ w in ball z 1, ‖molly φ f w‖ₑ
      ≤ ∫⁻ w in ball z 1, ∫⁻ t, ‖φ.normed volume t‖ₑ * ‖f (w - t)‖ₑ := by
        refine lintegral_mono fun w => ?_
        rw [molly_apply]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp_rw [eNorm_smul]
    _ = ∫⁻ t, ∫⁻ w in ball z 1, ‖φ.normed volume t‖ₑ * ‖f (w - t)‖ₑ := lintegral_lintegral_swap hm
    _ ≤ ∫⁻ t, ‖φ.normed (volume : Measure ℂ) t‖ₑ * ∫⁻ w in ball z 2, ‖f w‖ₑ := by
        refine lintegral_mono fun t => ?_
        rw [lintegral_const_mul' _ _ (by simp)]
        by_cases ht : φ.normed (volume : Measure ℂ) t = 0
        · simp [ht]
        refine mul_le_mul_right ?_ _
        have ht' : ‖t‖ < 1 := by
          have : t ∈ Function.support (φ.normed (volume : Measure ℂ)) := ht
          rw [φ.support_normed_eq, mem_ball_zero_iff] at this
          linarith
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
          ← lintegral_sub_right_eq_self ((ball z 2).indicator fun w => ‖f w‖ₑ) t]
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ ball z 1
        · have : w - t ∈ ball z 2 := by
            rw [mem_ball_iff_norm] at hw ⊢
            calc ‖w - t - z‖ = ‖(w - z) - t‖ := by congr 1; ring
              _ ≤ ‖w - z‖ + ‖t‖ := norm_sub_le _ _
              _ < 2 := by linarith
          simp [indicator_of_mem hw, indicator_of_mem this]
        · simp [indicator_of_notMem hw]
    _ = ∫⁻ w in ball z 2, ‖f w‖ₑ := by
        rw [lintegral_mul_const _ (by fun_prop)]
        have : ∫⁻ t, ‖φ.normed (volume : Measure ℂ) t‖ₑ = 1 := by
          have h1 := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
            (.of_forall φ.nonneg_normed)
          rw [φ.integral_normed, ENNReal.ofReal_one] at h1
          rw [h1]
          refine lintegral_congr fun t => ?_
          rw [Real.eNorm_eq_ofReal (φ.nonneg_normed t)]
        rw [this, one_mul]

/-- **Weyl's lemma** for the Cauchy-Riemann operator. -/
theorem weyl (hf : LocallyIntegrable f)
    (hw : ∀ γ : ℂ → ℂ, ContDiff ℝ ∞ γ → HasCompactSupport γ → ∫ z, f z * dbar γ z = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ f =ᵐ[volume] g := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hd : ∀ n, Differentiable ℂ (molly (φ n) f) := fun n =>
    differentiable_of_dbar_eq_zero (fun z => (fderiv_molly (φ n) hf z 0).1)
      (dbar_molly_eq_zero (φ n) hf hw)
  have hfin : ∀ k : ℕ, ∫⁻ w in closedBall (0 : ℂ) (k + 2), ‖f w‖ₑ < ⊤ := fun k =>
    (hf.integrableOn_isCompact (isCompact_closedBall _ _)).2
  have hB : ∀ (n k : ℕ) (z : ℂ), ‖z‖ ≤ k →
      ‖molly (φ n) f z‖ ≤ (∫⁻ w in closedBall (0 : ℂ) (k + 2), ‖f w‖ₑ).toReal := by
    intro n k z hz
    have hr : (φ n).rOut ≤ 1 := by
      change (1 : ℝ) / (n + 1) ≤ 1
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h1 := (enorm_le_lintegral (hd n) z).trans (lintegral_ball_molly_le (φ n) hf hr z)
    have h2 : ball z 2 ⊆ closedBall (0 : ℂ) (k + 2) := by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (w - z) z
      rw [sub_add_cancel] at this; linarith
    have h3 := h1.trans (lintegral_mono_set h2)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (hfin k).ne h3
  obtain ⟨g, hg, ψ, hψ, hlim⟩ := montel hd hB
  refine ⟨g, hg, ?_⟩
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (l := atTop)
    (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => by
      change (1 : ℝ) / (n + 1) ≤ 2 * (1 / (2 * (n + 1)))
      apply le_of_eq; field_simp) hf
  filter_upwards [hae] with z hz
  exact tendsto_nhds_unique (hz.comp hψ.tendsto_atTop) 
    ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z))

end Hormander

end HalfLine
