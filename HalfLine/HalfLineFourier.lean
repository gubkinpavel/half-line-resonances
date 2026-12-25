module

public import HalfLine.PaleyWienerCriterion

/-!
# Fourier transforms on the half-line: derivatives

The transform `ftL2` turns a derivative into the multiplication by `2πiw`, and the multiplication by
`-2πix` into a derivative. We also compute the transform of `x/(1+x²)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform SchwartzMap
open scoped ENNReal ComplexConjugate

namespace HalfLine

/-- If a function and its derivative are integrable, the integral of the derivative is zero. -/
theorem IsPrim.integral_eq_zero {P p : ℝ → ℂ} (h : IsPrim P p) (hP : Integrable P)
    (hp : Integrable p) : ∫ x, p x = 0 := by
  have e : ∀ x, P x = P 0 + ∫ t in (0 : ℝ)..x, p t := fun x => by rw [← h.eq]; ring
  have h1 : Tendsto P atTop (𝓝 (P 0 + ∫ t in Ioi 0, p t)) := by
    refine Tendsto.congr (fun x => (e x).symm) ?_
    simpa using (intervalIntegral_tendsto_integral_Ioi 0 hp.integrableOn tendsto_id).const_add (P 0)
  have h2 : Tendsto P atBot (𝓝 (P 0 - ∫ t in Iic 0, p t)) := by
    have := (intervalIntegral_tendsto_integral_Iic 0 hp.integrableOn tendsto_id).const_sub (P 0)
    refine this.congr fun x => ?_
    simp only [id]
    rw [e x, intervalIntegral.integral_symm 0 x]; ring
  have h3 := IntegrableAtFilter.eq_zero_of_tendsto (μ := volume) ⟨univ, univ_mem, hP.integrableOn⟩
    (fun s hs => ?_) h1
  have h4 := IntegrableAtFilter.eq_zero_of_tendsto (μ := volume) ⟨univ, univ_mem, hP.integrableOn⟩
    (fun s hs => ?_) h2
  · rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hp.integrableOn hp.integrableOn]
    linear_combination h3 - h4
  · obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
    exact top_le_iff.1 ((by simp : (⊤ : ℝ≥0∞) ≤ volume (Iic a)).trans (measure_mono ha))
  · obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
    exact top_le_iff.1 ((by simp : (⊤ : ℝ≥0∞) ≤ volume (Ici a)).trans (measure_mono ha))

/-- The function `2πi x φ(x)` for a Schwartz function `φ`. -/
def mulX (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => 2 * Real.pi * I * (x : ℂ)) φ

theorem mulX_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : mulX φ x = 2 * Real.pi * I * x * φ x := by
  have h : Function.HasTemperateGrowth fun x : ℝ => 2 * Real.pi * I * (x : ℂ) := by fun_prop
  rw [mulX, SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul]

theorem hasDerivAt_fourier_schwartz (φ : 𝓢(ℝ, ℂ)) (w : ℝ) :
    HasDerivAt (𝓕 (φ : ℝ → ℂ)) (-𝓕 (mulX φ : ℝ → ℂ) w) w := by
  have h1 : Integrable fun x : ℝ => x • φ x := by
    have := (mulX φ).integrable (μ := volume) |>.const_mul (2 * Real.pi * I : ℂ)⁻¹
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [mulX_apply, real_smul]; field_simp
  convert! Real.hasDerivAt_fourier φ.integrable h1 w using 1
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mulX_apply, ← smul_neg]
  congr 1; simp

variable {F f g : ℝ → ℂ}

theorem locallyIntegrable_mul_ftL2 (F : ℝ → ℂ) :
    LocallyIntegrable fun w : ℝ => 2 * Real.pi * I * w * ftL2 F w :=
  ((memLp_ftL2 F).locallyIntegrable (by norm_num)).continuous_smul (𝕜 := ℂ)
    (g := fun w : ℝ => 2 * Real.pi * I * w) (by fun_prop)

/-- The transform of a derivative. -/
theorem ftL2_of_isPrim (h : IsPrim F f) (hF : MemLp F 2) (hf : MemLp f 2) :
    ftL2 f =ᵐ[volume] fun w => 2 * Real.pi * I * w * ftL2 F w := by
  refine ftL2_unique hf (locallyIntegrable_mul_ftL2 F) fun φ => ?_
  have h1 := integral_mul_ftL2 hF (mulX φ)
  have hL : ∀ ψ : 𝓢(ℝ, ℂ), MemLp (𝓕 (ψ : ℝ → ℂ)) 2 := fun ψ => by
    rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.memLp _ 2 two_ne_zero volume
  have hc : ∀ ψ : 𝓢(ℝ, ℂ), Continuous (𝓕 (ψ : ℝ → ℂ)) := fun ψ => by
    rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.continuous _
  have h2 : IsPrim (𝓕 (φ : ℝ → ℂ)) (fun w => -𝓕 (mulX φ : ℝ → ℂ) w) :=
    IsPrim.of_hasDerivAt (hasDerivAt_fourier_schwartz φ) (hc _).neg
  have i1 : Integrable fun x => f x * 𝓕 (φ : ℝ → ℂ) x := hf.integrable_mul (hL φ)
  have i2 : Integrable fun x => F x * -𝓕 (mulX φ : ℝ → ℂ) x := hF.integrable_mul (hL (mulX φ)).neg
  have h3 := (h.mul h2).integral_eq_zero (hF.integrable_mul (hL φ)) (i1.add i2)
  rw [integral_add i1 i2] at h3
  have h4 : ∫ x, φ x * (2 * Real.pi * I * x * ftL2 F x) = ∫ x, mulX φ x * ftL2 F x :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [mulX_apply]; ring)
  rw [h4]
  simp only [mul_neg, integral_neg] at h3
  have h5 : ∫ x, mulX φ x * ftL2 F x = ∫ x, F x * 𝓕 (mulX φ : ℝ → ℂ) x := by
    rw [h1]; exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have h6 : ∫ x, 𝓕 (φ : ℝ → ℂ) x * f x = ∫ x, f x * 𝓕 (φ : ℝ → ℂ) x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [h5, h6]
  linear_combination -h3

/-- The transform is symmetric. -/
theorem integral_ftL2_mul (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, ftL2 f x * g x = ∫ x, f x * ftL2 g x := by
  have hc : MemLp (fun x => conj (g x)) 2 := hg.star
  set A : ℝ → ℂ := fun x => ftL2 (fun x => conj (g x)) (-x) with hA
  have hA2 : MemLp A 2 := memLp_comp_neg (memLp_ftL2 _)
  have h1 : ftL2 A =ᵐ[volume] fun x => conj (g x) := by
    refine (ftL2_comp_neg (memLp_ftL2 _)).trans ?_
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (ftL2_ftL2 hc)
    filter_upwards [this] with x hx
    rw [hx, neg_neg]
  have h2 := Lp.inner_fourier_eq (E := ℝ) (F := ℂ) (hA2.toLp A) (hf.toLp f)
  rw [L2.inner_def, L2.inner_def, ← ftL2_eq hA2, ← ftL2_eq hf] at h2
  have h3 : ∫ x, inner ℂ (ftL2 A x) (ftL2 f x) = ∫ x, ftL2 f x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hx]; simp
  have h4 : ∫ x, inner ℂ (hA2.toLp A x) (hf.toLp f x) = ∫ x, f x * ftL2 g x := by
    refine integral_congr_ae ?_
    have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (ftL2_conj hg)
    filter_upwards [hA2.coeFn_toLp, hf.coeFn_toLp, h5] with x h6 h7 h8
    rw [h6, h7, hA]; simp [h8]
  rw [← h3, h2, h4]

end HalfLine
