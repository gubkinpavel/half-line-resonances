module

public import HalfLine.PaleyWiener
public import HalfLine.HalfPlane
public import HalfLine.ContourShift

/-!
# The Paley–Wiener criterion

An entire function which is square integrable on the real line and satisfies (2.2) belongs to
`PW([a,b])`. The Fourier transform of `G|_ℝ` is shown to vanish outside `[a,b]` by moving the contour
for the regularized functions `G(z) (i/(δz+i))^{N+2}` and letting `δ → 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped ENNReal

namespace HalfLine

variable {G : ℂ → ℂ} {a b : ℝ}

/-- Two entire functions that agree on the real line are equal. -/
theorem entire_eq_of_eq_on_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) ?_
  have h1 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using this
    · have : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      exact ofReal_ne_zero.2 this
  exact h1.frequently (Eventually.of_forall fun n => h _).frequently

/-- If regularizations of `f ∈ L²` have Fourier transforms vanishing on `S`, so does `f`. -/
theorem ftL2_ae_zero_of_approx {f : ℝ → ℂ} (hf : MemLp f 2) {m : ℝ → ℝ → ℂ} {S : Set ℝ}
    (hS : MeasurableSet S) (hc : ∀ δ, 0 < δ → Continuous (m δ))
    (h1 : ∀ δ, 0 < δ → ∀ x, ‖m δ x‖ ≤ 1) (hm : ∀ x, Tendsto (fun δ => m δ x) (𝓝[>] 0) (𝓝 1))
    (hi : ∀ δ, 0 < δ → Integrable fun x => m δ x * f x)
    (h0 : ∀ δ, 0 < δ → ∀ w ∈ S, 𝓕 (fun x => m δ x * f x) w = 0) :
    ∀ᵐ w, w ∈ S → ftL2 f w = 0 := by
  have hmf : ∀ δ, 0 < δ → MemLp (fun x => m δ x * f x) 2 := fun δ hδ =>
    hf.of_le ((hc δ hδ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h1 δ hδ x))
  have hsq : ∀ {f : ℝ → ℂ}, MemLp f 2 → Integrable fun x => ‖f x‖ ^ 2 := fun hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hle : ∀ δ, 0 < δ → ∫ w in S, ‖ftL2 f w‖ ^ 2 ≤ ∫ x, ‖f x - m δ x * f x‖ ^ 2 := by
    intro δ hδ
    have h2 : MemLp (fun x => f x - m δ x * f x) 2 := hf.sub (hmf δ hδ)
    rw [← integral_norm_sq_ftL2 h2]
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral (hsq (memLp_ftL2 _))
      (Eventually.of_forall fun x => by positivity) (s := S))
    refine setIntegral_congr_ae hS ?_
    filter_upwards [ftL2_sub hf (hmf δ hδ), ftL2_ae_eq (hmf δ hδ) (hi δ hδ)] with w h3 h4 hw
    rw [h3, h4, h0 δ hδ w hw, sub_zero]
  have hlim : Tendsto (fun δ => ∫ x, ‖f x - m δ x * f x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2) ?_ ?_
      ((hsq hf).const_mul 4) (Eventually.of_forall fun x => ?_)
    · exact eventually_nhdsWithin_of_forall fun δ hδ =>
        ((hf.sub (hmf δ hδ)).aestronglyMeasurable.norm.pow 2)
    · refine eventually_nhdsWithin_of_forall fun δ hδ => Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ‖f x - m δ x * f x‖ ≤ 2 * ‖f x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        nlinarith [h1 δ hδ x, norm_nonneg (f x)]
      calc ‖f x - m δ x * f x‖ ^ 2 ≤ (2 * ‖f x‖) ^ 2 := by gcongr
        _ = _ := by ring
    · have h3 := ((((hm x).mul_const (f x)).const_sub (f x)).norm).pow 2
      simpa using h3
  rw [integral_zero] at hlim
  have h5 : ∫ w in S, ‖ftL2 f w‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hle δ hδ)
  have h6 : ∫ w in S, ‖ftL2 f w‖ ^ 2 = 0 := le_antisymm h5 (by positivity)
  have h7 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (hsq (memLp_ftL2 f)).integrableOn).1 h6
  filter_upwards [(ae_restrict_iff' hS).1 h7] with w hw hwS
  simpa using hw hwS

/-- The regularized function in the closed upper half-plane. -/
theorem norm_reg_mul_le {C : ℝ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.im)
    {s : ℝ} (hs : s ≤ a) (hb : ‖G z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (-a * z.im)) :
    ‖regFac δ z ^ (N + 2) * G z * cexp (-I * s * z)‖ ≤
      C * (1 + 1 / δ) ^ (N + 2) / (1 + z.re ^ 2 + (z.im - 0) ^ 2) := by
  have hC : 0 ≤ C := by
    have h1 : 0 < (1 + ‖z‖) ^ N * Real.exp (-a * z.im) := by positivity
    have h2 := (norm_nonneg _).trans hb
    rw [mul_assoc] at h2
    exact nonneg_of_mul_nonneg_left h2 h1
  have h1 : ‖cexp (-I * s * z)‖ = Real.exp (s * z.im) := by rw [norm_exp]; simp
  have h2 : Real.exp (-a * z.im) * Real.exp (s * z.im) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith
  have h3 : ((1 + ‖z‖) * ‖regFac δ z‖) ^ (N + 2) ≤ (1 + 1 / δ) ^ (N + 2) := by
    gcongr; exact mul_norm_regFac_le hδ hz
  have h4 : 1 + z.re ^ 2 + (z.im - 0) ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    nlinarith [norm_nonneg z]
  rw [le_div_iff₀ (by positivity), norm_mul, norm_mul, h1, norm_pow]
  calc ‖regFac δ z‖ ^ (N + 2) * ‖G z‖ * Real.exp (s * z.im) * (1 + z.re ^ 2 + (z.im - 0) ^ 2)
      ≤ ‖regFac δ z‖ ^ (N + 2) * (C * (1 + ‖z‖) ^ N * Real.exp (-a * z.im)) *
          Real.exp (s * z.im) * (1 + ‖z‖) ^ 2 := by gcongr
    _ = C * ((1 + ‖z‖) * ‖regFac δ z‖) ^ (N + 2) *
          (Real.exp (-a * z.im) * Real.exp (s * z.im)) := by rw [mul_pow]; ring
    _ ≤ C * (1 + 1 / δ) ^ (N + 2) * 1 := by gcongr
    _ = _ := mul_one _

/-- The transform of `G|_ℝ` vanishes to the left of `a`. -/
theorem ftL2_ae_zero_of_growth (hG : Differentiable ℂ G) (h2 : MemLp (fun x : ℝ => G x) 2)
    {C : ℝ} {N : ℕ}
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (-a * z.im)) :
    ∀ᵐ w, w ∈ Iic ((2 * Real.pi)⁻¹ * a) → ftL2 (fun x : ℝ => G x) w = 0 := by
  have hc : ∀ δ, 0 < δ → ∀ s : ℂ,
      ContinuousOn (fun z => regFac δ z ^ (N + 2) * G z * cexp (-I * s * z)) {k | 0 ≤ k.im} :=
    fun δ hδ s z hz => ((((differentiableAt_regFac hδ.le hz).pow _).mul (hG z)).mul
      (by fun_prop)).continuousAt.continuousWithinAt
  refine ftL2_ae_zero_of_approx h2 (m := fun δ x => regFac δ x ^ (N + 2)) measurableSet_Iic
    (fun δ hδ => (continuous_regFac_real hδ.le).pow _)
    (fun δ hδ x => ?_) (fun x => ?_) (fun δ hδ => ?_) (fun δ hδ w hw => ?_)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_regFac_le_one hδ.le (by simp))
  · simpa using (tendsto_regFac (x : ℂ)).pow (N + 2)
  · have h3 := integrable_line (Y := 0) (F := fun z => regFac δ z ^ (N + 2) * G z)
      (C := C * (1 + 1 / δ) ^ (N + 2)) ?_ fun u => ?_
    · simpa only [ln_zero] using h3
    · simp only [ln_zero]
      exact ((continuous_regFac_real hδ.le).pow _).mul (hG.continuous.comp continuous_ofReal)
    · have := norm_reg_mul_le (G := G) (a := a) (s := 0 ⊓ a) (z := ln 0 u) hδ (by simp)
        inf_le_right (hb _ (by simp))
      simp only [norm_mul _ (cexp _), norm_exp] at this
      simpa [ln_zero] using this
  · have h3 := integral_line_eq_zero (Y := 0) (C := C * (1 + 1 / δ) ^ (N + 2))
      (hc δ hδ ((2 * Real.pi * w : ℝ) : ℂ)) (fun z hz =>
        ((((differentiableAt_regFac hδ.le (le_of_lt hz)).pow _).mul (hG z)).mul
          (by fun_prop)).differentiableWithinAt) (fun z hz => norm_reg_mul_le hδ hz ?_ (hb z hz))
    · simp only [ln_zero] at h3
      rw [Real.fourier_real_eq_integral_exp_smul, ← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      rw [mul_comm]; congr 2; push_cast; ring
    · have hw' : w ≤ (2 * Real.pi)⁻¹ * a := hw
      rwa [← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hw'

/-- The Paley–Wiener criterion (2.2). -/
theorem isPaleyWiener_of_growth (hab : a ≤ b) (hG : Differentiable ℂ G)
    (h2 : MemLp (fun x : ℝ => G x) 2) {C : ℝ} {N : ℕ}
    (hb : ∀ z : ℂ, ‖G z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (max (-a * z.im) (-b * z.im))) :
    IsPaleyWiener G a b := by
  have hp : 0 < 2 * Real.pi := by positivity
  set γ := ftL2 fun x : ℝ => G x with hγ
  have hl := ftL2_ae_zero_of_growth (a := a) hG h2 fun z hz => by
    have := hb z
    rwa [max_eq_left (by nlinarith)] at this
  have hr' := ftL2_ae_zero_of_growth (G := fun z => G (-z)) (a := -b) (C := C) (N := N)
    (hG.comp differentiable_neg) (by simpa using memLp_comp_neg h2) fun z hz => by
      have := hb (-z)
      rw [norm_neg, neg_im, max_eq_right (by nlinarith)] at this
      convert! this using 3
      ring
  have hr : ∀ᵐ w, (2 * Real.pi)⁻¹ * b ≤ w → γ w = 0 := by
    have h3 := ftL2_comp_neg h2
    have h4 : ∀ᵐ w, w ≤ (2 * Real.pi)⁻¹ * -b → γ (-w) = 0 := by
      filter_upwards [hr', h3] with w h5 h6 hw
      rw [← h5 hw]; simpa using h6.symm
    have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h4
    filter_upwards [h5] with w h6 hw
    simpa using h6 (by linarith)
  have h0 : ∀ᵐ w, w ∉ Icc ((2 * Real.pi)⁻¹ * a) ((2 * Real.pi)⁻¹ * b) → γ w = 0 := by
    filter_upwards [hl, hr] with w h3 h4 hw
    by_cases h5 : w ≤ (2 * Real.pi)⁻¹ * a
    · exact h3 h5
    · exact h4 (not_lt.1 fun h6 => hw ⟨(not_le.1 h5).le, h6.le⟩)
  have hγ2 : MemLp γ 2 := memLp_ftL2 _
  have hγ1 : Integrable γ := by
    refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).2
      ((hγ2.restrict (Icc ((2 * Real.pi)⁻¹ * a) ((2 * Real.pi)⁻¹ * b))).integrable one_le_two)) ?_
    filter_upwards [h0] with w hw
    by_cases h : w ∈ Icc ((2 * Real.pi)⁻¹ * a) ((2 * Real.pi)⁻¹ * b)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hw h]
  -- the density
  set g : ℝ → ℂ := fun t => (2 * Real.pi : ℂ)⁻¹ * γ ((2 * Real.pi)⁻¹ * t) with hg
  have hg2 : MemLp g 2 := (memLp_comp_mul_left hγ2 (inv_ne_zero hp.ne')).const_mul _
  have hg0 : (Icc a b).indicator g =ᵐ[volume] g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
      (inv_ne_zero hp.ne')).ae h0] with t ht
    by_cases h : t ∈ Icc a b
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hg]
      simp only [smul_eq_mul] at ht ⊢
      rw [ht fun h' => h ⟨?_, ?_⟩, mul_zero]
      · exact le_of_mul_le_mul_left h'.1 (inv_pos.2 hp)
      · exact le_of_mul_le_mul_left h'.2 (inv_pos.2 hp)
  have key : ∀ x : ℝ, ∫ t in a..b, g t * cexp (I * t * x) = 𝓕⁻ γ x := by
    intro x
    rw [pw_eq_integral hab, Real.fourierInv_eq']
    have h3 := Measure.integral_comp_mul_left
      (fun s : ℝ => cexp (((2 * Real.pi * (s * x) : ℝ) : ℂ) * I) * γ s) (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos hp, real_smul] at h3
    have h4 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h5 : ∫ t, (Icc a b).indicator g t * cexp (I * t * x) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (((2 * Real.pi * ((2 * Real.pi)⁻¹ * t * x) : ℝ) : ℂ) * I) *
          γ ((2 * Real.pi)⁻¹ * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hg0] with t ht
      rw [ht, hg]
      have h6 : (2 * Real.pi * ((2 * Real.pi)⁻¹ * t * x) : ℝ) = t * x := by field_simp
      rw [h6]; push_cast
      rw [show I * (t : ℂ) * x = t * x * I by ring]; ring
    rw [h5, h3]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp [mul_comm]
  have hP : Differentiable ℂ fun z : ℂ => ∫ t in a..b, g t * cexp (I * t * z) := fun z =>
    (hasDerivAt_pw hab ((hg2.restrict _).integrable one_le_two) z).differentiableAt
  have hae : (fun x : ℝ => G x) =ᵐ[volume] fun x : ℝ => ∫ t in a..b, g t * cexp (I * t * x) := by
    simp only [key]; exact ae_eq_fourierInv h2 hγ1
  have heq := (Continuous.ae_eq_iff_eq volume (hG.continuous.comp continuous_ofReal)
    (hP.continuous.comp continuous_ofReal)).1 hae
  exact ⟨g, hg2.restrict _, congrFun (entire_eq_of_eq_on_real hG hP (congrFun heq))⟩

end HalfLine
