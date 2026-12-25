module

public import HalfLine.Primitive

/-!
# Decay of one-sided Fourier integrals

For `g ∈ L¹(0,∞)` the function `∫_0^∞ g(t) e^{itz} dt` is bounded, continuous in the closed upper
half-plane, analytic inside, and tends to zero at infinity. As in the manuscript, the last fact is
proved for smooth `g` by integration by parts and extended to all `g` by approximation in `L¹`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set SchwartzMap
open scoped ENNReal

namespace HalfLine

/-- The one-sided Fourier integral `∫_0^∞ g(t) e^{itz} dt`. -/
def halfLap (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t in Ioi 0, g t * cexp (I * t * z)

variable {g h : ℝ → ℂ} {z : ℂ}

theorem norm_cexp_I_mul (t : ℝ) (z : ℂ) : ‖cexp (I * t * z)‖ = Real.exp (-t * z.im) := by
  rw [norm_exp]; simp

theorem norm_cexp_I_mul_le {t : ℝ} (ht : 0 < t) (hz : 0 ≤ z.im) : ‖cexp (I * t * z)‖ ≤ 1 := by
  rw [norm_cexp_I_mul, Real.exp_le_one_iff]; nlinarith

theorem integrableOn_halfLap (hg : IntegrableOn g (Ioi 0)) (hz : 0 ≤ z.im) :
    IntegrableOn (fun t : ℝ => g t * cexp (I * t * z)) (Ioi 0) := by
  refine Integrable.mono' hg.norm (hg.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun t : ℝ => cexp (I * t * z)).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_I_mul_le ht hz)

theorem norm_halfLap_le (hg : IntegrableOn g (Ioi 0)) (hz : 0 ≤ z.im) :
    ‖halfLap g z‖ ≤ ∫ t in Ioi 0, ‖g t‖ := by
  refine norm_integral_le_of_norm_le hg.norm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_I_mul_le ht hz)

theorem halfLap_sub (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0)) (hz : 0 ≤ z.im) :
    halfLap (fun t => g t - h t) z = halfLap g z - halfLap h z := by
  unfold halfLap
  rw [← integral_sub (integrableOn_halfLap hg hz) (integrableOn_halfLap hh hz)]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

theorem continuousOn_halfLap (hg : IntegrableOn g (Ioi 0)) :
    ContinuousOn (halfLap g) {z | 0 ≤ z.im} := by
  refine continuousOn_of_dominated (bound := fun t => ‖g t‖) (fun z hz => ?_) (fun z hz => ?_)
    hg.norm (Eventually.of_forall fun t => by fun_prop)
  · exact (integrableOn_halfLap hg hz).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_I_mul_le ht hz)

theorem differentiableOn_halfLap (hg : IntegrableOn g (Ioi 0)) :
    DifferentiableOn ℂ (halfLap g) {z | 0 < z.im} := by
  intro z hz
  replace hz : 0 < z.im := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hs : {w : ℂ | z.im / 2 < w.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_im).mem_nhds (by simpa using by linarith)
  have hm : ∀ w : ℂ, AEStronglyMeasurable (fun t : ℝ => g t * cexp (I * t * w))
      (volume.restrict (Ioi 0)) := fun w => hg.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun t : ℝ => cexp (I * t * w)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hm)
    (integrableOn_halfLap hg hz.le) (F' := fun w t => g t * (cexp (I * t * w) * (I * t)))
    (bound := fun t => ‖g t‖ * (2 / z.im)) ?_ ?_ (hg.norm.mul_const _) ?_).2.differentiableAt
  · exact hg.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ => cexp (I * t * z) * (I * t)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw => ?_
    replace ht : 0 < t := ht
    replace hw : z.im / 2 < w.im := hw
    rw [norm_mul, norm_mul, norm_cexp_I_mul, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg ht.le]
    gcongr
    have h1 : t * (z.im / 2) + 1 ≤ Real.exp (t * (z.im / 2)) := Real.add_one_le_exp _
    have h2 : Real.exp (-t * w.im) ≤ Real.exp (-(t * (z.im / 2))) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-t * w.im) * t ≤ Real.exp (-(t * (z.im / 2))) * t := by gcongr
      _ = Real.exp (-(t * (z.im / 2))) * (t * (z.im / 2)) * (2 / z.im) := by field_simp
      _ ≤ Real.exp (-(t * (z.im / 2))) * Real.exp (t * (z.im / 2)) * (2 / z.im) := by
        gcongr; linarith
      _ = 2 / z.im := by rw [← Real.exp_add]; simp
  · refine Eventually.of_forall fun t w _ => ?_
    have : HasDerivAt (fun w : ℂ => I * t * w) (I * t) w := by
      simpa using (hasDerivAt_id w).const_mul (I * (t : ℂ))
    exact this.cexp.const_mul _

/-- Integration by parts for Schwartz functions. -/
theorem norm_mul_halfLap_le (φ : 𝓢(ℝ, ℂ)) (hz : 0 ≤ z.im) :
    ‖z‖ * ‖halfLap φ z‖ ≤ ‖φ 0‖ + ∫ t in Ioi 0, ‖deriv φ t‖ := by
  have hi : ∀ ψ : 𝓢(ℝ, ℂ), IntegrableOn ψ (Ioi 0) := fun ψ => ψ.integrable.integrableOn
  have hd : deriv φ = SchwartzMap.derivCLM ℂ ℂ φ := by ext; simp
  have hi' : IntegrableOn (deriv φ) (Ioi 0) := by rw [hd]; exact hi _
  have h1 := integral_Ioi_mul_deriv_eq_deriv_mul (u := φ) (u' := deriv φ) (a := 0) (a' := φ 0)
    (b' := 0) (v := fun t : ℝ => cexp (I * t * z)) (v' := fun t => cexp (I * t * z) * (I * z))
    (fun t _ => φ.differentiableAt.hasDerivAt) (fun t _ => ?_) ?_ (integrableOn_halfLap hi' hz)
    ?_ ?_
  · have h2 : I * z * halfLap φ z = -φ 0 - halfLap (deriv φ) z := by
      unfold halfLap
      rw [← integral_const_mul]
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    calc ‖z‖ * ‖halfLap φ z‖ = ‖I * z * halfLap φ z‖ := by simp
      _ ≤ ‖-φ 0‖ + ‖halfLap (deriv φ) z‖ := by rw [h2]; exact norm_sub_le _ _
      _ ≤ _ := by rw [norm_neg]; gcongr; exact norm_halfLap_le hi' hz
  · have : HasDerivAt (fun t : ℝ => I * t * z) (I * z) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul I).mul_const z
    exact this.cexp
  · exact ((integrableOn_halfLap (hi φ) hz).mul_const (I * z)).congr
      (Eventually.of_forall fun t => by simp [mul_assoc])
  · have : Continuous fun t : ℝ => φ t * cexp (I * t * z) := by fun_prop
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h2
    exact h2
  · have h0 := (φ.tendsto_cocompact).mono_left atTop_le_cocompact
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h0)
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cexp_I_mul_le ht hz)

/-- `∫_0^∞ g(t) e^{itz} dt → 0` as `|z| → ∞` in the closed upper half-plane. -/
theorem tendsto_halfLap (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (halfLap g) (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg0 : Integrable ((Ioi 0).indicator g) := (integrable_indicator_iff measurableSet_Ioi).2 hg
  have hg1 : MemLp ((Ioi 0).indicator g) 1 := memLp_one_iff_integrable.2 hg0
  obtain ⟨φ, hφ⟩ := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 1)
    ENNReal.one_ne_top).exists_dist_lt (hg1.toLp _) (half_pos hε)
  have hφi : IntegrableOn φ (Ioi 0) := φ.integrable.integrableOn
  have h1 : ∫ t in Ioi 0, ‖g t - φ t‖ < ε / 2 := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm] at hφ
    refine lt_of_le_of_lt ?_ hφ
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_mono_ae ((integrable_indicator_iff measurableSet_Ioi).2 (hg.sub hφi).norm)
      (L1.integrable_coeFn _).norm ?_
    filter_upwards [Lp.coeFn_sub (hg1.toLp _) (SchwartzMap.toLpCLM ℝ ℂ 1 volume φ),
      hg1.coeFn_toLp, φ.coeFn_toLp one_ne_zero volume] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2]
    by_cases ht : t ∈ Ioi 0
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      simp only [toLpCLM_apply]; rw [h3]
    · rw [indicator_of_notMem ht]; positivity
  set M := ‖φ 0‖ + ∫ t in Ioi 0, ‖deriv φ t‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have h2 : ∀ᶠ z in cocompact ℂ, 2 * M / ε + 1 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [mem_inf_of_left h2, mem_inf_of_right (mem_principal_self _)] with z hz hz'
  replace hz' : 0 ≤ z.im := hz'
  have h3 : ‖halfLap φ z‖ < ε / 2 := by
    have h4 := norm_mul_halfLap_le φ hz'
    have h5 : 0 < 2 * M / ε + 1 := by positivity
    have h6 : (2 * M / ε + 1) * ‖halfLap φ z‖ ≤ M :=
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans h4
    by_contra h7
    have h8 := (mul_le_mul_of_nonneg_left (not_lt.1 h7) h5.le).trans h6
    have h9 : (2 * M / ε + 1) * (ε / 2) = M + ε / 2 := by field_simp
    linarith
  have h4 := norm_halfLap_le (hg.sub hφi) hz'
  have h5 := halfLap_sub hg hφi hz'
  rw [dist_zero_right]
  calc ‖halfLap g z‖ = ‖halfLap (fun t => g t - φ t) z + halfLap φ z‖ := by rw [h5]; congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ < ε := by
      have : ‖halfLap (fun t => g t - φ t) z‖ < ε / 2 := h4.trans_lt h1
      linarith

end HalfLine
