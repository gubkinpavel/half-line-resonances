module

public import HalfLine.Defs
public import HalfLine.Plancherel
public import HalfLine.LaplaceDecay

/-!
# The spaces `PW([a,b])`

Elementary properties of the functions `G(z) = ∫_a^b g(t) e^{itz} dt`, `g ∈ L²(a,b)`: they are
entire, have the expected growth, belong to `L²(ℝ)` with Plancherel's identity, and tend to zero in
the closed upper half-plane if `a ≥ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped ENNReal

namespace HalfLine

variable {G : ℂ → ℂ} {g : ℝ → ℂ} {a b : ℝ}

theorem pw_eq_integral (hab : a ≤ b) (g : ℝ → ℂ) (z : ℂ) :
    ∫ t in a..b, g t * cexp (I * t * z) =
      ∫ t, (Icc a b).indicator g t * cexp (I * t * z) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  by_cases ht : t ∈ Icc a b <;> simp [ht]

theorem memLp_indicator_pw (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    MemLp ((Icc a b).indicator g) 2 := by
  rwa [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]

theorem integrableOn_pw (hg : MemLp g 2 (volume.restrict (Icc a b))) : IntegrableOn g (Icc a b) :=
  hg.integrable one_le_two

theorem integrable_indicator_pw (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    Integrable ((Icc a b).indicator g) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_pw hg)

/-- The Fourier integral of this file in terms of the transform of Mathlib. -/
theorem integral_mul_cexp_eq_fourier (f : ℝ → ℂ) (x : ℝ) :
    ∫ t, f t * cexp (I * t * x) = 𝓕 f (-(2 * Real.pi)⁻¹ * x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp

theorem integral_norm_sq_eq_toReal {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2).toReal ^ 2 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_two, ← Real.rpow_mul h0]
  norm_num

theorem integral_norm_sq_ftL2 {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖ftL2 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_toReal hf, integral_norm_sq_eq_toReal (memLp_ftL2 f), eLpNorm_ftL2 hf]

/-- Plancherel. -/
theorem integral_norm_sq_paleyWiener {g : ℝ → ℂ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Set.Icc a b))) :
    ∫ x : ℝ, ‖∫ t in a..b, g t * cexp (I * t * x)‖ ^ 2 =
      2 * Real.pi * ∫ t in a..b, ‖g t‖ ^ 2 := by
  have h2 := memLp_indicator_pw hg
  have h1 := integrable_indicator_pw hg
  simp only [pw_eq_integral hab, integral_mul_cexp_eq_fourier]
  rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 ((Icc a b).indicator g) x‖ ^ 2)]
  have e : ∫ x, ‖𝓕 ((Icc a b).indicator g) x‖ ^ 2 = ∫ x, ‖ftL2 ((Icc a b).indicator g) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ftL2_ae_eq h2 h1] with x hx
    rw [hx]
  rw [e, integral_norm_sq_ftL2 h2, smul_eq_mul]
  have hp := Real.pi_pos
  congr 1
  · rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    by_cases ht : t ∈ Icc a b <;> simp [ht]

theorem norm_cexp_le_of_mem {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) :
    ‖cexp (I * t * z)‖ ≤ Real.exp (max (-a * z.im) (-b * z.im)) := by
  rw [norm_cexp_I_mul, Real.exp_le_exp, le_max_iff]
  rcases le_total 0 z.im with h | h
  · left; nlinarith [ht.1]
  · right; nlinarith [ht.2]

theorem norm_pw_le (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) (z : ℂ) :
    ‖∫ t in a..b, g t * cexp (I * t * z)‖ ≤
      (∫ t in Icc a b, ‖g t‖) * Real.exp (max (-a * z.im) (-b * z.im)) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
  rw [norm_mul]
  gcongr
  exact norm_cexp_le_of_mem ht z

theorem IsPaleyWiener.norm_le (h : IsPaleyWiener G a b) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (max (-a * z.im) (-b * z.im)) := by
  obtain ⟨g, hg, hG⟩ := h
  refine ⟨∫ t in Icc a b, ‖g t‖, by positivity, fun z => ?_⟩
  rw [hG]
  exact norm_pw_le hab (integrableOn_pw hg) z

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_pw (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) (z : ℂ) :
    HasDerivAt (fun z => ∫ t in a..b, g t * cexp (I * t * z))
      (∫ t in a..b, I * t * g t * cexp (I * t * z)) z := by
  have e : ∀ f : ℝ → ℂ, ∫ t in a..b, f t = ∫ t in Icc a b, f t := fun f => by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  simp only [e]
  have hm : ∀ w : ℂ, AEStronglyMeasurable (fun t : ℝ => g t * cexp (I * t * w))
      (volume.restrict (Icc a b)) := fun w => hg.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun t : ℝ => cexp (I * t * w)).aestronglyMeasurable
  set A := max |a| |b|
  set E := Real.exp (A * (|z.im| + 1))
  have hE : ∀ t ∈ Icc a b, ∀ w ∈ Metric.ball z 1, ‖cexp (I * t * w)‖ ≤ E := by
    intro t ht w hw
    rw [norm_cexp_I_mul, Real.exp_le_exp]
    have h1 : |t| ≤ A := abs_le_max_abs_abs ht.1 ht.2
    have h2 : |w.im| ≤ |z.im| + 1 := by
      have h3 : |(w - z).im| ≤ 1 := (abs_im_le_norm _).trans (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hw).le)
      rw [sub_im] at h3
      have := abs_add_le z.im (w.im - z.im)
      rw [add_sub_cancel] at this; linarith
    calc -t * w.im ≤ |-t * w.im| := le_abs_self _
      _ = |t| * |w.im| := by rw [abs_mul, abs_neg]
      _ ≤ _ := by gcongr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall hm) ?_ (F' := fun w t => I * t * g t * cexp (I * t * w))
    (bound := fun t => A * ‖g t‖ * E) ?_ ?_ ((hg.norm.const_mul _).mul_const _) ?_).2
  · refine (hg.norm.mul_const E).mono' (hm z) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [norm_mul]
    gcongr
    exact hE t ht z (Metric.mem_ball_self one_pos)
  · refine ((by fun_prop : Continuous fun t : ℝ => I * (t : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ => cexp (I * t * z)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht w hw => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real]
    gcongr
    · exact abs_le_max_abs_abs ht.1 ht.2
    · exact hE t ht w hw
  · refine Eventually.of_forall fun t w _ => ?_
    have : HasDerivAt (fun w : ℂ => I * t * w) (I * t) w := by
      simpa using (hasDerivAt_id w).const_mul (I * (t : ℂ))
    convert! this.cexp.const_mul (g t) using 1; ring

theorem IsPaleyWiener.differentiable (h : IsPaleyWiener G a b) (hab : a ≤ b) :
    Differentiable ℂ G := by
  obtain ⟨g, hg, hG⟩ := h
  rw [show G = _ from funext hG]
  exact fun z => (hasDerivAt_pw hab (integrableOn_pw hg) z).differentiableAt

theorem IsPaleyWiener.deriv (h : IsPaleyWiener G a b) (hab : a ≤ b) :
    IsPaleyWiener (_root_.deriv G) a b := by
  obtain ⟨g, hg, hG⟩ := h
  refine ⟨fun t => I * t * g t, ?_, fun z => ?_⟩
  · refine MemLp.of_le_mul (c := max |a| |b|) hg
      ((by fun_prop : Continuous fun t : ℝ => I * (t : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    gcongr
    exact abs_le_max_abs_abs ht.1 ht.2
  · rw [show G = _ from funext hG]
    exact (hasDerivAt_pw hab (integrableOn_pw hg) z).deriv

theorem memLp_comp_mul_left {f : ℝ → ℂ} (hf : MemLp f 2) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x => f (c * x)) 2 := by
  have h2 : MemLp f 2 (Measure.map (fun x => c * x) volume) := by
    rw [Real.map_volume_mul_left hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h2.comp_of_map (measurable_const_mul _).aemeasurable

theorem IsPaleyWiener.memLp (h : IsPaleyWiener G a b) (hab : a ≤ b) :
    MemLp (fun x : ℝ => G x) 2 := by
  obtain ⟨g, hg, hG⟩ := h
  have h1 : MemLp (𝓕 ((Icc a b).indicator g)) 2 :=
    (memLp_congr_ae (ftL2_ae_eq (memLp_indicator_pw hg) (integrable_indicator_pw hg))).1
      (memLp_ftL2 _)
  have hp : -(2 * Real.pi)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [hG, pw_eq_integral hab, integral_mul_cexp_eq_fourier]
  exact memLp_comp_mul_left h1 hp

theorem IsPaleyWiener.tendsto_zero (h : IsPaleyWiener G a b) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto G (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 0) := by
  obtain ⟨g, hg, hG⟩ := h
  have e : G = halfLap ((Ioc a b).indicator g) := by
    funext z
    rw [hG, halfLap, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc a b
    · have : t ∈ Ioi 0 := ha.trans_lt ht.1
      simp [ht, indicator_of_mem this]
    · rw [indicator_of_notMem ht]
      by_cases ht' : t ∈ Ioi 0
      · rw [indicator_of_mem ht', indicator_of_notMem ht, zero_mul]
      · rw [indicator_of_notMem ht']
  rw [e]
  refine tendsto_halfLap (Integrable.integrableOn ?_)
  exact (integrable_indicator_iff measurableSet_Ioc).2
    ((integrableOn_pw hg).mono_set Ioc_subset_Icc_self)

theorem IsPaleyWiener.mono (h : IsPaleyWiener G a b) {a' b' : ℝ} (ha : a' ≤ a) (hab : a ≤ b)
    (hb : b ≤ b') : IsPaleyWiener G a' b' := by
  obtain ⟨g, hg, hG⟩ := h
  refine ⟨(Icc a b).indicator g, (memLp_indicator_pw hg).restrict _, fun z => ?_⟩
  rw [hG, pw_eq_integral hab, pw_eq_integral (ha.trans (hab.trans hb)), indicator_indicator,
    inter_eq_right.2 (Icc_subset_Icc ha hb)]

theorem IsPaleyWiener.mul_exp (h : IsPaleyWiener G a b) (c : ℝ) :
    IsPaleyWiener (fun z => cexp (I * c * z) * G z) (a + c) (b + c) := by
  obtain ⟨g, hg, hG⟩ := h
  refine ⟨fun t => g (t - c), ?_, fun z => ?_⟩
  · have h1 := (measurePreserving_sub_right volume c).restrict_preimage
      (s := Icc a b) measurableSet_Icc
    rw [preimage_sub_const_Icc] at h1
    exact hg.comp_measurePreserving h1
  · have h1 := intervalIntegral.integral_comp_sub_right
      (fun t => g t * cexp (I * ((t : ℝ) + c : ℂ) * z)) c (a := a + c) (b := b + c)
    simp only [add_sub_cancel_right] at h1
    simp only [hG]
    rw [← intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; ring_nf
    · refine intervalIntegral.integral_congr fun t _ => ?_
      simp

end HalfLine
