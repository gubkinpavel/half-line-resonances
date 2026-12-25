module

public import HalfLine.WeightPsi

/-!
# Zeros forced by the weight

Near a point `μ` of `V` of multiplicity `k` one has `e^{-Ψ} ≍ |z-μ|^{-2k}`. Therefore an analytic
function `G` with `∫ |G|² e^{-Ψ} < ∞` near `μ` vanishes at `μ` to order at least `k`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric
open scoped ENNReal

namespace HalfLine

namespace Hormander

theorem lintegral_inv_eq_top {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioo 0 r, ENNReal.ofReal x⁻¹ = ⊤ := by
  by_contra h
  have h1 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 r) := by
    refine ⟨(measurable_inv.aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (.of_forall fun x hx => (inv_pos.2 hx.1).le))]
    exact lt_top_iff_ne_top.2 h
  have h2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]; exact h1
  rw [intervalIntegrable_inv_iff] at h2
  rcases h2 with h2 | h2
  · exact hr.ne h2
  · exact h2 left_mem_uIcc

/-- `|z|^{-2}` is not integrable near the origin. -/
theorem lintegral_ball_inv_sq (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball c r, ENNReal.ofReal (‖z - c‖ ^ 2)⁻¹ = ⊤ := by
  have e1 : ∫⁻ z in ball c r, ENNReal.ofReal (‖z - c‖ ^ 2)⁻¹ =
      ∫⁻ w, (ball (0 : ℂ) r).indicator (fun w => ENNReal.ofReal (‖w‖ ^ 2)⁻¹) w := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self (μ := volume) _ c]
    refine lintegral_congr fun w => ?_
    simp [indicator]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have h2 : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      ENNReal.ofReal p.1 • (ball (0 : ℂ) r).indicator (fun w => ENNReal.ofReal (‖w‖ ^ 2)⁻¹)
        (Complex.polarCoord.symm p) = (Iio r).indicator (fun x => ENNReal.ofReal x⁻¹) p.1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 < r
    · rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h), hn,
        indicator_of_mem (show p.1 ∈ Iio r from h), smul_eq_mul, ← ENNReal.ofReal_mul hp1.le]
      congr 1; field_simp
    · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h),
        indicator_of_notMem (show p.1 ∉ Iio r from h), smul_zero]
  rw [Measure.prod_restrict, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h2,
    ← Measure.prod_restrict]
  have hm : Measurable ((Iio r).indicator fun x : ℝ => ENNReal.ofReal x⁻¹) :=
    (measurable_inv.ennreal_ofReal).indicator measurableSet_Iio
  have hm' : AEMeasurable (fun p : ℝ × ℝ => (Iio r).indicator (fun x : ℝ => ENNReal.ofReal x⁻¹) p.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    (hm.comp measurable_fst).aemeasurable
  rw [lintegral_prod _ hm']
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    lintegral_inv_eq_top hr, ENNReal.top_mul]
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  linarith [Real.pi_pos]

/-- If `|G|²/|b|²` is integrable near `μ`, then the order of the zero of `G` is at least the order
of the zero of `b`. -/
theorem order_le_of_lintegral {G b : ℂ → ℂ} {μ : ℂ} (hG : AnalyticAt ℂ G μ) (hb : AnalyticAt ℂ b μ)
    {k : ℕ} (hk : analyticOrderAt b μ = k) {r : ℝ} (hr : 0 < r)
    (h : ∫⁻ z in ball μ r, ENNReal.ofReal (‖G z‖ ^ 2 * (‖b z‖ ^ 2)⁻¹) ≠ ⊤) :
    (k : ℕ∞) ≤ analyticOrderAt G μ := by
  by_contra! hlt
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hj, Nat.cast_lt] at hlt
  obtain ⟨g, hg, hg0, hge⟩ := (hG.analyticOrderAt_eq_natCast).1 hj.symm
  obtain ⟨e, he, he0, hee⟩ := (hb.analyticOrderAt_eq_natCast).1 hk
  have h1 : ∀ᶠ z in 𝓝 μ, ‖g μ‖ / 2 < ‖g z‖ :=
    hg.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hg0)))
  have h2 : ∀ᶠ z in 𝓝 μ, ‖e z‖ < ‖e μ‖ + 1 :=
    he.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ z in 𝓝 μ, ‖e μ‖ / 2 < ‖e z‖ :=
    he.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 he0)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hge.and hee).and ((h1.and h2).and h3))
  set c := (‖g μ‖ / 2) ^ 2 * ((‖e μ‖ + 1) ^ 2)⁻¹
  have hc : 0 < c := by have := norm_pos_iff.2 hg0; positivity
  set s := min (min ρ r) 1
  have hs : 0 < s := by positivity
  have hle : ∀ z ∈ ball μ s, ENNReal.ofReal c * ENNReal.ofReal (‖z - μ‖ ^ 2)⁻¹ ≤
      ENNReal.ofReal (‖G z‖ ^ 2 * (‖b z‖ ^ 2)⁻¹) := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have hz1 : ‖z - μ‖ < 1 := hz.trans_le (min_le_right _ _)
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hball z (by
      rw [mem_ball_iff_norm]; exact hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hzμ : z = μ
    · simp [hzμ]; positivity
    have hd : 0 < ‖z - μ‖ := norm_pos_iff.2 (sub_ne_zero.2 hzμ)
    have he1 : 0 < ‖e z‖ := lt_of_le_of_lt (by positivity) a5
    rw [a1, a2]
    simp only [smul_eq_mul, norm_mul, norm_pow, mul_pow]
    have h5 : ((‖z - μ‖ ^ j) ^ 2) * (‖z - μ‖ ^ 2) * (((‖z - μ‖ ^ k) ^ 2))⁻¹ ≥ 1 := by
      rw [ge_iff_le, ← div_eq_mul_inv, one_le_div (by positivity), ← mul_pow, ← pow_succ]
      gcongr ?_ ^ 2
      exact pow_le_pow_of_le_one hd.le hz1.le hlt
    have h6 : c ≤ ‖g z‖ ^ 2 * (‖e z‖ ^ 2)⁻¹ := by
      simp only [c]; gcongr
    calc c * (‖z - μ‖ ^ 2)⁻¹ ≤ (‖g z‖ ^ 2 * (‖e z‖ ^ 2)⁻¹) * ((‖z - μ‖ ^ 2)⁻¹ *
          (((‖z - μ‖ ^ j) ^ 2) * (‖z - μ‖ ^ 2) * (((‖z - μ‖ ^ k) ^ 2))⁻¹)) := by
          refine mul_le_mul h6 (le_mul_of_one_le_right (by positivity) h5) (by positivity)
            (by positivity)
      _ = _ := by rw [mul_inv]; field_simp
  refine h (top_le_iff.1 ?_)
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal c * ∫⁻ z in ball μ s, ENNReal.ofReal (‖z - μ‖ ^ 2)⁻¹ := by
        rw [lintegral_ball_inv_sq μ hs, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    _ = ∫⁻ z in ball μ s, ENNReal.ofReal c * ENNReal.ofReal (‖z - μ‖ ^ 2)⁻¹ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z in ball μ s, ENNReal.ofReal (‖G z‖ ^ 2 * (‖b z‖ ^ 2)⁻¹) :=
        setLIntegral_mono' measurableSet_ball hle
    _ ≤ _ := lintegral_mono_set (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))

/-- The integrability of `|u|² e^{-Ψ}`, where `u` coincides with an analytic function `G` near a
point `μ` of the lower half-plane, forces a zero of `G` of order `V(μ)`. -/
theorem order_ge_of_psi {V : ℂ → ℕ} {A : ℝ} (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1)
    {G u : ℂ → ℂ} {μ : ℂ} (hμ : μ.im < 0) (hG : AnalyticAt ℂ G μ) (hu : u =ᶠ[𝓝 μ] G)
    (h : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-psi V A z)) ≠ ⊤) :
    (V μ : ℕ∞) ≤ analyticOrderAt G μ := by
  have hd := differentiableOn_blaschke_strip hV h1
  have hb : AnalyticAt ℂ (blaschke V) μ :=
    hd.analyticAt (isOpen_im_lt_one.mem_nhds (show μ.im < 1 by linarith))
  have hcont : Continuous fun z : ℂ => 2 * rt z.im - A * z.im := by
    have := continuous_rt; fun_prop
  have h2 : ∀ᶠ z in 𝓝 μ, 2 * rt z.im - A * z.im < 2 * rt μ.im - A * μ.im + 1 :=
    hcont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ z : ℂ in 𝓝 μ, z.im < 0 := continuous_im.continuousAt.eventually (gt_mem_nhds hμ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hu.and h2).and h3)
  set C := Real.exp (2 * rt μ.im - A * μ.im + 1)
  refine order_le_of_lintegral hG hb
    (analyticOrderAt_blaschke hV (ne_conj_of_im h1 (by linarith))) hr (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) h) ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨⟨a1, a2⟩, a3⟩ := hball z hz
  have hC : 0 < C := Real.exp_pos _
  rw [← ENNReal.ofReal_mul hC.le, ← a1]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm]
  gcongr
  by_cases hz0 : blaschke V z = 0
  · simp [hz0]; positivity
  have h4 : 0 < ‖blaschke V z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
  have h5 : (‖blaschke V z‖ ^ 2)⁻¹ = Real.exp (-Real.log (‖blaschke V z‖ ^ 2)) := by
    rw [Real.exp_neg, Real.exp_log h4]
  rw [psi, ite_eq_left a3, ← Real.exp_add, h5]
  gcongr
  linarith

end Hormander

end HalfLine
