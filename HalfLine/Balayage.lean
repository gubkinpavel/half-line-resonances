module

public import HalfLine.CurveDecay
public import HalfLine.ContourShift

/-!
# Poisson integrals and the balayage identity (4.3)

For a bounded holomorphic function in the lower half-plane the Poisson formula follows from Cauchy's
theorem. It is applied to `1/(φ(ζ) - x)`, whose imaginary part is the function `k_x` of the
manuscript.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

/-- The Poisson kernel `|Im p| / |t - p|²` of a point of the lower half-plane. -/
def pker (p : ℂ) (t : ℝ) : ℝ := -p.im / ‖(t : ℂ) - p‖ ^ 2

section Kernel

variable {p : ℂ}

theorem norm_sub_pos_of_im (hp : p.im < 0) (t : ℝ) : 0 < ‖(t : ℂ) - p‖ := by
  refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
  simp [hp.ne]

theorem pker_pos (hp : p.im < 0) (t : ℝ) : 0 < pker p t :=
  div_pos (by linarith) (pow_pos (norm_sub_pos_of_im hp t) 2)

theorem continuous_pker (hp : p.im < 0) : Continuous (pker p) :=
  continuous_const.div (by fun_prop) fun t => (pow_pos (norm_sub_pos_of_im hp t) 2).ne'

theorem norm_sub_sq (p : ℂ) (t : ℝ) : ‖(t : ℂ) - p‖ ^ 2 = (t - p.re) ^ 2 + p.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem pker_eq (hp : p.im < 0) (t : ℝ) :
    pker p t = (-p.im)⁻¹ * (1 + ((t - p.re) / -p.im) ^ 2)⁻¹ := by
  rw [pker, norm_sub_sq]
  have : -p.im ≠ 0 := by linarith
  have h1 : p.im ≠ 0 := hp.ne
  have h2 : (t - p.re) ^ 2 + p.im ^ 2 ≠ 0 := by positivity
  have h3 : p.im ^ 2 + (t - p.re) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem integrable_pker (hp : p.im < 0) : Integrable (pker p) := by
  rw [show pker p = fun t => (-p.im)⁻¹ * (1 + ((t - p.re) / -p.im) ^ 2)⁻¹ from
    funext (pker_eq hp)]
  have h := (integrable_inv_one_add_sq.comp_div (R := -p.im) (by linarith)).comp_sub_right p.re
  exact h.const_mul _

theorem integral_pker (hp : p.im < 0) : ∫ t, pker p t = Real.pi := by
  rw [show pker p = fun t => (-p.im)⁻¹ * (1 + ((t - p.re) / -p.im) ^ 2)⁻¹ from
    funext (pker_eq hp), integral_const_mul,
    integral_sub_right_eq_self (fun t => (1 + (t / -p.im) ^ 2)⁻¹) p.re,
    Measure.integral_comp_div (fun t => (1 + t ^ 2)⁻¹) (-p.im), integral_univ_inv_one_add_sq,
    abs_of_pos (by linarith), smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]

theorem pker_ofReal (p : ℂ) (t : ℝ) : (pker p t : ℂ) = -p.im / ((t - p) * (t - conj p)) := by
  have : ((t : ℂ) - p) * (t - conj p) = ((‖(t : ℂ) - p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← normSq_eq_norm_sq, ← mul_conj, map_sub, conj_ofReal]
  rw [this, pker]; push_cast; rfl

theorem cKr_eq_pker (ε x t : ℝ) : cKr ε x t = pker (cphi ε t) x := by
  rw [cKr_eq, pker, cphi_ofReal]; simp

theorem cphi_ofReal_im_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : (cphi ε t).im < 0 := by
  rw [cphi_ofReal]; simpa using ch_pos hε t

end Kernel

/-! ### The Poisson formula -/

section Poisson

variable {F : ℂ → ℂ} {p : ℂ} {M : ℝ}

theorem differentiableAt_dslope_lower (hF : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ F z)
    (hp : p.im < 0) {z : ℂ} (hz : z.im ≤ 0) : DifferentiableAt ℂ (dslope F p) z := by
  by_cases h : z = p
  · have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
    have := (differentiableOn_dslope (ho.mem_nhds hp)).2
      fun w (hw : w.im < 0) => (hF w hw.le).differentiableWithinAt
    rw [h]
    exact this.differentiableAt (ho.mem_nhds hp)
  · exact (differentiableAt_dslope_of_ne h).2 (hF z hz)

theorem norm_sub_conj_ge {z : ℂ} (hp : p.im < 0) (hz : z.im ≤ 0) :
    ‖z - p‖ ≤ ‖z - conj p‖ ∧ -p.im ≤ ‖z - conj p‖ := by
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hz hp.le]
  · refine le_trans ?_ (abs_im_le_norm _)
    simp only [sub_im, conj_im, sub_neg_eq_add]
    rw [abs_of_neg (by linarith)]; linarith

/-- The decay of the function to which Cauchy's theorem is applied. -/
theorem dslope_bound (hF : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ F z)
    (hM : ∀ z : ℂ, z.im ≤ 0 → ‖F z‖ ≤ M) (hp : p.im < 0) :
    ∃ C : ℝ, ∀ z : ℂ, z.im ≤ 0 →
      ‖dslope F p z * (-p.im / (z - conj p))‖ ≤ C / (1 + ‖z‖ ^ 2) := by
  have hcomp : IsCompact (Metric.closedBall p 1 ∩ {z : ℂ | z.im ≤ 0}) :=
    (isCompact_closedBall p 1).inter_right (isClosed_le continuous_im continuous_const)
  obtain ⟨M', hM'⟩ := hcomp.exists_bound_of_continuousOn (f := dslope F p)
    fun z hz => (differentiableAt_dslope_lower hF hp hz.2).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp.le)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans
    (hM' p ⟨Metric.mem_closedBall_self zero_le_one, hp.le⟩)
  have hv : 0 < -p.im := by linarith
  have key : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 2 * ‖z - p‖ ^ 2 + 2 * ‖p‖ ^ 2 := fun z => by
    have := norm_le_norm_sub_add z p
    nlinarith [norm_nonneg z, norm_nonneg p, norm_nonneg (z - p), sq_nonneg (‖z - p‖ - ‖p‖)]
  refine ⟨(M' + 2 * M * -p.im) * (3 + 2 * ‖p‖ ^ 2), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := norm_sub_conj_ge hp hz
  have h3 : 0 < ‖z - conj p‖ := by linarith
  have hn : ‖(-p.im / (z - conj p) : ℂ)‖ = -p.im / ‖z - conj p‖ := by
    rw [norm_div, ← ofReal_neg, norm_real, Real.norm_of_nonneg hv.le]
  rw [norm_mul, hn, le_div_iff₀ (by positivity)]
  by_cases h : ‖z - p‖ ≤ 1
  · have h4 : -p.im / ‖z - conj p‖ ≤ 1 := (div_le_one h3).2 h2
    have h5 := hM' z ⟨by rwa [Metric.mem_closedBall, dist_eq_norm], hz⟩
    have h6 : 1 + ‖z‖ ^ 2 ≤ 3 + 2 * ‖p‖ ^ 2 := by nlinarith [key z, norm_nonneg (z - p)]
    have h7 : 0 ≤ 2 * M * -p.im := by positivity
    calc _ ≤ (M' * 1) * (1 + ‖z‖ ^ 2) := by gcongr
      _ ≤ _ := mul_le_mul (by linarith) h6 (by positivity) (by linarith)
  · push Not at h
    have hzp : z ≠ p := by rintro rfl; simp at h; linarith
    have h5 : ‖dslope F p z‖ ≤ 2 * M / ‖z - p‖ := by
      rw [dslope_of_ne _ hzp, slope_def_field, norm_div]
      gcongr
      linarith [norm_sub_le (F z) (F p), hM z hz, hM p hp.le]
    have h6 : -p.im / ‖z - conj p‖ ≤ -p.im / ‖z - p‖ := by gcongr
    have h7 : 1 + ‖z‖ ^ 2 ≤ (3 + 2 * ‖p‖ ^ 2) * ‖z - p‖ ^ 2 := by
      nlinarith [key z, sq_nonneg ‖p‖,
        mul_nonneg (sq_nonneg ‖p‖) (by nlinarith : 0 ≤ ‖z - p‖ ^ 2 - 1)]
    calc _ ≤ (2 * M / ‖z - p‖ * (-p.im / ‖z - p‖)) * ((3 + 2 * ‖p‖ ^ 2) * ‖z - p‖ ^ 2) := by gcongr
      _ = (2 * M * -p.im) * (3 + 2 * ‖p‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- The Poisson formula in the lower half-plane. -/
theorem poisson_formula (hF : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ F z)
    (hM : ∀ z : ℂ, z.im ≤ 0 → ‖F z‖ ≤ M) (hp : p.im < 0) :
    Integrable (fun t : ℝ => F t * pker p t) ∧ ∫ t : ℝ, F t * pker p t = Real.pi * F p := by
  have hcont : Continuous fun t : ℝ => F t := continuous_iff_continuousAt.2 fun t =>
    (hF t (by simp)).continuousAt.comp continuous_ofReal.continuousAt
  have hint : Integrable (fun t : ℝ => F t * pker p t) :=
    (integrable_pker hp).ofReal.bdd_mul hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => hM t (by simp))
  refine ⟨hint, ?_⟩
  obtain ⟨C, hC⟩ := dslope_bound hF hM hp
  set H : ℂ → ℂ := fun k => dslope F p (-k) * (-p.im / (-k - conj p)) with hH
  have hd : ∀ k : ℂ, 0 ≤ k.im → DifferentiableAt ℂ H k := fun k hk => by
    have hk' : (-k).im ≤ 0 := by simpa using hk
    have h1 : DifferentiableAt ℂ (fun k => dslope F p (-k)) k :=
      (differentiableAt_dslope_lower hF hp hk').comp k differentiableAt_id.neg
    refine h1.mul ((differentiableAt_const _).div (by fun_prop) ?_)
    exact norm_pos_iff.1 (by linarith [(norm_sub_conj_ge hp hk').2])
  have h0 := integral_line_eq_zero (F := H) (Y := 0) (C := C)
    (fun k hk => (hd k hk).continuousAt.continuousWithinAt)
    (fun k hk => (hd k (le_of_lt hk)).differentiableWithinAt) fun k hk => by
      have := hC (-k) (by simpa using hk)
      rw [norm_neg, ← normSq_eq_norm_sq, normSq_apply] at this
      convert this using 2; ring
  simp_rw [ln_zero] at h0
  rw [← integral_neg_eq_self] at h0
  have h1 : ∀ t : ℝ, H ((-t : ℝ) : ℂ) = F t * pker p t - F p * pker p t := fun t => by
    have htp : (t : ℂ) - p ≠ 0 := norm_pos_iff.1 (norm_sub_pos_of_im hp t)
    simp only [hH, ofReal_neg, neg_neg]
    rw [dslope_of_ne _ (sub_ne_zero.1 htp), slope_def_field, pker_ofReal, ← sub_mul,
      div_mul_div_comm, mul_div_assoc]
  simp_rw [h1] at h0
  have h2 : Integrable fun t : ℝ => F p * (pker p t : ℂ) :=
    (integrable_pker hp).ofReal.const_mul _
  rw [integral_sub hint h2, integral_const_mul,
    integral_complex_ofReal, integral_pker hp, sub_eq_zero] at h0
  rw [h0, mul_comm]

end Poisson

/-! ### The identities (4.3) -/

variable {ε : ℝ}

theorem inv_im_eq_pker (x : ℝ) (w : ℂ) : ((w - x)⁻¹).im = pker w x := by
  rw [inv_im, pker, normSq_eq_norm_sq, norm_sub_rev]; simp

theorem norm_inv_cphi_le (hε : 0 < ε) (x : ℝ) {z : ℂ} (hz : z.im ≤ 0) :
    ‖(cphi ε z - x)⁻¹‖ ≤ (2 * ε)⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (by linarith) ?_
  have h1 := cphi_im_le hε hz
  have h2 := (neg_le_abs _).trans (abs_im_le_norm (cphi ε z - x))
  rw [sub_im, ofReal_im, sub_zero] at h2
  linarith

/-- The first identity in (4.3): the Poisson integral of `K_x` at the point `p` is the Poisson
kernel of the point `φ(p)`. -/
theorem balayage (hε : 0 < ε) (x : ℝ) {p : ℂ} (hp : p.im < 0) :
    Integrable (fun t : ℝ => cKr ε x t * pker p t) ∧
      ∫ t : ℝ, cKr ε x t * pker p t = Real.pi * pker (cphi ε p) x := by
  have hne : ∀ z : ℂ, z.im ≤ 0 → cphi ε z - x ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    simp at this
    linarith [cphi_im_le hε hz]
  obtain ⟨h1, h2⟩ := poisson_formula (F := fun z => (cphi ε z - x)⁻¹)
    (fun z hz => ((differentiableAt_cphi ε hz).sub_const _).inv (hne z hz))
    (fun z hz => norm_inv_cphi_le hε x hz) hp
  have h3 : ∀ t : ℝ, ((cphi ε t - x)⁻¹ * pker p t : ℂ).im = cKr ε x t * pker p t := fun t => by
    rw [im_mul_ofReal, inv_im_eq_pker, cKr_eq_pker]
  constructor
  · have := h1.im
    refine this.congr (Eventually.of_forall fun t => ?_)
    exact h3 t
  · have h4 := integral_im h1
    simp only [RCLike.im_to_complex] at h4
    rw [h2, im_ofReal_mul, inv_im_eq_pker] at h4
    simp_rw [h3] at h4
    exact h4

theorem pker_axis (t Y : ℝ) :
    Y * pker (-(Y * I)) t = Y ^ 2 / (t ^ 2 + Y ^ 2) := by
  rw [pker, norm_sub_sq]; simp; ring

theorem cphi_axis (ε : ℝ) {Y : ℝ} (hY : 0 < Y) :
    cphi ε (-(Y * I)) = -((Y + 2 * ε * Real.log (𝕖 + Y) : ℝ) * I) := by
  have h : (𝕖 : ℂ) + I * -(Y * I) = ((𝕖 + Y : ℝ) : ℂ) := by
    push_cast; linear_combination -(Y : ℂ) * I_sq
  rw [cphi, h, ← ofReal_log (by linarith [e_pos])]
  push_cast; ring

theorem tendsto_log_div : Tendsto (fun Y : ℝ => Real.log (𝕖 + Y) / Y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y : ℝ => 𝕖 + Y) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h2 : Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun Y : ℝ => 𝕖 * Y⁻¹ + 1) atTop (𝓝 (𝕖 * 0 + 1)) :=
    (tendsto_inv_atTop_zero.const_mul _).add_const _
  have h4 := (h2.comp h1).mul h3
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have : 𝕖 + Y ≠ 0 := by linarith [e_pos]
  simp only [Function.comp_apply]
  field_simp

/-- `Y k_x(-iY) → 1` as `Y → ∞`. -/
theorem tendsto_axis (ε x : ℝ) :
    Tendsto (fun Y : ℝ => Y * pker (cphi ε (-(Y * I))) x) atTop (𝓝 1) := by
  have hB : Tendsto (fun Y : ℝ => 1 + 2 * ε * (Real.log (𝕖 + Y) / Y)) atTop (𝓝 1) := by
    simpa using (tendsto_log_div.const_mul (2 * ε)).const_add 1
  have hx : Tendsto (fun Y : ℝ => x * Y⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul x
  have h := hB.div ((hx.pow 2).add (hB.pow 2)) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [cphi_axis ε hY, pker, norm_sub_sq]
  have e : 1 + 2 * ε * (Real.log (𝕖 + Y) / Y) = (Y + 2 * ε * Real.log (𝕖 + Y)) / Y := by field_simp
  simp only [Pi.div_apply, e, neg_im, neg_re, im_ofReal_mul, re_ofReal_mul, I_im, I_re, mul_one,
    mul_zero, neg_neg, neg_zero, sub_zero, neg_sq]
  field_simp

/-- The second identity in (4.3), `∫ K_x(t) dt = π`. -/
theorem integral_cKr (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (x : ℝ) : ∫ t, cKr ε x t = Real.pi := by
  have hY : ∀ᶠ Y : ℝ in atTop, 0 < Y := eventually_gt_atTop 0
  have him : ∀ Y : ℝ, 0 < Y → (-(Y * I) : ℂ).im < 0 := fun Y h => by simpa using h
  have h1 : Tendsto (fun Y : ℝ => ∫ t, cKr ε x t * (Y ^ 2 / (t ^ 2 + Y ^ 2))) atTop
      (𝓝 (∫ t, cKr ε x t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (cKr ε x) ?_ ?_
      (integrable_cKr hε hε' x) ?_
    · filter_upwards [hY] with Y hY
      refine (Continuous.mul (continuous_cKr hε x) (continuous_const.div (by fun_prop)
        fun t => ?_)).aestronglyMeasurable
      positivity
    · filter_upwards [hY] with Y hY
      refine Eventually.of_forall fun t => ?_
      have h0 := (cKr_pos hε x t).le
      have h2 : Y ^ 2 / (t ^ 2 + Y ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg t]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right h0 h2
    · refine Eventually.of_forall fun t => ?_
      have h2 : Tendsto (fun Y : ℝ => 1 / ((t * Y⁻¹) ^ 2 + 1)) atTop (𝓝 1) := by
        have h3 : Tendsto (fun Y : ℝ => t * Y⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul t
        simpa using ((h3.pow 2).add_const 1).inv₀ (by norm_num)
      have h4 := (h2.congr' (f₂ := fun Y => Y ^ 2 / (t ^ 2 + Y ^ 2)) (by
        filter_upwards [hY] with Y hY
        field_simp)).const_mul (cKr ε x t)
      simpa using h4
  have h2 : Tendsto (fun Y : ℝ => ∫ t, cKr ε x t * (Y ^ 2 / (t ^ 2 + Y ^ 2))) atTop
      (𝓝 (Real.pi * 1)) := by
    refine ((tendsto_axis ε x).const_mul Real.pi).congr' ?_
    filter_upwards [hY] with Y hY
    rw [mul_left_comm, ← (balayage hε x (him Y hY)).2, ← integral_const_mul]
    congr 1 with t
    rw [← pker_axis t Y]; ring
  rw [mul_one] at h2
  exact tendsto_nhds_unique h1 h2

end HalfLine
