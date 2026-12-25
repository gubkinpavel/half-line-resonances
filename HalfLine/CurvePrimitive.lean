module

public import HalfLine.CurveDomain

/-!
# Primitives in star-shaped domains and the deformation of the path

A holomorphic function on an open set star-shaped with respect to the origin has a primitive. This
gives the function `T` of Section 4.3 and the deformation of the real line into a curve
`t + i η(t)`.
-/

@[expose] public section

noncomputable section

open scoped Interval
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The set `U` is star-shaped with respect to the origin. -/
def StarZero (U : Set ℂ) : Prop := ∀ z ∈ U, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s : ℂ) * z ∈ U

/-- The primitive `∫_0^z F(ζ) dζ` along the segment. -/
def starPrim (F : ℂ → ℂ) (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, z * F (s * z)

theorem starPrim_zero (F : ℂ → ℂ) : starPrim F 0 = 0 := by simp [starPrim]

variable {U : Set ℂ} {F : ℂ → ℂ}

theorem integral_starPrim_deriv (hU : IsOpen U) (hs : StarZero U) (hF : DifferentiableOn ℂ F U)
    {z : ℂ} (hz : z ∈ U) :
    ∫ s in (0 : ℝ)..1, (F (s * z) + z * (s * deriv F (s * z))) = F z := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * F (s * z))
      (F (s * z) + z * (s * deriv F (s * z))) s := fun s h => by
    rw [uIcc_of_le zero_le_one] at h
    have h1 := ((hF _ (hs z hz s h.1 h.2)).differentiableAt
      (hU.mem_nhds (hs z hz s h.1 h.2))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => w * F (w * z)) (F (s * z) + z * (s * deriv F (s * z)))
        ((s : ℝ) : ℂ) := by
      have h3 := HasDerivAt.comp (s : ℂ) h1 ((hasDerivAt_id (s : ℂ)).mul_const z)
      convert! (hasDerivAt_id (s : ℂ)).mul h3 using 1
      simp; ring
    exact h2.comp_ofReal
  have hmaps : MapsTo (fun s : ℝ => (s : ℂ) * z) (uIcc 0 1) U := fun s h => by
    rw [uIcc_of_le zero_le_one] at h; exact hs z hz s h.1 h.2
  have hc : ContinuousOn (fun s : ℝ => (s : ℂ) * z) (uIcc 0 1) := by fun_prop
  have hc1 := hF.continuousOn.comp hc hmaps
  have hc2 := (hF.deriv hU).continuousOn.comp hc hmaps
  have hi : IntervalIntegrable (fun s : ℝ => F (s * z) + z * (s * deriv F (s * z))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (hc1.add (continuousOn_const.mul ?_))
    exact (continuous_ofReal.continuousOn).mul hc2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

/-- A holomorphic function on an open star-shaped set has a primitive. -/
theorem hasDerivAt_starPrim (hU : IsOpen U) (hs : StarZero U) (hF : DifferentiableOn ℂ F U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt (starPrim F) (F z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hmaps : MapsTo (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (Icc 0 1 ×ˢ Metric.closedBall z r) U :=
    fun p hp => hs _ (hball hp.2) _ hp.1.1 hp.1.2
  have hc : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (Icc 0 1 ×ˢ Metric.closedBall z r) := by
    fun_prop
  have hc1 := hF.continuousOn.comp hc hmaps
  have hc2 := (hF.deriv hU).continuousOn.comp hc hmaps
  have hG : ContinuousOn (fun p : ℝ × ℂ =>
      F (p.1 * p.2) + p.2 * (p.1 * deriv F (p.1 * p.2))) (Icc 0 1 ×ˢ Metric.closedBall z r) :=
    hc1.add (continuousOn_snd.mul
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul hc2))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall z r)).exists_bound_of_continuousOn hG
  have hslice : ∀ w ∈ Metric.closedBall z r, ContinuousOn (fun s : ℝ => w * F (s * w)) (Icc 0 1) :=
    fun w hw => continuousOn_const.mul (hc1.comp (f := fun s : ℝ => (s, w)) (by fun_prop)
      fun s h => ⟨h, hw⟩)
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hzb : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun (w : ℂ) (s : ℝ) => w * F (s * w))
    (F' := fun (w : ℂ) (s : ℝ) => F (s * w) + w * (s * deriv F (s * w))) (x₀ := z)
    (s := Metric.closedBall z r) (bound := fun _ => M) (Metric.closedBall_mem_nhds z hr)
    (eventually_of_mem (Metric.closedBall_mem_nhds z hr) fun w hw =>
      ((hslice w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hslice z hzb).intervalIntegrable_of_Icc zero_le_one)
    (((hG.comp (f := fun s : ℝ => (s, z)) (by fun_prop) fun s h => ⟨h, hzb⟩).mono
      hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun s h w hw => hM (s, w) ⟨hsub h, hw⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s h w hw => ?_)).2
  · rwa [integral_starPrim_deriv hU hs hF hz] at h
  · have h1 := ((hF _ (hmaps (x := (s, w)) ⟨hsub h, hw⟩)).differentiableAt
      (hU.mem_nhds (hmaps (x := (s, w)) ⟨hsub h, hw⟩))).hasDerivAt
    have h3 := HasDerivAt.comp w h1 ((hasDerivAt_id w).const_mul (s : ℂ))
    convert! (hasDerivAt_id w).mul h3 using 1
    simp only [id, one_mul, mul_one, Function.comp_apply]; ring

/-- The curve `t + i u η(t)`. -/
def vcurve (η : ℝ → ℝ) (u t : ℝ) : ℂ := t + (u * η t : ℝ) * I

@[simp] theorem vcurve_re (η : ℝ → ℝ) (u t : ℝ) : (vcurve η u t).re = t := by simp [vcurve]
@[simp] theorem vcurve_im (η : ℝ → ℝ) (u t : ℝ) : (vcurve η u t).im = u * η t := by simp [vcurve]

theorem hasDerivAt_vcurve {η : ℝ → ℝ} {η' t : ℝ} (h : HasDerivAt η η' t) :
    HasDerivAt (vcurve η 1) (1 + η' * I) t := by
  have h1 := (hasDerivAt_id t).ofReal_comp.add ((h.ofReal_comp).mul_const I)
  convert! h1 using 1
  ext s; simp [vcurve]

/-- The change of a primitive along a vertical segment. -/
theorem norm_starPrim_vert_le (hU : IsOpen U) (hs : StarZero U) (hF : DifferentiableOn ℂ F U)
    {η : ℝ → ℝ} {G : ℝ → ℝ} (hm : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, vcurve η u t ∈ U)
    (hb : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ‖F (vcurve η u t)‖ ≤ G t) (t : ℝ) :
    ‖starPrim F (vcurve η 1 t) - starPrim F t‖ ≤ G t * |η t| := by
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => starPrim F (vcurve η u t))
      (F (vcurve η u t) * (η t * I)) (Icc 0 1) u := fun u hu => by
    have h1 : HasDerivAt (fun u : ℝ => vcurve η u t) (η t * I) u := by
      have := ((((hasDerivAt_id u).mul_const (η t)).ofReal_comp).mul_const I).const_add (t : ℂ)
      convert! this using 1; simp
    exact ((hasDerivAt_starPrim hU hs hF (hm t u hu)).comp u h1).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (C := G t * |η t|) fun u hu => by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb t u (Ico_subset_Icc_self hu)) (abs_nonneg _)
  simpa [vcurve] using h

/-- Deformation of the path of integration from the real line to the curve `t + iη(t)`. -/
theorem integral_vcurve (hU : IsOpen U) (hs : StarZero U) (hF : DifferentiableOn ℂ F U)
    {η η' : ℝ → ℝ} {G : ℝ → ℝ} (hη : ∀ t, HasDerivAt η (η' t) t)
    (hm : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, vcurve η u t ∈ U)
    (hb : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ‖F (vcurve η u t)‖ ≤ G t)
    (hbot : Tendsto (fun t => G t * |η t|) atBot (𝓝 0))
    (htop : Tendsto (fun t => G t * |η t|) atTop (𝓝 0))
    (hi0 : Integrable fun t : ℝ => F t)
    (hi1 : Integrable fun t : ℝ => F (vcurve η 1 t) * (1 + η' t * I)) :
    ∫ t : ℝ, F t = ∫ t : ℝ, F (vcurve η 1 t) * (1 + η' t * I) := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => starPrim F (vcurve η 1 t) - starPrim F t)
      (F (vcurve η 1 t) * (1 + η' t * I) - F t) t := fun t => by
    have h1 := (hasDerivAt_starPrim hU hs hF (hm t 1 h1m)).comp t (hasDerivAt_vcurve (hη t))
    have h2 : HasDerivAt (fun t : ℝ => starPrim F t) (F t) t := by
      have := hm t 0 h0m
      rw [show vcurve η 0 t = t by simp [vcurve] ] at this
      exact (hasDerivAt_starPrim hU hs hF this).comp_ofReal
    exact h1.sub h2
  have hv := norm_starPrim_vert_le hU hs hF hm hb
  have h := integral_of_hasDerivAt_of_tendsto hd (hi1.sub hi0) (m := 0) (n := 0)
    (squeeze_zero_norm hv hbot) (squeeze_zero_norm hv htop)
  rw [integral_sub hi1 hi0, sub_self, sub_eq_zero] at h
  exact h.symm

theorem starZero_cOmega {ε : ℝ} (hε : 0 < ε) : StarZero (cOmega ε) :=
  fun _ hz _ hs hs' => mul_mem_cOmega hε hz hs hs'

end HalfLine
