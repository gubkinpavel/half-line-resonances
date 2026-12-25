module

public import HalfLine.JostPW

/-!
# The lower bound in Theorem 1.3

By the Cauchy–Schwarz inequality and dominated convergence a function `G ∈ PW([0,2])` satisfies
`sup_x |G(x - iy)| = o(e^{2y}/√y)` as `y → ∞`, which is (2.4). At a resonance `G(z) = -z - ib`, and
this gives the lower bound (1.7) for `-Im z`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal

namespace HalfLine

/-- The Cauchy–Schwarz inequality for integrals of nonnegative functions. -/
theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (μ := μ)
    Real.HolderConjugate.two_two (Eventually.of_forall hu0) (Eventually.of_forall hv0)
    (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h1 : 0 ≤ ∫ x, u x * v x ∂μ := integral_nonneg fun x => mul_nonneg (hu0 x) (hv0 x)
  have h2 : 0 ≤ ∫ x, u x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h3 : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  calc _ ≤ (√(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt h2, Real.sq_sqrt h3]

theorem integral_exp_mul_le {y : ℝ} (hy : 0 < y) :
    ∫ t in Icc (0 : ℝ) 2, Real.exp (t * y) ≤ Real.exp (2 * y) / y := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_two,
    intervalIntegral.integral_comp_mul_right (fun s => Real.exp s) hy.ne', integral_exp,
    smul_eq_mul, zero_mul, Real.exp_zero, div_eq_inv_mul]
  gcongr
  linarith

/-- The first inequality in the proof of (2.4), a consequence of Cauchy–Schwarz. -/
theorem norm_sq_pw_le {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Icc 0 2))) {z : ℂ} {y : ℝ}
    (hy : 0 < y) (hz : z.im = -y) :
    ‖∫ t in (0 : ℝ)..2, g t * cexp (I * t * z)‖ ^ 2 ≤
      Real.exp (4 * y) / y * ∫ t in Icc (0 : ℝ) 2, ‖g t‖ ^ 2 * Real.exp (-(2 - t) * y) := by
  set μ := volume.restrict (Icc (0 : ℝ) 2) with hμ
  set v : ℝ → ℝ := fun t => Real.exp (t * y / 2) with hv
  set u : ℝ → ℝ := fun t => ‖g t‖ * v t with hu
  have hvc : Continuous v := by fun_prop
  have hvb : ∀ᵐ t ∂μ, ‖v t‖ ≤ Real.exp y := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; nlinarith [ht.2]
  have hv2 : MemLp v 2 μ := MemLp.of_bound hvc.aestronglyMeasurable _ hvb
  have hu2 : MemLp u 2 μ := by
    refine MemLp.of_le_mul (c := Real.exp y) hg
      (hg.aestronglyMeasurable.norm.mul hvc.aestronglyMeasurable) ?_
    filter_upwards [hvb] with t ht
    rw [norm_mul, norm_norm, mul_comm]
    gcongr
  have h1 := integral_mul_sq_le (μ := μ) (u := u) (v := v) (fun t => by positivity)
    (fun t => by positivity) hu2 hv2
  have h2 : ‖∫ t in (0 : ℝ)..2, g t * cexp (I * t * z)‖ ≤ ∫ t, u t * v t ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_two, ← integral_Icc_eq_integral_Ioc]
    refine norm_integral_le_of_norm_le (hu2.integrable_mul hv2) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_cexp_I_mul, hz, hu, hv]
    simp only
    rw [mul_assoc, ← Real.exp_add]
    apply le_of_eq; ring_nf
  have h3 : ∫ t, v t ^ 2 ∂μ ≤ Real.exp (2 * y) / y := by
    refine le_trans (le_of_eq ?_) (integral_exp_mul_le hy)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hv]
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : ∫ t, u t ^ 2 ∂μ =
      Real.exp (2 * y) * ∫ t in Icc (0 : ℝ) 2, ‖g t‖ ^ 2 * Real.exp (-(2 - t) * y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hv, hu]
    rw [mul_pow, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    congr 2; push_cast; ring
  have h5 : 0 ≤ ∫ t in Icc (0 : ℝ) 2, ‖g t‖ ^ 2 * Real.exp (-(2 - t) * y) := by positivity
  calc _ ≤ (∫ t, u t * v t ∂μ) ^ 2 := by gcongr
    _ ≤ _ := h1
    _ ≤ (∫ t, u t ^ 2 ∂μ) * (Real.exp (2 * y) / y) := by gcongr
    _ = _ := by
      rw [h4, show 4 * y = 2 * y + 2 * y by ring, Real.exp_add]; ring

/-- The integral in the proof of (2.4) tends to zero by dominated convergence. -/
theorem tendsto_weighted_density {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Icc 0 2))) :
    Tendsto (fun y : ℝ => ∫ t in Icc (0 : ℝ) 2, ‖g t‖ ^ 2 * Real.exp (-(2 - t) * y)) atTop
      (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have h : Tendsto (fun y : ℝ => ∫ t in Icc (0 : ℝ) 2, ‖g t‖ ^ 2 * Real.exp (-(2 - t) * y)) atTop
      (𝓝 (∫ _ in Icc (0 : ℝ) 2, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ ^ 2)
      (Eventually.of_forall fun y => hi.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 - t) * y)).aestronglyMeasurable)
      ?_ hi ?_
    · filter_upwards [eventually_ge_atTop 0] with y hy
      refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      nlinarith [ht.2]
    · have h2 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), t ≠ 2 :=
        ae_restrict_of_ae (Measure.ae_ne volume 2)
      filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with t ht ht'
      have h3 : 0 < 2 - t := sub_pos.2 (lt_of_le_of_ne ht'.2 ht)
      have h4 : Tendsto (fun y : ℝ => -(2 - t) * y) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h4).const_mul (‖g t‖ ^ 2)
  simpa using h

/-- (2.4): `sup_x |G(x - iy)| = o(e^{2y}/√y)`. -/
theorem IsPaleyWiener.endpoint {G : ℂ → ℂ} (h : IsPaleyWiener G 0 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℂ, Y ≤ -z.im → ‖G z‖ ^ 2 * -z.im ≤ ε * Real.exp (4 * -z.im) := by
  obtain ⟨g, hg, hG⟩ := h
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    ((tendsto_weighted_density hg).eventually (eventually_lt_nhds hε))
  refine ⟨max Y 1, by positivity, fun z hz => ?_⟩
  have hy : 0 < -z.im := lt_of_lt_of_le (by positivity) hz
  have h1 := norm_sq_pw_le hg hy (z := z) (by ring)
  have h2 := hY (-z.im) ((le_max_left _ _).trans hz)
  rw [← hG] at h1
  rw [← le_div_iff₀ hy]
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, mul_comm ε]
  gcongr

/-- An entire function that does not vanish identically has finitely many zeros in a disk. -/
theorem finite_zeros_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ} (h1 : f z₁ ≠ 0)
    (R : ℝ) : {z | f z = 0 ∧ ‖z‖ ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨z₀, _, h⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) R) fun z hz => by simpa using hz.2
  have h2 : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := (accPt_iff_frequently_nhdsNE.1 h).mono fun z hz => hz.1
  exact h1 (congrFun (AnalyticOnNhd.eq_of_frequently_eq (g := fun _ => 0)
    (fun z _ => hf.analyticAt z) (fun z _ => analyticAt_const) h2) z₁)

/-- The end of the proof of (1.7), a computation with logarithms. -/
theorem resonance_im_ge {r y C ε : ℝ} (hr : 1 < r) (hy : 1 ≤ y) (hε : 0 < ε) (hε1 : 4 * ε ≤ 1)
    (hε2 : 4 * ε * Real.exp (4 * C) ≤ 1 / 2) (h : r ^ 2 * y ≤ 4 * ε * Real.exp (4 * y)) :
    1 / 2 * Real.log r + 1 / 4 * Real.log (Real.log r) + C ≤ y := by
  have hl : 0 < Real.log r := Real.log_pos hr
  have hr0 : 0 < r := by linarith
  by_contra hlt
  have hlt := not_le.1 hlt
  have h1 : 1 / 2 * Real.log r ≤ y := by
    have h2 : r ^ 2 ≤ Real.exp (4 * y) := by nlinarith [Real.exp_pos (4 * y), sq_nonneg r]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_exp, Real.log_pow] at h3
    push_cast at h3; linarith
  have h4 : Real.exp (4 * y) < r ^ 2 * Real.log r * Real.exp (4 * C) := by
    have : Real.exp (2 * Real.log r + Real.log (Real.log r) + 4 * C) =
        r ^ 2 * Real.log r * Real.exp (4 * C) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hl, two_mul, Real.exp_add, Real.exp_log hr0]
      ring
    rw [← this, Real.exp_lt_exp]; linarith
  have h5 : r ^ 2 * y < r ^ 2 * (1 / 2 * Real.log r) := by
    calc r ^ 2 * y ≤ 4 * ε * Real.exp (4 * y) := h
      _ < 4 * ε * (r ^ 2 * Real.log r * Real.exp (4 * C)) := by gcongr
      _ = 4 * ε * Real.exp (4 * C) * (r ^ 2 * Real.log r) := by ring
      _ ≤ 1 / 2 * (r ^ 2 * Real.log r) := by gcongr
      _ = _ := by ring
  have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
  linarith

/-- **Theorem 1.3**, lower bound. -/
theorem strip_lower_main (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (C : ℝ) :
    {z : ℂ | resonanceMult q z ≠ 0 ∧
      -z.im < 1 / 2 * Real.log ‖z‖ + 1 / 4 * Real.log (Real.log ‖z‖) + C}.Finite := by
  have hw : Differentiable ℂ (jostFunction q) := (jostFunction_spec_main q hq).1
  set b : ℝ := 1 / 2 * ∫ t in Ioi 0, q t with hb
  have hℓ0 : 0 ≤ 2 * supportEnd q := by linarith [supportEnd_nonneg q]
  have hG : IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * (b : ℂ)) 0 2 :=
    (jost_pw hq).mono le_rfl hℓ0 (by linarith)
  obtain ⟨K, hK0, hK⟩ := hG.norm_le zero_le_two
  set ε := min (1 / 4) (Real.exp (-(4 * C)) / 8) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Y, hY0, hY⟩ := hG.endpoint hε0
  set Y₁ := max Y 1
  set R := max (max (2 * |b|) 1) (K * Real.exp (2 * Y₁) + |b|) with hR
  refine (finite_zeros_closedBall hw (z₁ := (1 : ℝ))
    (jost_ne_zero_real hq one_ne_zero) R).subset fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := hz
  have him : z.im < 0 := by
    by_contra h; simp [resonanceMult, h] at hz1
  have h0 : jostFunction q z = 0 := by
    rw [resonanceMult, ite_eq_left him] at hz1
    exact (hw.analyticAt z).analyticOrderAt_ne_zero.1 hz1
  refine ⟨h0, not_lt.1 fun hlt => ?_⟩
  have hG1 : ‖z‖ ≤ ‖z * (jostFunction q z - 1) - I * (b : ℂ)‖ + |b| := by
    rw [h0]
    have h1 : -z = (z * (0 - 1) - I * (b : ℂ)) + I * b := by ring
    calc ‖z‖ = ‖(z * (0 - 1) - I * (b : ℂ)) + I * b‖ := by rw [← h1, norm_neg]
      _ ≤ _ := (norm_add_le _ _).trans (by simp)
  rcases le_total (-z.im) Y₁ with hy | hy
  · have h1 := hK z
    have h2 : max (-0 * z.im) (-2 * z.im) ≤ 2 * Y₁ := max_le (by simp; positivity) (by linarith)
    have h3 : K * Real.exp (max (-0 * z.im) (-2 * z.im)) ≤ K * Real.exp (2 * Y₁) := by gcongr
    have h4 : K * Real.exp (2 * Y₁) + |b| ≤ R := le_max_right _ _
    linarith
  · have h1 := hY z ((le_max_left _ _).trans hy)
    have h2 : max (2 * |b|) 1 ≤ R := le_max_left _ _
    have h3 : 2 * |b| < ‖z‖ := ((le_max_left _ _).trans h2).trans_lt hlt
    have h4 : 1 < ‖z‖ := ((le_max_right _ _).trans h2).trans_lt hlt
    have h5 : ‖z‖ ^ 2 ≤ 4 * ‖z * (jostFunction q z - 1) - I * (b : ℂ)‖ ^ 2 := by
      have : ‖z‖ ≤ 2 * ‖z * (jostFunction q z - 1) - I * (b : ℂ)‖ := by linarith
      calc ‖z‖ ^ 2 ≤ (2 * ‖z * (jostFunction q z - 1) - I * (b : ℂ)‖) ^ 2 := by gcongr
        _ = _ := by ring
    have h6 := resonance_im_ge (C := C) (ε := ε) h4 ((le_max_right _ _).trans hy) hε0
      (by linarith [min_le_left (1 / 4) (Real.exp (-(4 * C)) / 8)]) ?_ (by nlinarith)
    · linarith
    · calc 4 * ε * Real.exp (4 * C) ≤ 4 * (Real.exp (-(4 * C)) / 8) * Real.exp (4 * C) := by
            gcongr; exact min_le_right _ _
        _ = 1 / 2 * (Real.exp (-(4 * C)) * Real.exp (4 * C)) := by ring
        _ = 1 / 2 := by rw [← Real.exp_add]; simp

end HalfLine
