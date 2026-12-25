module

public import HalfLine.HormanderDual
public import HalfLine.DbarWeyl

/-!
# Hörmander's estimate in the form used in Section 5

For a smooth function `h` and a weight `ψ` with the basic inequality there is an entire function
`f` with `∫ |h - f|² e^{-ψ} ≤ ∫ |dbar h|² κ⁻¹ e^{-ψ}`. The function `u = h - f` is the solution of
the equation `dbar u = dbar h`. The same statement holds for the pointwise limits of weights that
are locally uniformly bounded from above.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric
open scoped ContDiff ENNReal

namespace HalfLine

namespace Hormander

variable {ψ κ : ℂ → ℝ} {h : ℂ → ℂ}

/-- Integration by parts for `dbar`. -/
theorem integral_mul_dbar (hh : ContDiff ℝ ∞ h) {γ : ℂ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hs : HasCompactSupport γ) : ∫ z, h z * dbar γ z = -∫ z, dbar h z * γ z := by
  have c1 := hh.continuous
  have c2 := hγ.continuous
  have d1 : ∀ v : ℂ, Continuous fun z => fderiv ℝ h z v := fun v =>
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have d2 : ∀ v : ℂ, Continuous fun z => fderiv ℝ γ z v := fun v =>
    (hγ.continuous_fderiv (by simp)).clm_apply continuous_const
  have s2 : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ γ z v := fun v =>
    (hs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  have i1 : ∀ v : ℂ, Integrable fun z => h z * fderiv ℝ γ z v := fun v =>
    (c1.mul (d2 v)).integrable_of_hasCompactSupport (s2 v).mul_left
  have i2 : ∀ v : ℂ, Integrable fun z => fderiv ℝ h z v * γ z := fun v =>
    ((d1 v).mul c2).integrable_of_hasCompactSupport hs.mul_left
  have key : ∀ v : ℂ, ∫ z, h z * fderiv ℝ γ z v = -∫ z, fderiv ℝ h z v * γ z := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 v) (i1 v)
      ((c1.mul c2).integrable_of_hasCompactSupport hs.mul_left)
      (fun z _ => hh.differentiable (by simp) z) (fun z _ => hγ.differentiable (by simp) z)
  calc ∫ z, h z * dbar γ z
      = ∫ z, (h z * fderiv ℝ γ z 1 + I * (h z * fderiv ℝ γ z I)) := by
        congr 1; ext z; simp only [dbar]; ring
    _ = -((∫ z, fderiv ℝ h z 1 * γ z) + I * ∫ z, fderiv ℝ h z I * γ z) := by
        rw [integral_add (i1 1) ((i1 I).const_mul I), integral_const_mul, key, key]; ring
    _ = _ := by
        rw [← integral_const_mul, ← integral_add (i2 1) ((i2 I).const_mul I)]
        congr 2; ext z; simp only [dbar]; ring

theorem ofReal_norm_sq (w : ℂ) : ENNReal.ofReal (‖w‖ ^ 2) = ‖w‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The unweighted integral over a set on which the weight is bounded from above. -/
theorem lintegral_sq_le_of_weight {u : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s) {C : ℝ}
    (hC : ∀ z ∈ s, ψ z ≤ C) : ∫⁻ z in s, ‖u z‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp C) * ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hs fun z hz => ?_).trans (setLIntegral_le_lintegral s _)
  rw [← ofReal_norm_sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have : 1 ≤ Real.exp C * Real.exp (-ψ z) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hC z hz])
  nlinarith [sq_nonneg ‖u z‖]

theorem locallyIntegrable_of_weight (hψ : Continuous ψ) {u : ℂ → ℂ} (hu : AEStronglyMeasurable u)
    {M : ℝ} (hM : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) ≤ ENNReal.ofReal M) :
    LocallyIntegrable u := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image hψ.continuousOn
  have h1 := lintegral_sq_le_of_weight (u := u) hK.measurableSet (C := C) fun z hz =>
    hC (mem_image_of_mem _ hz)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h2 : MemLp u 2 (volume.restrict K) := by
    rw [memLp_two_iff_integrable_sq_norm hu.restrict]
    refine ⟨(hu.restrict.norm.pow 2), ?_⟩
    simp only [HasFiniteIntegral, eNorm_pow, eNorm_norm]
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hM.trans_lt ENNReal.ofReal_lt_top))
  exact h2.integrable one_le_two

/-- **Hörmander's estimate** for a weight with the basic inequality. -/
theorem exists_entire (hw : HWeight ψ κ) (hh : ContDiff ℝ ∞ h) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∫⁻ z, ENNReal.ofReal (‖dbar h z‖ ^ 2 * (κ z)⁻¹ * Real.exp (-ψ z)) ≤ ENNReal.ofReal M) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∫⁻ z, ENNReal.ofReal (‖h z - f z‖ ^ 2 * Real.exp (-ψ z)) ≤ ENNReal.ofReal M := by
  obtain ⟨u, hu, huM, hu'⟩ := exists_weak_solution hw (continuous_dbar hh) hM0 hM
  have hl := locallyIntegrable_of_weight hw.cont hu huM
  have hlh : LocallyIntegrable h := hh.continuous.locallyIntegrable
  obtain ⟨f, hf, hfe⟩ := weyl (hlh.sub hl) fun γ hγ hs => by
    have c := continuous_dbar hγ
    have s := hasCompactSupport_dbar hs
    simp only [Pi.sub_apply, sub_mul]
    simp only [← smul_eq_mul]
    rw [integral_sub (hlh.integrable_smul_right_of_hasCompactSupport c s)
      (hl.integrable_smul_right_of_hasCompactSupport c s)]
    simp only [smul_eq_mul]
    rw [hu' γ hγ hs, integral_mul_dbar hh hγ hs,
      sub_self]
  refine ⟨f, hf, (lintegral_congr_ae ?_).trans_le huM⟩
  filter_upwards [hfe] with z hz
  rw [← hz, Pi.sub_apply, sub_sub_cancel]

/-- **Hörmander's estimate** for a limit of weights. -/
theorem exists_entire_limit {Ψ : ℕ → ℂ → ℝ} (hw : ∀ n, HWeight (Ψ n) κ)
    (hlim : ∀ᵐ z, Tendsto (fun n => Ψ n z) atTop (𝓝 (ψ z)))
    (hbdd : ∀ k : ℕ, ∃ C : ℝ, ∀ n z, ‖z‖ ≤ k → Ψ n z ≤ C) (hh : ContDiff ℝ ∞ h) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ n, ∫⁻ z, ENNReal.ofReal (‖dbar h z‖ ^ 2 * (κ z)⁻¹ * Real.exp (-Ψ n z)) ≤
      ENNReal.ofReal M) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∫⁻ z, ENNReal.ofReal (‖h z - f z‖ ^ 2 * Real.exp (-ψ z)) ≤ ENNReal.ofReal M := by
  choose f hf hfM using fun n => exists_entire (hw n) hh hM0 (hM n)
  choose C hC using hbdd
  set T : ℕ → ℝ≥0∞ := fun k => 2 * (∫⁻ z in closedBall (0 : ℂ) (k + 1), ‖h z‖ₑ ^ 2) +
    2 * (ENNReal.ofReal (Real.exp (C (k + 1))) * ENNReal.ofReal M)
  have hT : ∀ k, T k < ⊤ := fun k => by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_,
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)⟩
    have := ((hh.continuous.pow 2).locallyIntegrable (μ := volume)).integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) (k + 1))
    simpa [HasFiniteIntegral, eNorm_pow] using this.2
  have hB : ∀ (n k : ℕ) (z : ℂ), ‖z‖ ≤ k → ‖f n z‖ ≤ √(T k).toReal := by
    intro n k z hz
    apply Real.le_sqrt_of_sq_le
    have hsub : ball z 1 ⊆ closedBall (0 : ℂ) (k + 1) := fun w hw' => by
      rw [mem_ball_iff_norm] at hw'
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (w - z) z
      rw [sub_add_cancel] at this; linarith
    have key : ‖f n z‖ₑ ^ 2 ≤ T k := by
      calc ‖f n z‖ₑ ^ 2 ≤ ∫⁻ w in ball z 1, ‖f n w‖ₑ ^ 2 := enorm_sq_le_lintegral (hf n) z
        _ ≤ ∫⁻ w in closedBall (0 : ℂ) (k + 1), ‖f n w‖ₑ ^ 2 := lintegral_mono_set hsub
        _ ≤ ∫⁻ w in closedBall (0 : ℂ) (k + 1), (2 * ‖h w‖ₑ ^ 2 + 2 * ‖h w - f n w‖ₑ ^ 2) := by
          refine lintegral_mono fun w => ?_
          simp only [← ofReal_norm_sq]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : ‖f n w‖ ≤ ‖h w‖ + ‖h w - f n w‖ := by
            simpa using norm_sub_le (h w) (h w - f n w)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖h w‖ - ‖h w - f n w‖)]
        _ ≤ T k := by
          have c := hh.continuous
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
          refine add_le_add le_rfl (mul_le_mul_right ?_ _)
          refine (lintegral_sq_le_of_weight (ψ := Ψ n) measurableSet_closedBall
            (C := C (k + 1)) fun w hw' => hC _ n w ?_).trans (mul_le_mul_right (hfM n) _)
          rw [mem_closedBall_zero_iff] at hw'
          exact_mod_cast hw'
    have := ENNReal.toReal_mono (hT k).ne key
    simpa using this
  obtain ⟨g, hg, φ, hφ, hloc⟩ := montel hf hB
  refine ⟨g, hg, ?_⟩
  have hcΨ := fun n => (hw n).cont
  have hch := hh.continuous
  calc ∫⁻ z, ENNReal.ofReal (‖h z - g z‖ ^ 2 * Real.exp (-ψ z))
      = ∫⁻ z, liminf (fun n => ENNReal.ofReal (‖h z - f (φ n) z‖ ^ 2 *
          Real.exp (-Ψ (φ n) z))) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with z hz
        refine (Tendsto.liminf_eq ?_).symm
        refine ENNReal.tendsto_ofReal ?_
        have h1 := (tendstoLocallyUniformlyOn_univ.2 hloc).tendsto_at (mem_univ z)
        have h2 := hz.comp hφ.tendsto_atTop
        exact ((tendsto_const_nhds.sub h1).norm.pow 2).mul
          ((Real.continuous_exp.tendsto _).comp h2.neg)
    _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (‖h z - f (φ n) z‖ ^ 2 *
          Real.exp (-Ψ (φ n) z))) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have := (hf (φ n)).continuous
        have := hcΨ (φ n)
        exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
    _ ≤ ENNReal.ofReal M := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hfM _)

end Hormander

end HalfLine
