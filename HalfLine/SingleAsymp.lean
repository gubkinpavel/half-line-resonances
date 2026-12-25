module

public import HalfLine.Single

/-!
# Proposition 6.2 in terms of `Re z_n`

The form of Proposition 6.2 used in the examples: `-Im z_n = ½ L_n + ½ log L_n + o(1)`, where
`L_n = log (a_n / d_n)`, and `log Re z_n = log a_n + o(1)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- If `x_n - a_n` converges and `a_n → ∞`, then `log x_n - log a_n → 0`. -/
theorem tendsto_log_sub_log {x a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop atTop)
    (hx : Tendsto (fun n => x n - a n) atTop (𝓝 c)) :
    Tendsto x atTop atTop ∧ Tendsto (fun n => Real.log (x n) - Real.log (a n)) atTop (𝓝 0) := by
  have hxt : Tendsto x atTop atTop := by
    simpa using hx.add_atTop ha
  refine ⟨hxt, ?_⟩
  have h1 : Tendsto (fun n => 1 + (x n - a n) / a n) atTop (𝓝 1) := by
    simpa using (hx.div_atTop ha).const_add 1
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, hxt.eventually_gt_atTop 0] with n h3 h4
  simp only [Function.comp_apply]
  rw [← Real.log_div h4.ne' h3.ne']
  congr 1
  field_simp
  ring

/-- The equation `e^{2Y} / Y = r` has a solution `Y > 1/2` if `r > 2e`. -/
theorem exists_depth {r : ℝ} (hr : 6 < r) : ∃ Y : ℝ, 1 / 2 < Y ∧ Real.exp (2 * Y) / Y = r := by
  have hc : ContinuousOn (fun Y : ℝ => Real.exp (2 * Y) / Y) (Icc (1 / 2) r) := by
    refine ContinuousOn.div (by fun_prop) continuousOn_id fun Y hY => ?_
    exact ne_of_gt (lt_of_lt_of_le one_half_pos hY.1)
  obtain ⟨Y, hY, h⟩ := intermediate_value_Ioo (by linarith : 1 / 2 ≤ r) hc
    (show r ∈ Ioo _ _ by
      constructor
      · have := Real.exp_one_lt_d9
        norm_num
        linarith
      · have h1 := Real.quadratic_le_exp_of_nonneg (x := 2 * r) (by linarith)
        rw [lt_div_iff₀ (by linarith)]
        nlinarith)
  exact ⟨Y, hY.1, h⟩

theorem pertB_re' (m : ℕ) (Y : ℝ) : (pertB m Y).re = Real.pi * m - Real.pi / 4 := by
  simpa using pertB_re m Y 0

theorem pertB_im' (m : ℕ) (Y : ℝ) : (pertB m Y).im = -Y := by
  simpa using pertB_im m Y 0

/-- Proposition 6.2 in terms of `Re z_n`. -/
theorem single_asymp (k : ℕ → ℕ) (d : ℕ → ℝ) (hk0 : 4 ≤ k 0) (hk : ∀ n, 2 * k n ≤ k (n + 1))
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd2 : Summable fun n => d n ^ 2)
    (hgrow : Tendsto (fun n => Real.pi * k n * d n / Real.log (Real.pi * k n) ^ 2)
      atTop atTop) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧
      ∃ z : ℕ → ℂ, (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧
        Tendsto (fun n => (z n).re) atTop atTop ∧
        Tendsto (fun n => Real.log (z n).re - Real.log (Real.pi * k n)) atTop (𝓝 0) ∧
        Tendsto (fun n => -(z n).im - (1 / 2 * Real.log (Real.pi * k n / d n) +
          1 / 2 * Real.log (Real.log (Real.pi * k n / d n)))) atTop (𝓝 0) := by
  have hr : ∀ n, 6 < 2 * (Real.pi * k n) / d n := fun n => by
    have h1 := lac_pole_ge hk0 hk n
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [lt_div_iff₀ (hd n).1]
    linarith [(hd n).2]
  choose Y hY using fun n => exists_depth (hr n)
  obtain ⟨q, hq, hE, hℓ, -, hYa, z, hz1, hz2⟩ := single_main k d Y hk0 hk hd hd2 hgrow hY
  have hsub : ∀ n, z n - (Real.pi * k n - Real.pi / 4 - I * Y n) = z n - pertB (k n) (Y n) :=
    fun n => by rw [pertB]
  simp_rw [hsub] at hz2
  have hre : Tendsto (fun n => (z n).re - Real.pi * k n) atTop (𝓝 (-(Real.pi / 4))) := by
    have h := ((continuous_re.tendsto 0).comp hz2).add_const (-(Real.pi / 4))
    simp only [Function.comp_def, sub_re, pertB_re', zero_re, zero_add] at h
    convert h using 2
    ring
  have him : Tendsto (fun n => -(z n).im - Y n) atTop (𝓝 0) := by
    have h := ((continuous_im.tendsto 0).comp hz2).neg
    simp only [Function.comp_def, sub_im, pertB_im', zero_im, neg_zero] at h
    convert h using 2
    ring
  obtain ⟨h1, h2⟩ := tendsto_log_sub_log (tendsto_lac_pole hk0 hk) hre
  refine ⟨q, hq, hE, hℓ, z, hz1, h1, h2, ?_⟩
  have h3 := him.add hYa
  rw [add_zero] at h3
  convert h3 using 2
  ring

end HalfLine
