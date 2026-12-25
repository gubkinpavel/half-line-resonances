module

public import HalfLine.SingleAsymp

/-!
# The second example after Proposition 6.2

`a_n = π 2^{2^n}`, `d_n = 1/n`, `n ≥ 1` (numbered from zero below).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The indices `2^{2^{n+1}}` of the poles. -/
def logK (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

theorem logK_zero : 4 ≤ logK 0 := by simp [logK]

theorem logK_succ (n : ℕ) : 2 * logK n ≤ logK (n + 1) := by
  rw [logK, logK, ← pow_succ']
  refine Nat.pow_le_pow_right two_pos ?_
  have h : 0 < 2 ^ (n + 1) := by positivity
  rw [pow_succ 2 (n + 1)]
  omega

theorem log_logK (n : ℕ) :
    Real.log (Real.pi * logK n) = Real.log Real.pi + 2 ^ (n + 1) * Real.log 2 := by
  rw [logK, Real.log_mul Real.pi_ne_zero (by positivity), Nat.cast_pow, Real.log_pow]
  push_cast
  ring

theorem log_logK_bounds (n : ℕ) : 2 ^ n ≤ Real.log (Real.pi * logK n) ∧
    Real.log (Real.pi * logK n) ≤ 2 ^ (n + 2) := by
  rw [log_logK]
  have h0 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h4 : Real.log Real.pi ≤ 2 := by
    rw [Real.log_le_iff_le_exp Real.pi_pos]
    have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    linarith [Real.pi_lt_four]
  rw [pow_succ, pow_add]
  constructor <;> nlinarith

/-- `log n = log log log a_n + O(1)`. -/
theorem log_index_bound {y : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hy : |y - Real.log (Real.log (Real.pi * logK n))| ≤ 1) :
    |Real.log n - Real.log y| ≤ Real.log 4 := by
  obtain ⟨h1, h2⟩ := log_logK_bounds n
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log ((by positivity : (0 : ℝ) < 2 ^ n).trans_le h1) h2
  rw [Real.log_pow] at h3 h4
  push_cast at h4
  have h5 := Real.log_two_gt_d9
  have h6 := Real.log_two_lt_d9
  obtain ⟨h7, h8⟩ := abs_le.1 hy
  have h9 : (n : ℝ) / 4 ≤ y := by nlinarith
  have h10 : y ≤ 4 * n := by nlinarith
  have hy0 : 0 < y := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h11 := Real.log_le_log (by positivity) h9
  have h12 := Real.log_le_log hy0 h10
  rw [Real.log_div hn0.ne' four_ne_zero] at h11
  rw [Real.log_mul four_ne_zero hn0.ne'] at h12
  rw [abs_le]
  constructor <;> linarith

/-- The hypothesis `a d / (log a)² → ∞`. -/
theorem tendsto_log_growth :
    Tendsto (fun n : ℕ => Real.pi * logK n * (1 / ((n : ℝ) + 1)) /
      Real.log (Real.pi * logK n) ^ 2) atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_lac_pole logK_zero logK_succ)
  have h1 := ((Real.tendsto_exp_div_pow_atTop 3).comp ht).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono (fun n => ?_) h1
  have ha : 0 < Real.pi * logK n :=
    lt_of_lt_of_le (by positivity) (lac_pole_ge logK_zero logK_succ n)
  have h2 := lac_index_le logK_zero logK_succ n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply]
  rw [Real.exp_log ha]
  set t := Real.log (Real.pi * logK n) with htdef
  have ht0 : 0 < t := by linarith
  calc 1 / 2 * (Real.pi * logK n / t ^ 3) = Real.pi * logK n * (1 / (2 * t)) / t ^ 2 := by
        field_simp
    _ ≤ _ := by gcongr

/-- The second example after **Proposition 6.2**: a single potential with resonances at
`-Im z_n = ½ log x_n + ½ log log x_n + ½ log n + o(1)`, where `x_n = Re z_n` and
`log n = log log log x_n + O(1)`. -/
theorem example_log_main :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧ Tendsto (fun n => (z n).re) atTop atTop ∧
      Tendsto (fun n : ℕ => -(z n).im - (1 / 2 * Real.log (z n).re +
        1 / 2 * Real.log (Real.log (z n).re) + 1 / 2 * Real.log n)) atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        |Real.log n - Real.log (Real.log (Real.log (z n).re))| ≤ C := by
  have ha0 : ∀ n, 0 < Real.pi * logK n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge logK_zero logK_succ n)
  have hd : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by positivity)⟩
  have hd2 : Summable fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun n => ?_
    push_cast
    rw [one_div_pow]
  obtain ⟨q, hq, hE, hℓ, z, hz1, hz2, hz3, hz4⟩ :=
    single_asymp logK _ logK_zero logK_succ hd hd2 tendsto_log_growth
  set t : ℕ → ℝ := fun n => Real.log (Real.pi * logK n) with htdef
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_lac_pole logK_zero logK_succ)
  have hloglog : Tendsto (fun n => Real.log (Real.log (z n).re) - Real.log (t n)) atTop (𝓝 0) :=
    (tendsto_log_sub_log ht hz3).2
  refine ⟨q, hq, hE, hℓ, z, hz1, hz2, ?_, Real.log 4, ?_⟩
  · -- `L_n = t_n + log (n + 1)`, `log L_n = log t_n + o(1)`
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - Real.log n) atTop (𝓝 0) :=
      (tendsto_log_sub_log (x := fun n : ℕ => (n : ℝ) + 1) (c := 1) tendsto_natCast_atTop_atTop
        (by simp)).2
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / t n) atTop (𝓝 0) := by
      have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (ht.const_mul_atTop two_pos)).const_mul 2
      rw [mul_zero] at h3
      refine squeeze_zero' ?_ ?_ h3
      · filter_upwards [ht.eventually_gt_atTop 0] with n hn
        exact div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hn.le
      · filter_upwards [ht.eventually_gt_atTop 0] with n hn
        have h4 := Real.log_le_log (by positivity) (lac_index_le logK_zero logK_succ n)
        simp only [Function.comp_apply, id]
        rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
        exact div_le_div_of_nonneg_right h4 hn.le
    have h5 : Tendsto (fun n : ℕ => Real.log (1 + Real.log ((n : ℝ) + 1) / t n)) atTop (𝓝 0) := by
      have h6 := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using h2.const_add 1 : Tendsto (fun n : ℕ => 1 + Real.log ((n : ℝ) + 1) / t n)
          atTop (𝓝 1))
      rw [Real.log_one] at h6
      exact h6
    have h7 := (((hz4.add (h5.const_mul (1 / 2))).add (h1.const_mul (1 / 2))).sub
      (hz3.const_mul (1 / 2))).sub (hloglog.const_mul (1 / 2))
    simp only [mul_zero, add_zero, sub_zero] at h7
    refine h7.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    have h8 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h9 : Real.log (Real.pi * logK n / (1 / ((n : ℝ) + 1))) =
        t n + Real.log ((n : ℝ) + 1) := by
      rw [div_div_eq_mul_div, div_one, Real.log_mul (ha0 n).ne' (by positivity)]
    have h10 : t n + Real.log ((n : ℝ) + 1) = t n * (1 + Real.log ((n : ℝ) + 1) / t n) := by
      field_simp
    have h11 : Real.log (t n + Real.log ((n : ℝ) + 1)) =
        Real.log (t n) + Real.log (1 + Real.log ((n : ℝ) + 1) / t n) := by
      rw [h10, Real.log_mul hn.ne' (by positivity)]
    rw [h9, h11]
    ring
  · filter_upwards [eventually_ge_atTop 4,
      hloglog.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with n hn h1
    rw [dist_zero_right, Real.norm_eq_abs] at h1
    exact log_index_bound hn h1

end HalfLine
