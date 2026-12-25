module

public import HalfLine.SingleAsymp

/-!
# The first example after Proposition 6.2

`a_n = π 2^{n+1}`, `d_n = θ a_n^{-2θ} log a_n`, `0 < θ < 1/2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The coefficient `θ a^{-2θ} log a` as a function of `t = log a`. -/
def powD (θ t : ℝ) : ℝ := θ * t * Real.exp (-(2 * θ * t))

theorem powD_pos {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) : 0 < powD θ t := by
  unfold powD; positivity

theorem powD_le_one {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) : powD θ t ≤ 1 := by
  have h1 := Real.add_one_le_exp (2 * θ * t)
  have h2 : 0 < θ * t := by positivity
  rw [powD, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith

theorem powD_sq_le {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    powD θ t ^ 2 ≤ Real.exp (-(2 * θ * t)) := by
  have h2 : 0 < θ * t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 2 * θ * t) (by positivity)
  have h3 : (θ * t) ^ 2 * Real.exp (-(2 * θ * t)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith
  calc powD θ t ^ 2 = (θ * t) ^ 2 * Real.exp (-(2 * θ * t)) * Real.exp (-(2 * θ * t)) := by
        rw [powD]; ring
    _ ≤ 1 * Real.exp (-(2 * θ * t)) := by gcongr
    _ = _ := one_mul _

/-- The hypothesis `a d / (log a)² → ∞`. -/
theorem tendsto_powD_growth {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    Tendsto (fun t => Real.exp t * powD θ t / t ^ 2) atTop atTop := by
  have hb : 0 < 1 - 2 * θ := by linarith
  have h1 := ((Real.tendsto_exp_div_pow_atTop 1).comp
    (tendsto_id.const_mul_atTop hb)).const_mul_atTop (mul_pos hθ hb)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : Real.exp ((1 - 2 * θ) * t) = Real.exp t * Real.exp (-(2 * θ * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Function.comp_apply, id]
  rw [h2, powD]
  have h3 : 1 - θ * 2 ≠ 0 := by linarith
  field_simp

/-- `½ L + ½ log L`, `L = log (a / d)`, in the first example. -/
theorem tendsto_powD_depth {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t => 1 / 2 * (t - Real.log (powD θ t)) +
      1 / 2 * Real.log (t - Real.log (powD θ t)) -
      ((1 / 2 + θ) * t + 1 / 2 * Real.log ((1 + 2 * θ) / θ))) atTop (𝓝 0) := by
  have hL : ∀ t, 0 < t → t - Real.log (powD θ t) =
      (1 + 2 * θ) * t - Real.log t - Real.log θ := by
    intro t ht
    rw [powD, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hθ.ne' ht.ne']
    ring
  have h1 : Tendsto (fun t => (1 + 2 * θ) - Real.log t / t - Real.log θ / t) atTop
      (𝓝 (1 + 2 * θ)) := by
    have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Tendsto (fun t : ℝ => Real.log θ / t) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    simpa using (h2.const_sub (1 + 2 * θ)).sub h3
  have h0 : 0 < 1 + 2 * θ := by linarith
  have h4 := (((Real.continuousAt_log h0.ne').tendsto.comp h1).sub_const
    (Real.log (1 + 2 * θ))).const_mul (1 / 2)
  rw [sub_self, mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds h0)] with t ht ht2
  have h5 : (1 + 2 * θ) * t - Real.log t - Real.log θ =
      t * ((1 + 2 * θ) - Real.log t / t - Real.log θ / t) := by
    field_simp
  simp only [Function.comp_apply]
  rw [hL t ht, h5, Real.log_mul ht.ne' ht2.ne', ← h5, Real.log_div h0.ne' hθ.ne']
  ring

/-- The first example after **Proposition 6.2**: resonances with
`-Im z = (½ + θ) log Re z + ½ log((1+2θ)/θ) + o(1)`. -/
theorem example_power_main (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧ Tendsto (fun n => (z n).re) atTop atTop ∧
      Tendsto (fun n => -(z n).im - ((1 / 2 + θ) * Real.log (z n).re +
        1 / 2 * Real.log ((1 + 2 * θ) / θ))) atTop (𝓝 0) := by
  set k : ℕ → ℕ := fun n => 2 ^ (n + 2) with hk
  have hk0 : 4 ≤ k 0 := by simp [hk]
  have hk2 : ∀ n, 2 * k n ≤ k (n + 1) := fun n => by simp only [hk]; rw [pow_succ 2 (n + 2)]; omega
  have ha := tendsto_lac_pole hk0 hk2
  have ha0 : ∀ n, 0 < Real.pi * k n := fun n =>
    lt_of_lt_of_le (by positivity) (lac_pole_ge hk0 hk2 n)
  set t : ℕ → ℝ := fun n => Real.log (Real.pi * k n) with ht
  have htt : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp ha
  have hexp : ∀ n, Real.exp (t n) = Real.pi * k n := fun n => Real.exp_log (ha0 n)
  have ht1 : ∀ n : ℕ, (n + 1 : ℝ) ≤ 2 * t n := fun n => lac_index_le hk0 hk2 n
  have ht0 : ∀ n, 0 < t n := fun n => by
    have h1 : (0 : ℝ) ≤ n := by positivity
    linarith [ht1 n]
  have hd : ∀ n, 0 < powD θ (t n) ∧ powD θ (t n) ≤ 1 := fun n =>
    ⟨powD_pos hθ (ht0 n), powD_le_one hθ (ht0 n)⟩
  have hd2 : Summable fun n => powD θ (t n) ^ 2 := by
    have h1 := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hθ)
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h1
    refine (powD_sq_le hθ (ht0 n)).trans (Real.exp_le_exp.2 ?_)
    nlinarith [ht1 n]
  have hgrow : Tendsto (fun n => Real.pi * k n * powD θ (t n) / Real.log (Real.pi * k n) ^ 2)
      atTop atTop := by
    refine ((tendsto_powD_growth hθ hθ').comp htt).congr fun n => ?_
    simp only [Function.comp_apply, hexp]
    rfl
  obtain ⟨q, hq, hE, hℓ, z, hz1, hz2, hz3, hz4⟩ := single_asymp k _ hk0 hk2 hd hd2 hgrow
  refine ⟨q, hq, hE, hℓ, z, hz1, hz2, ?_⟩
  have h1 := (hz4.add ((tendsto_powD_depth hθ).comp htt)).sub (hz3.const_mul (1 / 2 + θ))
  rw [mul_zero, sub_zero, add_zero] at h1
  refine h1.congr fun n => ?_
  have h2 : Real.log (Real.pi * k n / powD θ (t n)) = t n - Real.log (powD θ (t n)) :=
    Real.log_div (ha0 n).ne' (hd n).1.ne'
  simp only [Function.comp_apply]
  rw [h2]
  ring

end HalfLine
