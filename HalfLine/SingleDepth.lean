module

public import Mathlib

/-!
# The depth of an isolated resonance

The solution `Y > 1/2` of `e^{2Y} / Y = 2a/d` satisfies
`Y = ½ log (a/d) + ½ log log (a/d) + o(1)` as `a/d → ∞`, formula (6.9).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace HalfLine

theorem depth_eq {a d Y : ℝ} (ha : 0 < a) (hd : 0 < d) (hY : 1 / 2 < Y)
    (h : Real.exp (2 * Y) / Y = 2 * a / d) : 2 * Y = Real.log (a / d) + Real.log (2 * Y) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Real.exp (2 * Y) = a / d * (2 * Y) := by
    rw [div_eq_iff hY0.ne'] at h
    rw [h]; ring
  rw [← Real.log_mul (by positivity) (by positivity), ← h1, Real.log_exp]

/-- `Y ≤ log (a/d) ≤ 2Y`. -/
theorem depth_bounds {a d Y : ℝ} (ha : 0 < a) (hd : 0 < d) (hY : 1 / 2 < Y)
    (h : Real.exp (2 * Y) / Y = 2 * a / d) :
    Y ≤ Real.log (a / d) ∧ Real.log (a / d) ≤ 2 * Y := by
  have h1 := depth_eq ha hd hY h
  have h2 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h3 : Real.log (2 * Y) ≤ Y := by
    have h4 : Real.log Y ≤ Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h5 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith
  constructor <;> linarith

variable {a d Y : ℕ → ℝ}

theorem tendsto_log_ratio (ha : Tendsto a atTop atTop) (hd : ∀ n, 0 < d n ∧ d n ≤ 1) :
    Tendsto (fun n => Real.log (a n / d n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_log_atTop.comp ha)
  filter_upwards [ha.eventually_gt_atTop 0] with n hn
  exact Real.log_le_log hn (le_div_self hn.le (hd n).1 (hd n).2)

theorem tendsto_depth (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop atTop)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * a n / d n) :
    Tendsto Y atTop atTop := by
  have h := (tendsto_log_ratio ha hd).atTop_div_const (two_pos)
  refine tendsto_atTop_mono (fun n => ?_) h
  linarith [(depth_bounds (ha0 n) (hd n).1 (hY n).1 (hY n).2).2]

/-- (6.9). -/
theorem depth_asymp (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop atTop)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * a n / d n) :
    Tendsto (fun n => Y n - (1 / 2 * Real.log (a n / d n) +
      1 / 2 * Real.log (Real.log (a n / d n)))) atTop (𝓝 0) := by
  have hL := tendsto_log_ratio ha hd
  have hYt := tendsto_depth ha0 ha hd hY
  have h2Y : Tendsto (fun n => 2 * Y n) atTop atTop := hYt.const_mul_atTop two_pos
  -- `2Y/L = 1 + log(2Y)/L → 1`
  have h1 : Tendsto (fun n => Real.log (2 * Y n) / (2 * Y n)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h2Y
    exact this
  have h2 : Tendsto (fun n => 2 * Y n / Real.log (a n / d n)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n => Real.log (2 * Y n) / Real.log (a n / d n)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using h1.const_mul 2)
      · filter_upwards [hL.eventually_gt_atTop 0] with n hn
        exact div_nonneg (Real.log_nonneg (by linarith [(hY n).1])) hn.le
      · filter_upwards [hL.eventually_gt_atTop 0] with n hn
        have h4 := depth_bounds (ha0 n) (hd n).1 (hY n).1 (hY n).2
        have h5 : 0 < Y n := by linarith [(hY n).1]
        have h6 : 0 ≤ Real.log (2 * Y n) := Real.log_nonneg (by linarith [(hY n).1])
        rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
        exact div_le_div_of_nonneg_left h6 h5 h4.1
    have h4 : Tendsto (fun n => 1 + Real.log (2 * Y n) / Real.log (a n / d n)) atTop (𝓝 1) := by
      simpa using h3.const_add 1
    refine h4.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [depth_eq (ha0 n) (hd n).1 (hY n).1 (hY n).2, add_div, div_self hn.ne',
      ← depth_eq (ha0 n) (hd n).1 (hY n).1 (hY n).2]
  have h5 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).const_mul (1 / 2)
  rw [Real.log_one, mul_zero] at h5
  refine h5.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have h6 := depth_eq (ha0 n) (hd n).1 (hY n).1 (hY n).2
  have h7 : 2 * Y n ≠ 0 := by linarith [(hY n).1]
  simp only [Function.comp_apply]
  rw [Real.log_div h7 hn.ne']
  linarith

/-- `Y_n ≤ 2 log a_n` for large `n`. -/
theorem depth_le_log (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop atTop)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1)
    (hgrow : Tendsto (fun n => a n * d n / Real.log (a n) ^ 2) atTop atTop)
    (hY : ∀ n, 1 / 2 < Y n ∧ Real.exp (2 * Y n) / Y n = 2 * a n / d n) :
    ∀ᶠ n in atTop, Y n ≤ 2 * Real.log (a n) := by
  filter_upwards [(Real.tendsto_log_atTop.comp ha).eventually_ge_atTop 1,
    hgrow.eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp_apply] at h1
  have h3 := (depth_bounds (ha0 n) (hd n).1 (hY n).1 (hY n).2).1
  rw [one_le_div (by positivity)] at h2
  have h4 : 1 ≤ a n * d n := by nlinarith
  have h5 := Real.log_nonneg h4
  rw [Real.log_mul (ha0 n).ne' (hd n).1.ne'] at h5
  rw [Real.log_div (ha0 n).ne' (hd n).1.ne'] at h3
  linarith

end HalfLine
