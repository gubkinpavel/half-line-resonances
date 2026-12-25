module

public import HalfLine.JostInner
public import HalfLine.ContourShift

/-!
# The logarithm of a Jost function on the real line

Let `F` satisfy (2.1) and have no zeros in the closed upper half-plane. The branch of `log F` which
tends to zero at infinity is `-∫_x^∞ F'/F` on the real line; it tends to zero at `-∞` as well, because
`∫_ℝ F'/F = 0` by Cauchy's theorem in the upper half-plane. We prove that `√(1+x²) F'/F ∈ L²` and
`x log F(x) - ib ∈ L²`, as in Section 3.2 of the manuscript.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- A continuous function bounded by `C/(1+|x|)` is square integrable. -/
theorem memLp_two_of_le_inv {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (h : ∀ x, (1 + |x|) * ‖f x‖ ≤ C) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 := h x
  have h2 : 0 ≤ (1 + |x|) * ‖f x‖ := by positivity
  calc ‖f x‖ ^ 2 * (1 + x ^ 2) ≤ ‖f x‖ ^ 2 * (1 + |x|) ^ 2 := by
        gcongr; nlinarith [abs_nonneg x, sq_abs x]
    _ = ((1 + |x|) * ‖f x‖) ^ 2 := by ring
    _ ≤ C ^ 2 := by gcongr

section Generic

variable {F : ℂ → ℂ} {b L : ℝ}

/-- `F'(z) = O(1/z)` in the closed upper half-plane. -/
theorem norm_deriv_le_of_pw (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im → (1 + ‖z‖) * ‖deriv F z‖ ≤ C := by
  obtain ⟨C₁, h1, hC₁⟩ := (h.deriv hL).norm_le hL
  obtain ⟨C₂, h2, hC₂⟩ := norm_sub_one_le_of_pw hL h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    dF.deriv.continuous.continuousOn
  have hd : ∀ z, deriv (fun z => z * (F z - 1) - I * b) z = F z - 1 + z * deriv F z := fun z => by
    have := (((hasDerivAt_id z).fun_mul ((dF z).hasDerivAt.sub_const 1)).sub_const (I * b)).deriv
    simpa using this
  refine ⟨2 * |M| + 2 * (C₁ + C₂), by positivity, fun z hz => ?_⟩
  rcases le_total ‖z‖ 1 with h3 | h3
  · have h4 := (hM z (by simpa using h3)).trans (le_abs_self M)
    nlinarith [norm_nonneg (deriv F z), norm_nonneg z]
  · have h4 := hC₁ z
    have h5 := hC₂ z
    rw [max_eq_left (by nlinarith), hd] at h4
    rw [max_eq_left (by linarith)] at h5
    simp only [neg_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h4 h5
    have h6 : ‖F z - 1‖ ≤ C₂ := (le_mul_of_one_le_left (norm_nonneg _) h3).trans h5
    have h7 : ‖z‖ * ‖deriv F z‖ ≤ C₁ + C₂ := by
      rw [← norm_mul, show z * deriv F z = F z - 1 + z * deriv F z - (F z - 1) by ring]
      exact (norm_sub_le _ _).trans (add_le_add h4 h6)
    nlinarith [norm_nonneg (deriv F z), abs_nonneg M]

/-- `F'/F = O(1/z)` in the closed upper half-plane. -/
theorem norm_logDeriv_le_of_pw (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im → (1 + ‖z‖) * ‖deriv F z / F z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := norm_deriv_le_of_pw hL dF h
  obtain ⟨c, hc0, hc⟩ := le_norm_of_pw hL dF.continuous h h0
  refine ⟨C / c, by positivity, fun z hz => ?_⟩
  rw [norm_div, mul_div_assoc']
  gcongr
  exacts [hC z hz, hc z hz]

theorem continuous_logDeriv_real (dF : Differentiable ℂ F) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    Continuous fun x : ℝ => deriv F x / F x := by
  have h1 := dF.deriv.continuous
  have h2 := dF.continuous
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => h0 x (by simp)

/-- `√(1+x²) F'/F ∈ L²`. -/
theorem memLp_logDeriv (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    MemLp (fun x : ℝ => (√(1 + x ^ 2) : ℂ) * (deriv F x / F x)) 2 := by
  obtain ⟨c, hc0, hc⟩ := le_norm_of_pw hL dF.continuous h h0
  obtain ⟨C, -, hC⟩ := norm_deriv_le_of_pw hL dF h
  obtain ⟨C₂, h2, hC₂⟩ := norm_sub_one_le_of_pw hL h
  obtain ⟨M, hM⟩ := norm_le_of_pw hL dF.continuous h
  have c1 := dF.continuous
  have c2 := dF.deriv.continuous
  have m1 : MemLp (fun x : ℝ => deriv F x) 2 := memLp_two_of_le_inv (by fun_prop) (C := C)
    fun x => by simpa using hC x (by simp)
  have m2 : MemLp (fun x : ℝ => F x - 1) 2 := by
    refine memLp_two_of_le_inv (by fun_prop) (C := M + 1 + C₂) fun x => ?_
    have h3 := hC₂ x
    have h4 := hM x
    simp only [ofReal_im, neg_zero, max_self, mul_zero, Real.exp_zero, mul_one, norm_real,
      Real.norm_eq_abs] at h3 h4
    have h5 := norm_sub_le (F x) 1
    rw [norm_one] at h5
    linarith
  have m3 : MemLp (fun x : ℝ => (x : ℂ) * deriv F x) 2 := by
    refine (((h.deriv hL).memLp hL).sub m2).ae_eq (Eventually.of_forall fun x => ?_)
    have := (((hasDerivAt_id (x : ℂ)).fun_mul ((dF x).hasDerivAt.sub_const 1)).sub_const
      (I * b)).deriv
    simp only [id_eq, one_mul] at this
    simp only [Pi.sub_apply]
    rw [this]; ring
  refine ((m1.norm.add m3.norm).const_mul c⁻¹).of_le
    ((by fun_prop : Continuous fun x : ℝ => (√(1 + x ^ 2) : ℂ)).mul
      (continuous_logDeriv_real dF h0)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h3 : √(1 + x ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x, sq_abs x]
  have h4 : 0 < ‖F x‖ := norm_pos_iff.2 (h0 x (by simp))
  simp only [Pi.add_apply, norm_mul, norm_div, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (inv_pos.2 hc0),
    abs_of_nonneg (by positivity : 0 ≤ ‖deriv F x‖ + |x| * ‖deriv F x‖)]
  calc √(1 + x ^ 2) * (‖deriv F x‖ / ‖F x‖) ≤ (1 + |x|) * (‖deriv F x‖ / c) := by
        gcongr; exact hc x (by simp)
    _ = _ := by field_simp

/-- `F'/F ∈ L¹`. -/
theorem integrable_logDeriv (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    Integrable fun x : ℝ => deriv F x / F x := by
  have h1 : MemLp (fun x : ℝ => ((√(1 + x ^ 2))⁻¹ : ℂ)) 2 := by
    have hc : Continuous fun x : ℝ => ((√(1 + x ^ 2))⁻¹ : ℂ) := by
      refine Continuous.inv₀ (by fun_prop) fun x => ?_
      exact ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_inv, norm_real, inv_pow, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
  refine (h1.integrable_mul (memLp_logDeriv hL dF h h0)).congr (Eventually.of_forall fun x => ?_)
  have : (√(1 + x ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  simp only [Pi.mul_apply]
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]

/-- `∫_ℝ F'/F = 0`, since `F` has no zeros in the closed upper half-plane. -/
theorem integral_logDeriv_eq_zero (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    ∫ x : ℝ, deriv F x / F x = 0 := by
  obtain ⟨C, hC0, hC⟩ := norm_logDeriv_le_of_pw hL dF h h0
  have hn : ∀ n : ℕ, ∀ z : ℂ, 0 ≤ z.im → (1 + ‖z‖) ≤ 2 * ‖z + (n + 1 : ℕ) * I‖ ∧
      ((n + 1 : ℕ) : ℝ) ≤ ‖z + (n + 1 : ℕ) * I‖ := fun n z hz => by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ‖z + (n + 1 : ℕ) * I‖ := by
      have := (le_abs_self _).trans (abs_im_le_norm (z + (n + 1 : ℕ) * I))
      simp only [add_im, mul_im, natCast_re, natCast_im, I_re, I_im] at this
      linarith
    have h2 : ‖z‖ ≤ ‖z + (n + 1 : ℕ) * I‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [add_im, mul_im, natCast_re, natCast_im, I_re, I_im, add_re, mul_re]
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hz this]
    have h3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    exact ⟨by linarith, h1⟩
  have hne : ∀ n : ℕ, ∀ z : ℂ, 0 ≤ z.im → z + (n + 1 : ℕ) * I ≠ 0 := fun n z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hn n z hz).2)
  have h1 : ∀ n : ℕ, ∫ x : ℝ, deriv F x / F x * ((n + 1 : ℕ) * I / (x + (n + 1 : ℕ) * I)) = 0 := by
    intro n
    have hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ
        (fun z => deriv F z / F z * ((n + 1 : ℕ) * I / (z + (n + 1 : ℕ) * I))) z := fun z hz => by
      have h2 := h0 z hz
      have h3 := hne n z hz
      have h4 := dF.deriv z
      have h5 := dF z
      fun_prop (disch := assumption)
    have h2 := integral_line_eq_zero (Y := 0) (C := C * (2 * (n + 1 : ℕ)))
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (le_of_lt hz)).differentiableWithinAt) fun z hz => ?_
    · simpa only [ln_zero] using h2
    · have h3 := hn n z hz
      have h4 := hC z hz
      have h5 : 0 < 1 + ‖z‖ := by positivity
      have h6 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have h7 : 0 < ‖z + (n + 1 : ℕ) * I‖ := by linarith [h3.1]
      rw [norm_mul, norm_div ((n + 1 : ℕ) * I), norm_mul, norm_I, mul_one, norm_natCast, sub_zero,
        add_assoc, h6, le_div_iff₀ (by positivity)]
      calc _ ≤ ‖deriv F z / F z‖ * (((n + 1 : ℕ) : ℝ) / ((1 + ‖z‖) / 2)) * (1 + ‖z‖) ^ 2 := by
            gcongr
            · linarith [h3.1]
            · nlinarith [norm_nonneg z]
        _ = ((1 + ‖z‖) * ‖deriv F z / F z‖) * (2 * ((n + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := by gcongr
  have hint := integrable_logDeriv hL dF h h0
  have h2 : Tendsto (fun n : ℕ => ∫ x : ℝ, deriv F x / F x *
      ((n + 1 : ℕ) * I / (x + (n + 1 : ℕ) * I))) atTop (𝓝 (∫ x : ℝ, deriv F x / F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => ‖deriv F x / F x‖) (fun n => ?_)
      hint.norm (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine ((continuous_logDeriv_real dF h0).mul (Continuous.div (by fun_prop) (by fun_prop)
        fun x => ?_)).aestronglyMeasurable
      exact hne n x (by simp)
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_div, norm_mul, norm_I, mul_one, norm_natCast]
      exact div_le_one_of_le₀ (hn n x (by simp)).2 (norm_nonneg _)
    · have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) * I / (x + (n + 1 : ℕ) * I) : ℂ)) atTop
          (𝓝 1) := by
        have h4 : Tendsto (fun n : ℕ => (x : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat (x : ℂ)).comp (tendsto_add_atTop_nat 1)
        have h5 : Tendsto (fun n : ℕ => I / ((x : ℂ) / ((n + 1 : ℕ) : ℂ) + I)) atTop
            (𝓝 (I / (0 + I))) := tendsto_const_nhds.div (h4.add_const I) (by simp)
        rw [zero_add, div_self I_ne_zero] at h5
        refine h5.congr fun n => ?_
        have h6 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        have h7 := hne n x (by simp)
        rw [div_add' _ _ _ h6, div_div_eq_mul_div, mul_comm I ((n + 1 : ℕ) : ℂ),
          mul_comm ((n + 1 : ℕ) : ℂ) I]
      simpa using h3.const_mul (deriv F x / F x)
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => (h1 n).symm)

end Generic

end HalfLine
