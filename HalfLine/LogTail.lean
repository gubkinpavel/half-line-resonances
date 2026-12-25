module

public import HalfLine.LogPhase

/-!
# The branch of `log F` on the real line

For `F` with (2.1) and without zeros in the closed upper half-plane, `F(x) = exp(-∫_x^∞ F'/F)`, and
`x log F(x) - ib ∈ L²(ℝ)`, see Section 3.2 of the manuscript.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- An antiderivative of a continuous integrable function. -/
theorem hasDerivAt_integral_Iic {u : ℝ → ℂ} (hc : Continuous u) (hi : Integrable u) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in Set.Iic x, u t) (u x) x := by
  have h1 : (fun x => ∫ t in Set.Iic x, u t) = fun x =>
      (∫ t in Set.Iic 0, u t) + ∫ t in (0 : ℝ)..x, u t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]; ring
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

section Generic

variable {F : ℂ → ℂ} {b L : ℝ}

/-- `F - 1 = O(1/|x|)` on the real line, including a neighbourhood of zero. -/
theorem one_add_mul_norm_sub_one_le (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) :
    ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) * ‖F x - 1‖ ≤ C := by
  obtain ⟨C₂, h2, hC₂⟩ := norm_sub_one_le_of_pw hL h
  obtain ⟨M, hM⟩ := norm_le_of_pw hL dF.continuous h
  refine ⟨M + 1 + C₂, fun x => ?_⟩
  have h3 := hC₂ x
  have h4 := hM x
  simp only [ofReal_im, neg_zero, max_self, mul_zero, Real.exp_zero, mul_one, norm_real,
    Real.norm_eq_abs] at h3 h4
  have h5 := norm_sub_le (F x) 1
  rw [norm_one] at h5
  linarith

/-- The branch of `log F` vanishing at infinity. -/
theorem exp_integral_logDeriv (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0)
    (x : ℝ) : F x = cexp (∫ t : ℝ in Set.Iic x, deriv F t / F t) := by
  have hc := continuous_logDeriv_real dF h0
  have hi := integrable_logDeriv hL dF h h0
  set Λ : ℝ → ℂ := fun x => ∫ t : ℝ in Set.Iic x, deriv F t / F t
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F x * cexp (-Λ x)) 0 x := fun x => by
    have h2 := (dF x).hasDerivAt.comp_ofReal
    refine (h2.fun_mul (hasDerivAt_integral_Iic hc hi x).fun_neg.cexp).congr_deriv ?_
    have := h0 x (by simp); field_simp; ring
  have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt) fun x => (h1 x).deriv
  have h3 : Tendsto (fun x : ℝ => F x * cexp (-Λ x)) atBot (𝓝 (1 * cexp (-0))) := by
    refine Tendsto.mul ?_ ((continuous_exp.tendsto _).comp
      (tendsto_integral_Iic_zero tendsto_id).neg)
    obtain ⟨C, hC⟩ := one_add_mul_norm_sub_one_le hL dF h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun x : ℝ => C / (1 + |x|)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_abs_atBot_atTop)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h4
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hC x
  have h4 : F x * cexp (-Λ x) = 1 := by
    have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y => h2 x y) h3
    rw [h5]; simp
  calc F x = F x * cexp (-Λ x) * cexp (Λ x) := by rw [mul_assoc, ← exp_add]; simp
    _ = _ := by rw [h4, one_mul]

/-- `log F = O(1/|x|)`. -/
theorem norm_log_le (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) * ‖∫ t : ℝ in Set.Iic x, deriv F t / F t‖ ≤ C := by
  have hc := continuous_logDeriv_real dF h0
  have hi := integrable_logDeriv hL dF h h0
  have hexp := exp_integral_logDeriv hL dF h h0
  have hneg : ∀ x : ℝ, ∫ t : ℝ in Set.Iic x, deriv F t / F t =
      -∫ t : ℝ in Set.Ioi x, deriv F t / F t := fun x => by
    have := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
    rw [integral_logDeriv_eq_zero hL dF h h0] at this
    exact eq_neg_of_add_eq_zero_left this
  set Λ : ℝ → ℂ := fun x => ∫ t : ℝ in Set.Iic x, deriv F t / F t
  have hΛ : Continuous Λ := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_integral_Iic hc hi x).continuousAt
  have h1 : Tendsto (fun x => ‖Λ x‖) atBot (𝓝 0) := by
    simpa using (tendsto_integral_Iic_zero (f := fun t : ℝ => deriv F t / F t) tendsto_id).norm
  have h2 : Tendsto (fun x => ‖Λ x‖) atTop (𝓝 0) := by
    simp only [hneg, Λ, norm_neg]
    simpa using (tendsto_integral_Ioi_zero (f := fun t : ℝ => deriv F t / F t) tendsto_id).norm
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    (f := fun x => ((1 + |x| : ℝ) : ℂ) * Λ x) (by fun_prop)
  obtain ⟨C, hC⟩ := one_add_mul_norm_sub_one_le hL dF h
  have h3 : ∀ x, ‖Λ x‖ ≤ 1 / 2 → (1 + |x|) * ‖Λ x‖ ≤ 2 * C := fun x hx => by
    have h4 := norm_exp_sub_one_sub_id_le (x := Λ x) (by linarith)
    rw [← hexp x] at h4
    have h5 : ‖Λ x‖ ≤ ‖F x - 1‖ + ‖F x - 1 - Λ x‖ := by
      have := norm_sub_le (F x - 1) (F x - 1 - Λ x)
      rwa [sub_sub_cancel] at this
    have h6 : ‖Λ x‖ ≤ 2 * ‖F x - 1‖ := by nlinarith [norm_nonneg (Λ x)]
    calc _ ≤ (1 + |x|) * (2 * ‖F x - 1‖) := by gcongr
      _ = 2 * ((1 + |x|) * ‖F x - 1‖) := by ring
      _ ≤ _ := by gcongr; exact hC x
  refine ⟨max M (2 * C), fun x => ?_⟩
  rcases le_total x A with hx | hx
  · exact (h3 x (hA x hx)).trans (le_max_right _ _)
  rcases le_total B x with hx' | hx'
  · exact (h3 x (hB x hx')).trans (le_max_right _ _)
  · have := hM x ⟨hx, hx'⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)

/-- `x log F(x) - ib ∈ L²(ℝ)`. -/
theorem memLp_log (hL : 0 ≤ L) (dF : Differentiable ℂ F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) :
    MemLp (fun x : ℝ => (x : ℂ) * (-∫ t : ℝ in Set.Ioi x, deriv F t / F t) - I * b) 2 := by
  have hc := continuous_logDeriv_real dF h0
  have hi := integrable_logDeriv hL dF h h0
  have hexp := exp_integral_logDeriv hL dF h h0
  obtain ⟨C, hC⟩ := norm_log_le hL dF h h0
  have hneg : ∀ x : ℝ, -∫ t : ℝ in Set.Ioi x, deriv F t / F t =
      ∫ t : ℝ in Set.Iic x, deriv F t / F t := fun x => by
    have := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
    rw [integral_logDeriv_eq_zero hL dF h h0] at this
    exact (eq_neg_of_add_eq_zero_left this).symm
  simp only [hneg]
  set Λ : ℝ → ℂ := fun x => ∫ t : ℝ in Set.Iic x, deriv F t / F t
  have hΛ : Continuous Λ := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_integral_Iic hc hi x).continuousAt
  have cF := dF.continuous
  have h1 : MemLp (fun x : ℝ => (x : ℂ) * (F x - 1 - Λ x)) 2 := by
    refine memLp_two_of_le_inv (by fun_prop) (C := C ^ 2 * Real.exp C) fun x => ?_
    have h2 := norm_exp_sub_sum_le_norm_mul_exp (Λ x) 2
    rw [← hexp x] at h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, div_one, zero_add, mul_one] at h2
    rw [← sub_sub] at h2
    have h3 := hC x
    have h4 : 0 ≤ (1 + |x|) * ‖Λ x‖ := by positivity
    have h5 : ‖Λ x‖ ≤ C := (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [abs_nonneg x])).trans h3
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc (1 + |x|) * (|x| * ‖F x - 1 - Λ x‖)
        ≤ (1 + |x|) * ((1 + |x|) * (‖Λ x‖ ^ 2 * Real.exp C)) := by
          gcongr
          · linarith
          · exact h2.trans (by gcongr)
      _ = ((1 + |x|) * ‖Λ x‖) ^ 2 * Real.exp C := by ring
      _ ≤ _ := by gcongr
  refine ((h.memLp hL).sub h1).ae_eq (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]; ring

end Generic

end HalfLine
