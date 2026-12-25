module

public import HalfLine.PaleyWienerCriterion

/-!
# Multiplication by rational functions

Multiplication by a function `R(z) = 1 + ic/z + O(1/z²)` that cancels its poles by zeros of `F`
preserves (2.1), with `b` replaced by `b + c`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal

namespace HalfLine

theorem memLp_inv_sqrt : MemLp (fun x : ℝ => (√(1 + x ^ 2))⁻¹) 2 := by
  have hc : Continuous fun x : ℝ => (√(1 + x ^ 2))⁻¹ :=
    (by fun_prop : Continuous fun x : ℝ => √(1 + x ^ 2)).inv₀ fun x => by positivity
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [inv_pow, Real.sq_sqrt (by positivity)]

/-- A continuous function which is `O(1/|x|)` up to a square integrable term is in `L²(ℝ)`. -/
theorem memLp_of_le_inv {H : ℝ → ℂ} {k : ℝ → ℝ} (hH : Continuous H) (hk : MemLp k 2) {M r : ℝ}
    (h : ∀ x : ℝ, r ≤ |x| → ‖H x‖ ≤ M / |x| + |k x|) : MemLp H 2 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -max r 1) (b := max r 1)).exists_bound_of_continuousOn
    hH.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by constructor <;> simp))
  set r₁ := max r 1
  have hr1 : 1 ≤ r₁ := le_max_right _ _
  have h1 : MemLp (fun x : ℝ => (K * (1 + r₁) + 2 * |M|) * (√(1 + x ^ 2))⁻¹ + |k x|) 2 :=
    (memLp_inv_sqrt.const_mul _).add hk.norm
  refine h1.mono' hH.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hs : 0 < √(1 + x ^ 2) := by positivity
  have hs1 : √(1 + x ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [abs_nonneg x, sq_abs x]
  rcases le_total |x| r₁ with hx | hx
  · have h2 := hK x (abs_le.1 hx)
    have h3 : K ≤ (K * (1 + r₁) + 2 * |M|) * (√(1 + x ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs]
      have : K * √(1 + x ^ 2) ≤ K * (1 + r₁) := by gcongr; linarith
      linarith [abs_nonneg M]
    linarith [abs_nonneg (k x)]
  · have h2 := h x ((le_max_left _ _).trans hx)
    have hx0 : 0 < |x| := by linarith
    have h3 : M / |x| ≤ (K * (1 + r₁) + 2 * |M|) * (√(1 + x ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hx0 hs]
      calc M * √(1 + x ^ 2) ≤ |M| * (2 * |x|) := by
            gcongr
            · exact le_abs_self M
            · linarith
        _ ≤ _ := by nlinarith [abs_nonneg M, mul_nonneg hK0 (by linarith : 0 ≤ 1 + r₁)]
    linarith

set_option linter.unusedVariables false in
/-- (2.3): multiplication by a function with `R(z) = 1 + ic/z + O(1/z²)`. -/
theorem pw_mul_rational {F F₁ R : ℂ → ℂ} {b c L C r : ℝ} (hL : 0 ≤ L)
    (hF : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) (hFd : Differentiable ℂ F)
    (hF₁ : Differentiable ℂ F₁) (h : ∀ z : ℂ, r ≤ ‖z‖ → F₁ z = R z * F z)
    (hR : ∀ z : ℂ, r ≤ ‖z‖ → ‖z * (R z - 1) - I * c‖ ≤ C / ‖z‖) :
    IsPaleyWiener (fun z => z * (F₁ z - 1) - I * ((b + c : ℝ) : ℂ)) 0 L := by
  obtain ⟨K, hK0, hK⟩ := hF.norm_le hL
  have hG2 := hF.memLp hL
  set G : ℂ → ℂ := fun z => z * (F z - 1) - I * b with hG
  set H : ℂ → ℂ := fun z => z * (F₁ z - 1) - I * ((b + c : ℝ) : ℂ) with hH
  have hHd : Differentiable ℂ H := by fun_prop
  have key : ∀ z : ℂ, max r 1 ≤ ‖z‖ →
      ‖H z‖ ≤ (|C| * (1 + ‖G z‖ + |b|) + |c| * (‖G z‖ + |b|)) / ‖z‖ + ‖G z‖ := by
    intro z hz
    have hr := (le_max_left _ _).trans hz
    have h1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have e1 : F z - 1 = (G z + I * b) / z := by rw [hG]; field_simp; ring
    have e2 : H z = F z * (z * (R z - 1) - I * c) + I * c * (F z - 1) + G z := by
      rw [hH, hG]; simp only; rw [h z hr]; push_cast; ring
    have h2 : ‖F z - 1‖ ≤ (‖G z‖ + |b|) / ‖z‖ := by
      rw [e1, norm_div]; gcongr
      exact (norm_add_le _ _).trans (by simp)
    have h3 : ‖F z‖ ≤ 1 + ‖G z‖ + |b| := by
      have h4 : ‖F z‖ ≤ ‖F z - 1‖ + 1 := by simpa using norm_add_le (F z - 1) 1
      have h5 : (‖G z‖ + |b|) / ‖z‖ ≤ ‖G z‖ + |b| := div_le_self (by positivity) h1
      linarith
    rw [e2]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, add_div]
    gcongr
    · calc ‖F z‖ * ‖z * (R z - 1) - I * c‖ ≤ (1 + ‖G z‖ + |b|) * (|C| / ‖z‖) := by
            gcongr
            exact (hR z hr).trans (by gcongr; exact le_abs_self C)
        _ = _ := by ring
    · calc |c| * ‖F z - 1‖ ≤ |c| * ((‖G z‖ + |b|) / ‖z‖) := by gcongr
        _ = _ := by ring
  have hG' : ∀ z : ℂ, ‖G z‖ ≤ K * Real.exp (max (-0 * z.im) (-L * z.im)) := hK
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (max r 1)).exists_bound_of_continuousOn
    hHd.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_closedBall_self (by positivity)))
  refine isPaleyWiener_of_growth hL hHd ?_
    (C := B + (|C| * (1 + K + |b|) + |c| * (K + |b|) + K)) (N := 0) fun z => ?_
  · refine memLp_of_le_inv (r := max r 1) (M := |C| * (1 + K + |b|) + |c| * (K + |b|))
      (k := fun x => ‖G x‖) (hHd.continuous.comp continuous_ofReal) hG2.norm fun x hx => ?_
    have h1 := key x (by simpa using hx)
    have h2 : ‖G x‖ ≤ K := by simpa using hG' x
    rw [norm_real, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [abs_norm]
    gcongr
  · set E := Real.exp (max (-0 * z.im) (-L * z.im))
    have hE : 1 ≤ E := Real.one_le_exp (by simp)
    rw [pow_zero, mul_one]
    rcases le_total ‖z‖ (max r 1) with hz | hz
    · have h1 := hB z (by simpa using hz)
      calc ‖H z‖ ≤ B * 1 := by simpa using h1
        _ ≤ (B + (|C| * (1 + K + |b|) + |c| * (K + |b|) + K)) * E := by
          gcongr; linarith [show 0 ≤ |C| * (1 + K + |b|) + |c| * (K + |b|) + K by positivity]
    · have h1 := key z hz
      have h2 := hG' z
      have h3 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
      calc ‖H z‖ ≤ _ := h1
        _ ≤ (|C| * (1 + ‖G z‖ + |b|) + |c| * (‖G z‖ + |b|)) + ‖G z‖ := by
          gcongr; exact div_le_self (by positivity) h3
        _ ≤ (|C| * (E + K * E + |b| * E) + |c| * (K * E + |b| * E)) + K * E := by
          gcongr <;> nlinarith [abs_nonneg b]
        _ = (|C| * (1 + K + |b|) + |c| * (K + |b|) + K) * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end HalfLine
