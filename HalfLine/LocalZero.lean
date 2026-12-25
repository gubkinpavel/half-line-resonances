module

public import Mathlib

/-!
# Zeros of functions close to `1 - e^{2iζ}`

A replacement for Rouché's theorem in Section 6: if `G` is holomorphic near the unit disc and
`|G(ζ) - (1 - e^{2iζ})| ≤ η` there, `η` small, then `G` has a simple zero in `|ζ| ≤ 5η`. Existence
follows from the open mapping theorem in its quantitative form (the minimum modulus principle),
simplicity from Cauchy's estimate for the derivative.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Metric

namespace HalfLine

theorem le_norm_one_sub_cexp {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 4) : ‖ζ‖ ≤ ‖1 - cexp (2 * I * ζ)‖ := by
  have h1 : ‖2 * I * ζ‖ = 2 * ‖ζ‖ := by simp
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := 2 * I * ζ) (by rw [h1]; linarith)
  rw [h1] at h2
  have h3 := norm_sub_norm_le (2 * I * ζ) (-(cexp (2 * I * ζ) - 1 - 2 * I * ζ))
  rw [norm_neg, h1, show 2 * I * ζ - -(cexp (2 * I * ζ) - 1 - 2 * I * ζ) =
    -(1 - cexp (2 * I * ζ)) by ring, norm_neg] at h3
  nlinarith [norm_nonneg ζ]

theorem hasDerivAt_one_sub_cexp (ζ : ℂ) :
    HasDerivAt (fun ζ => 1 - cexp (2 * I * ζ)) (-(2 * I * cexp (2 * I * ζ))) ζ := by
  have h : HasDerivAt (fun ζ => 1 - cexp (2 * I * ζ)) (-(cexp (2 * I * ζ) * (2 * I * 1))) ζ :=
    (((hasDerivAt_id' ζ).const_mul (2 * I)).cexp).const_sub 1
  convert h using 1
  ring

/-- A function close to `1 - e^{2iζ}` in the unit disc has a simple zero close to the origin. -/
theorem exists_simple_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 20) (h : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖G ζ - (1 - cexp (2 * I * ζ))‖ ≤ η) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 5 * η ∧ G ζ = 0 ∧ deriv G ζ ≠ 0 := by
  have h0 : ‖G 0‖ ≤ η := by simpa using h 0 (by simp)
  have hlow : ∀ ζ ∈ sphere (0 : ℂ) (5 * η), 3 * η ≤ ‖G ζ - G 0‖ := by
    intro ζ hζ
    rw [mem_sphere, dist_zero_right] at hζ
    have h2 := le_norm_one_sub_cexp (ζ := ζ) (by linarith)
    have h3 := h ζ (by linarith)
    have h4 := norm_sub_norm_le (1 - cexp (2 * I * ζ)) (1 - cexp (2 * I * ζ) - (G ζ - G 0))
    have h5 := norm_sub_le (G 0) (G ζ - (1 - cexp (2 * I * ζ)))
    rw [show G 0 - (G ζ - (1 - cexp (2 * I * ζ))) = 1 - cexp (2 * I * ζ) - (G ζ - G 0) by ring]
      at h5
    rw [sub_sub_cancel] at h4
    linarith
  have hfr : ∃ᶠ ζ in 𝓝 (0 : ℂ), G ζ ≠ G 0 := by
    intro hev
    have h1 : G = fun _ => G 0 :=
      (analyticOnNhd_univ_iff_differentiable.2 hG).eq_of_eventuallyEq
        analyticOnNhd_const (z₀ := 0) (by filter_upwards [hev] with ζ hζ using not_not.1 hζ)
    have h2 := hlow (5 * η : ℝ) (by simp [abs_of_pos hη])
    rw [h1, sub_self, norm_zero] at h2
    linarith
  have h1 := (hG.diffContOnCl (s := ball (0 : ℂ) (5 * η))).ball_subset_image_closedBall
    (by positivity : 0 < 5 * η) hlow hfr
  have h2 : (0 : ℂ) ∈ ball (G 0) (3 * η / 2) := by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; linarith
  obtain ⟨ζ, hζ, hζ0⟩ := h1 h2
  rw [mem_closedBall, dist_zero_right] at hζ
  refine ⟨ζ, hζ, hζ0, fun hd => ?_⟩
  have h3 : Differentiable ℂ fun ζ => G ζ - (1 - cexp (2 * I * ζ)) := by fun_prop
  have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := ζ) (R := 1 / 2) (C := η)
    (by norm_num) h3.diffContOnCl fun w hw => h w (by
      rw [mem_sphere, dist_eq_norm] at hw
      have := norm_sub_norm_le w ζ
      linarith)
  have hd' : HasDerivAt (fun ζ => G ζ - (1 - cexp (2 * I * ζ)))
      (deriv G ζ - -(2 * I * cexp (2 * I * ζ))) ζ :=
    (hG ζ).hasDerivAt.sub (hasDerivAt_one_sub_cexp ζ)
  rw [hd'.deriv, hd, zero_sub, neg_neg,
    norm_mul, norm_mul, norm_I, Complex.norm_ofNat] at h4
  have h5 : 1 / 2 ≤ ‖cexp (2 * I * ζ)‖ := by
    have h6 := Complex.norm_exp_sub_one_sub_id_le (x := 2 * I * ζ) (by simp; linarith)
    rw [show ‖2 * I * ζ‖ = 2 * ‖ζ‖ by simp] at h6
    have h7 := norm_sub_norm_le (1 : ℂ) (1 - cexp (2 * I * ζ))
    have h8 := norm_add_le (-(cexp (2 * I * ζ) - 1 - 2 * I * ζ)) (-(2 * I * ζ))
    rw [norm_neg, norm_neg, show ‖2 * I * ζ‖ = 2 * ‖ζ‖ by simp,
      show -(cexp (2 * I * ζ) - 1 - 2 * I * ζ) + -(2 * I * ζ) = 1 - cexp (2 * I * ζ) by ring]
      at h8
    rw [sub_sub_cancel, norm_one] at h7
    nlinarith [norm_nonneg ζ]
  linarith

/-- The form used in Section 6: if `G(b_n + ζ) = 1 - e^{2iζ} + o(1)` uniformly in `|ζ| ≤ 1`, then
`G` has simple zeros at the points `b_n + o(1)`. -/
theorem exists_zeros_near {G : ℂ → ℂ} (hG : Differentiable ℂ G) {b : ℕ → ℂ} {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖G (b n + ζ) - (1 - cexp (2 * I * ζ))‖ ≤ η n) :
    ∃ z : ℕ → ℂ, (∀ᶠ n in atTop, analyticOrderAt G (z n) = 1) ∧
      Tendsto (fun n => z n - b n) atTop (𝓝 0) := by
  classical
  -- `η n` may vanish, so we enlarge it
  set ε : ℕ → ℝ := fun n => |η n| + 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := hη.abs.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [abs_zero, add_zero] at this
  have h1 : ∀ᶠ n in atTop, ∃ ζ : ℂ, ‖ζ‖ ≤ 5 * ε n ∧ analyticOrderAt G (b n + ζ) = 1 := by
    filter_upwards [h, hεt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))]
      with n hn hn2
    have hd : Differentiable ℂ fun ζ => G (b n + ζ) := by fun_prop
    obtain ⟨ζ, h1, h2, h3⟩ := exists_simple_zero hd (hε0 n) hn2 fun ζ hζ =>
      (hn ζ hζ).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    refine ⟨ζ, h1, ?_⟩
    rw [deriv_comp_const_add] at h3
    exact AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (hG.analyticAt _) h2 h3
  refine ⟨fun n => b n + if hn : ∃ ζ : ℂ, ‖ζ‖ ≤ 5 * ε n ∧ analyticOrderAt G (b n + ζ) = 1 then
    hn.choose else 0, ?_, ?_⟩
  · filter_upwards [h1] with n hn
    rw [dite_eq_left hn]; exact hn.choose_spec.2
  · refine squeeze_zero_norm (a := fun n => 5 * ε n) (fun n => ?_) (by simpa using hεt.const_mul 5)
    rw [add_sub_cancel_left]
    split_ifs with hn
    · exact hn.choose_spec.1
    · rw [norm_zero]; linarith [hε0 n]

end HalfLine
