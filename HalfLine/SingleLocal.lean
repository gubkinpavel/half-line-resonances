module

public import HalfLine.LocalZero
public import HalfLine.Jost

/-!
# Resonances from the asymptotics of `S`

The common step of §§6.2, 6.3. If near the points `b_n = a_n - π/4 - iY_n`, `a_n ∈ πℕ`, `Y_n → ∞`,
the sum (6.3) is `S(z) = 2i e^{-2Y_n} (1 + o(1))`, then `F(b_n + ζ) = 1 - e^{2iζ} + o(1)` and `F` has
simple zeros at the points `b_n + o(1)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The point `a - π/4 - iY`, `a = π m`. -/
def pertB (m : ℕ) (Y : ℝ) : ℂ := Real.pi * m - Real.pi / 4 - I * Y

theorem pertB_re (m : ℕ) (Y : ℝ) (ζ : ℂ) :
    (pertB m Y + ζ).re = Real.pi * m - Real.pi / 4 + ζ.re := by
  have : pertB m Y = ((Real.pi * m - Real.pi / 4 : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I := by
    rw [pertB]; push_cast; ring
  rw [this]; simp

theorem pertB_im (m : ℕ) (Y : ℝ) (ζ : ℂ) : (pertB m Y + ζ).im = -Y + ζ.im := by
  have : pertB m Y = ((Real.pi * m - Real.pi / 4 : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I := by
    rw [pertB]; push_cast; ring
  rw [this]; simp

/-- `e^{2i(b+ζ)} = -i e^{2Y} e^{2iζ}`. -/
theorem exp_pertB (m : ℕ) (Y : ℝ) (ζ : ℂ) :
    cexp (2 * I * (pertB m Y + ζ)) = -I * Real.exp (2 * Y) * cexp (2 * I * ζ) := by
  have h : 2 * I * (pertB m Y + ζ) =
      m * (2 * Real.pi * I) + (-(Real.pi / 2) * I + ((2 * Y : ℝ) : ℂ) + 2 * I * ζ) := by
    rw [pertB]; push_cast; linear_combination -2 * Y * I_sq
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_add,
    Complex.exp_add, ← ofReal_exp, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- The passage from `S` to `F` near `b`. -/
theorem norm_pert_local_le (m : ℕ) (Y : ℝ) {ζ T : ℂ} (hζ : ‖ζ‖ ≤ 1) {ε : ℝ}
    (hT : ‖T - I * (2 * Real.exp (-2 * Y) : ℝ)‖ ≤ ε * (2 * Real.exp (-2 * Y))) :
    ‖1 + 1 / 2 * (1 - cexp (2 * I * (pertB m Y + ζ))) * T - (1 - cexp (2 * I * ζ))‖ ≤
      (1 + ε) * Real.exp (-2 * Y) + Real.exp 2 * ε := by
  set c := Real.exp (-2 * Y) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have h1 : Real.exp (2 * Y) * c = 1 := by rw [hc, ← Real.exp_add]; simp
  have h1' : (Real.exp (2 * Y) : ℂ) * c = 1 := by exact_mod_cast h1
  set R := T - I * (2 * c : ℝ) with hR
  have h2 : 1 + 1 / 2 * (1 - cexp (2 * I * (pertB m Y + ζ))) * T - (1 - cexp (2 * I * ζ)) =
      1 / 2 * T + I / 2 * Real.exp (2 * Y) * cexp (2 * I * ζ) * R := by
    rw [exp_pertB, hR]
    simp only [ofReal_mul, ofReal_ofNat]
    linear_combination (-cexp (2 * I * ζ)) * h1' +
      cexp (2 * I * ζ) * Real.exp (2 * Y) * c * I_sq
  have h3 : ‖T‖ ≤ 2 * (1 + ε) * c := by
    have h4 := norm_add_le R (I * (2 * c : ℝ))
    rw [hR, sub_add_cancel, ← hR, norm_mul I, norm_I, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h4
    linarith
  have h5 : ‖cexp (2 * I * ζ)‖ ≤ Real.exp 2 := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    simp; linarith
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; norm_num; linarith
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖I / 2‖ * Real.exp (2 * Y) * ‖cexp (2 * I * ζ)‖ * ‖R‖
        ≤ 1 / 2 * Real.exp (2 * Y) * Real.exp 2 * (ε * (2 * c)) := by
          have : ‖I / 2‖ = 1 / 2 := by simp
          rw [this]
          gcongr
      _ = Real.exp 2 * ε * (Real.exp (2 * Y) * c) := by ring
      _ = Real.exp 2 * ε := by rw [h1, mul_one]

/-- The common conclusion of the proofs of Proposition 6.2 and Theorem 1.3. -/
theorem pert_resonances {ι : Type} {k : ι → ℕ} {d : ι → ℝ} {q : ℝ → ℝ} (hq : IsPotential q)
    (hp : IsPerturbation q k d) (m : ℕ → ℕ) {Y ε : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ‖pertS k d (pertB (m n) (Y n) + ζ) - I * (2 * Real.exp (-2 * Y n) : ℝ)‖ ≤
        ε n * (2 * Real.exp (-2 * Y n))) :
    ∃ z : ℕ → ℂ, (∀ᶠ n in atTop, resonanceMult q (z n) = 1) ∧
      Tendsto (fun n => z n - pertB (m n) (Y n)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n => Real.exp (-2 * Y n)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact hY.const_mul_atTop_of_neg (by norm_num)
  have hη : Tendsto (fun n => (1 + ε n) * Real.exp (-2 * Y n) + Real.exp 2 * ε n) atTop
      (𝓝 0) := by
    simpa using ((hε.const_add 1).mul hexp).add (hε.const_mul (Real.exp 2))
  obtain ⟨z, hz1, hz2⟩ := exists_zeros_near (jostFunction_spec_main q hq).1 (b := fun n =>
    pertB (m n) (Y n)) hη (by
      filter_upwards [h, hY.eventually_gt_atTop 1] with n hn hYn ζ hζ
      rw [hp _ fun j hj => ?_]
      · exact norm_pert_local_le (m n) (Y n) hζ (hn ζ hζ)
      · have h1 : (pertB (m n) (Y n) + ζ).im < 0 := by
          rw [pertB_im]
          have := (abs_le.1 (abs_im_le_norm ζ)).2
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hj with h2 | h2
        · rw [h2] at h1; simp at h1
        · rw [h2] at h1; simp at h1)
  refine ⟨z, ?_, hz2⟩
  have h3 : Tendsto (fun n => (z n - pertB (m n) (Y n)).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_im.tendsto 0).comp hz2
  filter_upwards [hz1, h3.eventually (gt_mem_nhds one_pos), hY.eventually_gt_atTop 1]
    with n hn hn1 hn2
  have h4 := pertB_im (m n) (Y n) 0
  rw [add_zero, zero_im, add_zero] at h4
  rw [sub_im, h4] at hn1
  rw [resonanceMult, ite_eq_left (by linarith)]
  exact hn

end HalfLine
