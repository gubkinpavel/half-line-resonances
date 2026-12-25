module

public import HalfLine.BlocksAsymp
public import HalfLine.SingleAsymp

/-!
# Theorem 1.3, sharpness

`strip_sharp_main` is the theorem `strip_sharp` of `Challenge.lean`: groups of consecutive changes
of the Dirichlet spectrum give a potential on `[0,1]` with resonances just below the curve
`-Im z = ½ log |z| + ¼ log log |z|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {N : ℕ → ℕ}

namespace IsCentres

variable (h : IsCentres N)

include h

theorem tendsto_T : Tendsto (blT N) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h1 := h.large n
  have h2 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem tendsto_A : Tendsto (fun n => Real.pi * (N n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => by linarith [h.T_le n, h.two_le n]) h.tendsto_T

theorem tendsto_M_div_T : Tendsto (fun n => (blM N n : ℝ) / blT N n) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp h.tendsto_T

theorem tendsto_M : Tendsto (fun n => (blM N n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp h.tendsto_T)

theorem tendsto_log_M_sub : Tendsto (fun n => Real.log (blM N n) - Real.log (blT N n)) atTop
    (𝓝 0) := by
  have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp h.tendsto_M_div_T
  rw [Real.log_one] at h1
  refine h1.congr fun n => ?_
  have h2 : (blM N n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (h.one_le_M n))
  simp only [Function.comp_apply]
  rw [Real.log_div h2 (by linarith [h.two_le n])]

/-- `Y_n = ½ log A_n + ½ log n + ¼ log M_n + ½ log (2/c_*)`. -/
theorem blY_eq (n : ℕ) : blY N n = 1 / 2 * blT N n + 1 / 2 * Real.log ((n : ℝ) + 1) +
    1 / 4 * Real.log (blM N n) + 1 / 2 * Real.log (2 / cStar) := by
  have hA := h.A_pos n
  have hM : (0 : ℝ) < blM N n := by exact_mod_cast h.one_le_M n
  have hc := cStar_pos
  have hs : 0 < √(blM N n : ℝ) := Real.sqrt_pos.2 hM
  rw [blY, show 2 * ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) / cStar =
    ((n : ℝ) + 1) * (Real.pi * N n) * √(blM N n) * (2 / cStar) by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hs.ne',
    Real.log_mul (by positivity) hA.ne', Real.log_sqrt hM.le, blT]
  ring

theorem index_sq_le (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ blT N n := by linarith [h.large n]

theorem tendsto_Y : Tendsto (blY N) atTop atTop := by
  have h1 := tendsto_atTop_add_const_right _ (1 / 2 * Real.log (2 / cStar))
    (h.tendsto_T.const_mul_atTop one_half_pos)
  refine tendsto_atTop_mono (fun n => ?_) h1
  have h2 : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h3 : 0 ≤ Real.log (blM N n) := Real.log_natCast_nonneg _
  rw [h.blY_eq n]
  linarith

/-- `Y_n / M_n → 1/2`. -/
theorem tendsto_Y_div_M : Tendsto (fun n => blY N n / blM N n) atTop (𝓝 (1 / 2)) := by
  have hT := h.tendsto_T
  have h1 : Tendsto (fun n => Real.log (blT N n) / blT N n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hT
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / blT N n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
    · exact div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
        (by linarith [h.two_le n])
    · have h3 := h.index_sq_le n
      have h4 : (0 : ℝ) ≤ n := by positivity
      have h5 := h.two_le n
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by linarith)
      nlinarith
  have h3 : Tendsto (fun n => Real.log (blM N n) / blT N n) atTop (𝓝 0) := by
    have h4 := (h.tendsto_log_M_sub.div_atTop hT).add h1
    rw [add_zero] at h4
    refine h4.congr fun n => ?_
    rw [← add_div, sub_add_cancel]
  have h5 : Tendsto (fun n => blY N n / blT N n) atTop (𝓝 (1 / 2)) := by
    have h6 := (((h2.const_mul (1 / 2)).add (h3.const_mul (1 / 4))).add
      (hT.const_div_atTop (1 / 2 * Real.log (2 / cStar)))).const_add (1 / 2)
    simp only [mul_zero, add_zero] at h6
    refine h6.congr fun n => ?_
    have h7 : blT N n ≠ 0 := by linarith [h.two_le n]
    rw [h.blY_eq n]
    field_simp
    ring
  have h8 := h5.div h.tendsto_M_div_T one_ne_zero
  rw [div_one] at h8
  refine h8.congr fun n => ?_
  have h7 : blT N n ≠ 0 := by linarith [h.two_le n]
  rw [Pi.div_apply, div_div_div_cancel_right₀ h7]

theorem tendsto_err : Tendsto (fun n => blErr N n / cStar) atTop (𝓝 0) := by
  have hM := h.tendsto_M
  have h1 : Tendsto (fun n => |blY N n / blM N n - 1 / 2|) atTop (𝓝 0) := by
    simpa using (h.tendsto_Y_div_M.sub_const (1 / 2)).abs
  have hexp : ∀ n, Real.exp (blT N n) = Real.pi * N n := fun n => Real.exp_log (h.A_pos n)
  -- `(log A)³ / A → 0`
  have h2 : Tendsto (fun n => blT N n ^ 3 / (Real.pi * N n)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h.tendsto_T).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.exp_neg, hexp, div_eq_mul_inv]
  have h3 : Tendsto (fun n => 60 * blM N n / (Real.pi * N n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using h2.const_mul 60)
    · have := h.A_pos n
      positivity
    · have h4 := h.M_le n
      have h5 := h.two_le n
      rw [mul_div_assoc]
      have h6 := h.A_pos n
      gcongr
      nlinarith [mul_pos (by linarith : 0 < blT N n) (by linarith : 0 < blT N n)]
  have h4 : Tendsto (fun n : ℕ => 48 * ((n : ℝ) + 1) ^ 2 * √(blM N n) * blT N n /
      (Real.pi * N n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using h2.const_mul 48)
    · have := h.A_pos n
      have := h.two_le n
      positivity
    · have h4 := h.M_le n
      have h5 := h.two_le n
      have h6 := h.A_pos n
      have h7 : √(blM N n : ℝ) ≤ blT N n := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ h6.le
      calc 48 * ((n : ℝ) + 1) ^ 2 * √(blM N n) * blT N n
          ≤ 48 * blT N n * blT N n * blT N n := by
            gcongr
            exact h.index_sq_le n
        _ = _ := by ring
  have h5 := ((((h1.add (hM.const_div_atTop 2)).const_mul 32).add
    (hM.const_div_atTop 132)).add h3).add h4
  simp only [add_zero, mul_zero] at h5
  have h6 := h5.div_const cStar
  rw [zero_div] at h6
  exact h6

/-- (6.15). -/
theorem blocks_asymp : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖pertS (blK N) (blD N) (pertB (N n) (blY N n) + ζ) - I * (2 * Real.exp (-2 * blY N n) : ℝ)‖ ≤
      blErr N n / cStar * (2 * Real.exp (-2 * blY N n)) := by
  have h1 : Tendsto (fun n => |blY N n / blM N n - 1 / 2|) atTop (𝓝 0) := by
    simpa using (h.tendsto_Y_div_M.sub_const (1 / 2)).abs
  filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    h.tendsto_M.eventually_ge_atTop 16] with n hn1 hn2 ζ hζ
  exact h.norm_pertS_blocks_le n hn1 (by exact_mod_cast hn2) hζ

end IsCentres

/-- The comparison of the depth with the curve in (1.8). -/
theorem blocks_depth {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Set.Ici 0)) (h : IsCentres N)
    (hω : ∀ n : ℕ, (n : ℝ) + 1 ≤ ω (Real.pi * N n / 2)) {z : ℕ → ℂ}
    (hz : Tendsto (fun n => z n - pertB (N n) (blY N n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖z n‖) atTop atTop ∧ ∀ᶠ n in atTop, -(z n).im <
      1 / 2 * Real.log ‖z n‖ + 1 / 4 * Real.log (Real.log ‖z n‖) + ω ‖z n‖ := by
  have hre : Tendsto (fun n => (z n).re - Real.pi * N n) atTop (𝓝 (-(Real.pi / 4))) := by
    have h1 := ((continuous_re.tendsto 0).comp hz).add_const (-(Real.pi / 4))
    simp only [Function.comp_def, sub_re, pertB_re', zero_re, zero_add] at h1
    convert h1 using 2
    ring
  have him : Tendsto (fun n => -(z n).im - blY N n) atTop (𝓝 0) := by
    have h1 := ((continuous_im.tendsto 0).comp hz).neg
    simp only [Function.comp_def, sub_im, pertB_im', zero_im, neg_zero] at h1
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := tendsto_log_sub_log h.tendsto_A hre
  obtain ⟨-, h3⟩ := tendsto_log_sub_log h.tendsto_T h2
  refine ⟨tendsto_atTop_mono (fun n => (le_abs_self _).trans (abs_re_le_norm _)) h1, ?_⟩
  -- the terms `o(1)` of (6.16)
  have h4 := ((him.sub (h2.const_mul (1 / 2))).add (h.tendsto_log_M_sub.const_mul (1 / 4))).sub
    (h3.const_mul (1 / 4))
  simp only [mul_zero, sub_zero, add_zero] at h4
  filter_upwards [h4.eventually (gt_mem_nhds one_pos), h1.eventually_gt_atTop (Real.exp 1),
    hre.eventually (lt_mem_nhds (by linarith [Real.pi_lt_four] : -1 < -(Real.pi / 4))),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 + Real.log (2 / cStar))]
    with n h5 h6 h7 h8
  have hx0 : 0 < (z n).re := (Real.exp_pos 1).trans h6
  have hnorm : (z n).re ≤ ‖z n‖ := (le_abs_self _).trans (abs_re_le_norm _)
  have hlog : 1 < Real.log (z n).re := (Real.lt_log_iff_exp_lt hx0).2 h6
  have h9 : Real.log (z n).re ≤ Real.log ‖z n‖ := Real.log_le_log hx0 hnorm
  have h10 : Real.log (Real.log (z n).re) ≤ Real.log (Real.log ‖z n‖) :=
    Real.log_le_log (by linarith) h9
  have h11 : (n : ℝ) + 1 ≤ ω ‖z n‖ := by
    refine (hω n).trans (hmono (by have := h.A_pos n; exact Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (norm_nonneg _)) ?_)
    linarith [h.eight_le n]
  have h12 : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    linarith
  rw [h.blY_eq n] at h5
  have h13 : Real.log (Real.pi * N n) = blT N n := rfl
  rw [h13] at h5
  linarith

/-- **Theorem 1.3**, sharpness. -/
theorem strip_sharp_main (ω : ℝ → ℝ) (hmono : MonotoneOn ω (Set.Ici 0))
    (hunb : Tendsto ω atTop atTop) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧ ∃ z : ℕ → ℂ,
      (∀ n, resonanceMult q (z n) ≠ 0) ∧ Tendsto (fun n => ‖z n‖) atTop atTop ∧
      ∀ n, -(z n).im <
        1 / 2 * Real.log ‖z n‖ + 1 / 4 * Real.log (Real.log ‖z n‖) + ω ‖z n‖ := by
  obtain ⟨N, h, hω⟩ := exists_centres hunb
  have : Nonempty (BlockIdx N) := ⟨⟨0, 0⟩⟩
  obtain ⟨q, hq, hE, hℓ, hF⟩ :=
    pert_exists h.blK_injective h.blK_pos h.blD_pos h.summable_blD_sq h.blD_small
  have hp := pert_isPerturbation h.blK_injective h.blK_pos h.blD_pos h.summable_blD_sq hF
  obtain ⟨z, hz1, hz2⟩ := pert_resonances hq hp N h.tendsto_Y h.tendsto_err h.blocks_asymp
  obtain ⟨hz3, hz4⟩ := blocks_depth hmono h hω hz2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hz1.and hz4)
  refine ⟨q, hq, hE, hℓ, fun n => z (n + n₀), fun n => ?_,
    hz3.comp (tendsto_add_atTop_nat n₀), fun n => (hn₀ _ (Nat.le_add_left _ _)).2⟩
  rw [(hn₀ _ (Nat.le_add_left _ _)).1]
  exact one_ne_zero

end HalfLine
