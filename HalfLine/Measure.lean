module

public import HalfLine.MassesPoisson

/-!
# Lemma 4.1

The measure `ν` on the two curves `γ_±` is stored as the two densities `nuD ε ℓ S (±1)` with respect
to the parameter `t`: `ν = ρ(z) ∑_{j ≥ 1} e^{±2πijT(z)} dz` on `γ_±`, where the geometric series
is summed.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal FourierTransform
open MeasureTheory Filter Topology Complex Set Asymptotics

namespace HalfLine

local notation "𝕖" => eC

/-- The majorant `(e² + t²)^{-3}` of `e^{±2πiT}` on `γ_±`. -/
def cbd (t : ℝ) : ℝ := ((𝕖 ^ 2 + t ^ 2) ^ 3)⁻¹

theorem cbd_pos (t : ℝ) : 0 < cbd t := inv_pos.2 (pow_pos (esq_pos t) 3)

theorem continuous_cbd : Continuous cbd :=
  Continuous.inv₀ (by fun_prop) fun t => (pow_pos (esq_pos t) 3).ne'

theorem esq_ge (t : ℝ) : 7 + t ^ 2 ≤ 𝕖 ^ 2 + t ^ 2 := by nlinarith [e_gt]

theorem cbd_moment (t : ℝ) : (1 + t ^ 2) ^ 2 * cbd t ≤ (1 + t ^ 2)⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  rw [cbd, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (esq_pos t) 3), ← div_eq_inv_mul,
    le_div_iff₀ h1, ← pow_succ]
  exact pow_le_pow_left₀ h1.le (by linarith [esq_ge t]) 3

theorem cbd_le (t : ℝ) : cbd t ≤ (1 + t ^ 2)⁻¹ := by
  refine le_trans ?_ (cbd_moment t)
  have : 1 ≤ (1 + t ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg t])
  nlinarith [cbd_pos t]

theorem cbd_le_half (t : ℝ) : cbd t ≤ 1 / 2 := by
  rw [cbd, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h := pow_le_pow_left₀ (by positivity) (esq_ge t) 3
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7)
    (by nlinarith [sq_nonneg t] : 7 ≤ 7 + t ^ 2) 3
  norm_num at h2
  linarith

theorem integrable_cbd : Integrable cbd :=
  integrable_inv_one_add_sq.mono' continuous_cbd.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (cbd_pos t).le]; exact cbd_le t)

/-- The density of `ν` on the curve `γ_σ`, `σ = ±1`, with respect to the parameter `t`. -/
def nuD (ε ℓ : ℝ) (S : ℂ → ℕ) (σ t : ℝ) : ℂ :=
  cRho ε ℓ S (cgam ε σ t) * (cw ε ℓ S σ (cgam ε σ t) / (1 - cw ε ℓ S σ (cgam ε σ t))) *
    cspeed ε σ t

namespace MassData

variable {ε ℓ σ : ℝ} {S : ℂ → ℕ}

theorem norm_cw_gam (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) :
    ‖cw ε ℓ S σ (cgam ε σ t)‖ ≤ cbd t := h.norm_cw_one_le hσ t

theorem one_sub_cw (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) :
    1 / 2 ≤ ‖1 - cw ε ℓ S σ (cgam ε σ t)‖ := by
  have h1 := h.norm_cw_gam hσ t
  have h2 := cbd_le_half t
  have h3 := norm_sub_norm_le 1 (cw ε ℓ S σ (cgam ε σ t))
  rw [norm_one] at h3
  linarith

theorem continuous_cw_gam (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    Continuous fun t => cw ε ℓ S σ (cgam ε σ t) :=
  continuous_comp_vcurve h.pos hσ (h.differentiableOn_cw σ) one_mem_Icc

theorem continuous_cRho_gam (h : MassData ε ℓ S) (hσ : |σ| = 1) :
    Continuous fun t => cRho ε ℓ S (cgam ε σ t) :=
  continuous_comp_vcurve h.pos hσ (h.differentiableOn_cRho ℓ) one_mem_Icc

theorem continuous_nuD (h : MassData ε ℓ S) (hσ : |σ| = 1) : Continuous (nuD ε ℓ S σ) := by
  have h1 := h.continuous_cw_gam hσ
  have h2 : ∀ t, 1 - cw ε ℓ S σ (cgam ε σ t) ≠ 0 := fun t =>
    norm_pos_iff.1 (by linarith [h.one_sub_cw hσ t])
  exact ((h.continuous_cRho_gam hσ).mul (h1.div (continuous_const.sub h1) h2)).mul
    (continuous_cspeed ε σ)

/-- The bound for the total variation of `ν`. -/
theorem norm_nuD_le (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) :
    ‖nuD ε ℓ S σ t‖ ≤ 2 * ℓ * cbd t := by
  have h1 := h.norm_cRho_le h.sup_le (cgam_mem h.pos hσ t)
  have h2 := h.norm_cw_gam hσ t
  have h3 := h.one_sub_cw hσ t
  have h4 : ‖cspeed ε σ t‖ ≤ 2 := norm_speed_le h.pos h.le hσ t
  have h5 : ‖cw ε ℓ S σ (cgam ε σ t) / (1 - cw ε ℓ S σ (cgam ε σ t))‖ ≤ 2 * cbd t := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [cbd_pos t]
  have hℓ := h.ell_pos
  have := cbd_pos t
  rw [nuD, norm_mul, norm_mul]
  calc _ ≤ ℓ / 2 * (2 * cbd t) * 2 := by gcongr
    _ = _ := by ring

theorem integrable_nuD (h : MassData ε ℓ S) (hσ : |σ| = 1) : Integrable (nuD ε ℓ S σ) :=
  (integrable_cbd.const_mul (2 * ℓ)).mono' (h.continuous_nuD hσ).aestronglyMeasurable
    (Eventually.of_forall (h.norm_nuD_le hσ))

/-- Summation of the geometric series under the integral sign. -/
theorem hasSum_geom (h : MassData ε ℓ S) (hσ : |σ| = 1) {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ t, ‖g t‖ ≤ M) :
    HasSum (fun j : ℕ => ∫ t, g t * cRho ε ℓ S (cgam ε σ t) *
      cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) * cspeed ε σ t) (∫ t, g t * nuD ε ℓ S σ t) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hℓ := h.ell_pos
  set G : ℕ → ℝ → ℂ := fun j t => g t * cRho ε ℓ S (cgam ε σ t) *
      cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) * cspeed ε σ t with hG
  have hb : ∀ j t, ‖G j t‖ ≤ M * ℓ * (1 / 2) ^ j * cbd t := fun j t => by
    have h1 := h.norm_cRho_le h.sup_le (cgam_mem h.pos hσ t)
    have h2 := h.norm_cw_gam hσ t
    have h4 : ‖cspeed ε σ t‖ ≤ 2 := norm_speed_le h.pos h.le hσ t
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (cbd_le_half t)) j
    have := cbd_pos t
    have h6 := hM t
    rw [hG, norm_mul, norm_mul, norm_mul, norm_pow, pow_succ]
    calc _ ≤ M * (ℓ / 2) * ((1 / 2) ^ j * cbd t) * 2 := by gcongr
      _ = _ := by ring
  have hc : ∀ j, Continuous (G j) := fun j =>
    ((hg.mul (h.continuous_cRho_gam hσ)).mul ((h.continuous_cw_gam hσ).pow (j + 1))).mul
      (continuous_cspeed ε σ)
  have hi : ∀ j, Integrable (G j) := fun j =>
    (integrable_cbd.const_mul _).mono' (hc j).aestronglyMeasurable (Eventually.of_forall (hb j))
  have hs : Summable fun j => ∫ t, ‖G j t‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
      (fun j => ?_) ((summable_geometric_two.mul_left (M * ℓ)).mul_right (∫ t, cbd t))
    rw [← integral_const_mul]
    exact integral_mono (hi j).norm (integrable_cbd.const_mul _) (hb j)
  have h1 := hasSum_integral_of_summable_integral_norm hi hs
  convert h1 using 1
  congr 1 with t
  have hlt : ‖cw ε ℓ S σ (cgam ε σ t)‖ < 1 := by
    linarith [h.norm_cw_gam hσ t, cbd_le_half t]
  have h2 := (((hasSum_geometric_of_norm_lt_one hlt).mul_left
    (cw ε ℓ S σ (cgam ε σ t))).mul_left (g t * cRho ε ℓ S (cgam ε σ t))).mul_right (cspeed ε σ t)
  have h3 : (fun j : ℕ => g t * cRho ε ℓ S (cgam ε σ t) *
      (cw ε ℓ S σ (cgam ε σ t) * cw ε ℓ S σ (cgam ε σ t) ^ j) * cspeed ε σ t) = fun j => G j t := by
    ext j; simp only [hG, pow_succ']
  rw [h3] at h2
  rw [h2.tsum_eq, nuD, div_eq_mul_inv]
  ring

/-- Each summand of `ν` integrates to zero. -/
theorem integral_summand (h : MassData ε ℓ S) (hσ : |σ| = 1) (j : ℕ) :
    ∫ t, (1 : ℂ) * cRho ε ℓ S (cgam ε σ t) * cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) *
      cspeed ε σ t = 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; rintro rfl; simp at hσ
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hj : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  set c : ℂ := 2 * Real.pi * I * σ with hc
  have hc0 : c ≠ 0 := by simp [hc, hσ0, hpi]
  have hd : ∀ t, HasDerivAt (fun t => cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) / (c * (j + 1)))
      (1 * cRho ε ℓ S (cgam ε σ t) * cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) *
        cspeed ε σ t) t := fun t => by
    have h1 := (h.hasDerivAt_cT (cgam_mem h.pos hσ t)).comp t (hasDerivAt_cgam ε σ t)
    have h2 := (((h1.const_mul c).cexp).pow (j + 1)).div_const (c * (j + 1))
    convert! h2 using 1
    simp only [cw, ← hc, Function.comp_apply]
    push_cast
    rw [pow_succ]
    field_simp
  have hbd : ∀ t, ‖cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) / (c * (j + 1))‖ ≤
      ‖c * (j + 1)‖⁻¹ * (1 + t ^ 2)⁻¹ := fun t => by
    rw [norm_div, norm_pow, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := h.norm_cw_gam hσ t
    refine (pow_le_of_le_one (norm_nonneg _) ?_ (Nat.succ_ne_zero j)).trans (h1.trans (cbd_le t))
    linarith [cbd_le_half t]
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => t ^ 2) l atTop →
      Tendsto (fun t => cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) / (c * (j + 1))) l (𝓝 0) := fun l hl => by
    refine squeeze_zero_norm hbd ?_
    have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1 hl)).const_mul
      ‖c * (j + 1)‖⁻¹
    simpa using this
  have hi : Integrable fun t => 1 * cRho ε ℓ S (cgam ε σ t) *
      cw ε ℓ S σ (cgam ε σ t) ^ (j + 1) * cspeed ε σ t := by
    refine (integrable_cbd.const_mul ℓ).mono' (((continuous_const.mul
      (h.continuous_cRho_gam hσ)).mul ((h.continuous_cw_gam hσ).pow (j + 1))).mul
      (continuous_cspeed ε σ)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have h1 := h.norm_cRho_le h.sup_le (cgam_mem h.pos hσ t)
    have h2 := h.norm_cw_gam hσ t
    have h4 : ‖cspeed ε σ t‖ ≤ 2 := norm_speed_le h.pos h.le hσ t
    have h5 := (pow_le_of_le_one (norm_nonneg _) (by linarith [cbd_le_half t])
      (Nat.succ_ne_zero j)).trans h2
    have hℓ := h.ell_pos
    have := cbd_pos t
    rw [norm_mul, norm_mul, one_mul, norm_pow]
    calc _ ≤ ℓ / 2 * cbd t * 2 := by gcongr
      _ = _ := by ring
  rw [integral_of_hasDerivAt_of_tendsto hd hi (hlim _ tendsto_sq_atBot) (hlim _ tendsto_sq_atTop),
    sub_zero]

/-- `∫ dν = 0`; this holds on each of the curves. -/
theorem integral_nuD (h : MassData ε ℓ S) (hσ : |σ| = 1) : ∫ t, nuD ε ℓ S σ t = 0 := by
  have h1 := h.hasSum_geom hσ (g := fun _ => 1) continuous_const (M := 1) fun t => by simp
  simp_rw [h.integral_summand hσ, one_mul] at h1
  exact h1.unique hasSum_zero

theorem continuous_cK_gam (h : MassData ε ℓ S) (hσ : |σ| = 1) (x : ℝ) :
    Continuous fun t => cK ε x (cgam ε σ t) :=
  continuous_comp_vcurve h.pos hσ (differentiableOn_cK h.pos h.le x) one_mem_Icc

/-- The first identity in Lemma 4.1. -/
theorem sum_node (h : MassData ε ℓ S) (x : ℝ) :
    ((∑' n : ℤ, cKr ε x (h.node n) - ∫ t, cKr ε x t * rRho ε ℓ S t : ℝ) : ℂ) =
      (∫ t, cK ε x (cgam ε 1 t) * nuD ε ℓ S 1 t) +
        ∫ t, cK ε x (cgam ε (-1) t) * nuD ε ℓ S (-1) t := by
  obtain ⟨C, hC0, hC⟩ := exists_cK_le h.pos h.le x
  have hb : ∀ σ : ℝ, |σ| = 1 → ∀ t, ‖cK ε x (cgam ε σ t)‖ ≤ C := fun σ hσ t => by
    refine (hC _ (cgam_mem h.pos hσ t)).trans ?_
    have := cdec_le_one (cgam ε σ t).re
    nlinarith
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h2 : |(-1 : ℝ)| = 1 := by simp
  have s1 := h.hasSum_geom h1 (h.continuous_cK_gam h1 x) (hb 1 h1)
  have s2 := h.hasSum_geom h2 (h.continuous_cK_gam h2 x) (hb (-1) h2)
  simp_rw [← h.integral_shift h1, ← h.fourier_fx_neg] at s1
  simp_rw [← h.integral_shift h2, ← h.fourier_fx_nat] at s2
  set c0 : ℂ := 𝓕 (h.fx x) (((0 : ℕ) : ℤ) : ℝ) with hc0
  have s3 := (hasSum_nat_add_iff (f := fun n : ℕ => 𝓕 (h.fx x) (((n : ℕ) : ℤ) : ℝ)) 1).1 s2
  simp only [Finset.range_one, Finset.sum_singleton] at s3
  have s4 : HasSum (fun n : ℤ => 𝓕 (h.fx x) (n : ℝ)) _ :=
    HasSum.of_nat_of_neg_add_one s3 (by simpa using s1)
  have h3 := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (h.continuous_fx x)
    (by norm_num : (1 : ℝ) < 3 / 2) (h.fx_isBigO x) s4.summable 0
  simp only [zero_add, QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero, mul_one] at h3
  rw [s4.tsum_eq] at h3
  have h4 : c0 = ((∫ t, cKr ε x t * rRho ε ℓ S t : ℝ) : ℂ) := by
    rw [hc0, h.fourier_fx_nat, ← integral_complex_ofReal]
    congr 1 with t
    rw [cK_ofReal, cRho_ofReal]; simp
  have h5 : ∑' n : ℤ, h.fx x n = ((∑' n : ℤ, cKr ε x (h.node n) : ℝ) : ℂ) := by
    rw [ofReal_tsum]; rfl
  rw [ofReal_sub, ← h5, h3, ← h4]
  ring

end MassData

/-- **Lemma 4.1**. The densities of `ν` with respect to the parameters of `γ_±`; the moment is even
of the fourth order. -/
theorem measure_lemma {ε ℓ : ℝ} {S : ℂ → ℕ} (h : MassData ε ℓ S) :
    (∀ x : ℝ, ((∑' n : ℤ, cKr ε x (h.node n) + (poisson S x).toReal - ℓ : ℝ) : ℂ) =
      (∫ t, cK ε x (cgam ε 1 t) * nuD ε ℓ S 1 t) +
        ∫ t, cK ε x (cgam ε (-1) t) * nuD ε ℓ S (-1) t) ∧
    (∫ t, nuD ε ℓ S 1 t) + ∫ t, nuD ε ℓ S (-1) t = 0 ∧
    ∀ σ : ℝ, |σ| = 1 → Integrable fun t => (1 + t ^ 2) ^ 2 * ‖nuD ε ℓ S σ t‖ := by
  refine ⟨fun x => ?_, ?_, fun σ hσ => ?_⟩
  · rw [← h.sum_node x, h.integral_cKr_mul_rRho]; congr 1; ring
  · rw [h.integral_nuD abs_one, h.integral_nuD (by simp), add_zero]
  · refine (integrable_inv_one_add_sq.const_mul (2 * ℓ)).mono' (Continuous.aestronglyMeasurable
      ((by fun_prop : Continuous fun t : ℝ => (1 + t ^ 2) ^ 2).mul (h.continuous_nuD hσ).norm))
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := h.norm_nuD_le hσ t
    have h2 := cbd_moment t
    have h3 := h.ell_pos
    calc (1 + t ^ 2) ^ 2 * ‖nuD ε ℓ S σ t‖ ≤ (1 + t ^ 2) ^ 2 * (2 * ℓ * cbd t) := by gcongr
      _ = 2 * ℓ * ((1 + t ^ 2) ^ 2 * cbd t) := by ring
      _ ≤ _ := by gcongr

end HalfLine
