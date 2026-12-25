module

public import HalfLine.Masses

/-!
# Fourier coefficients of the masses (Section 4.3)

The function `f_x(s) = K_x(T⁻¹(s))` has the Fourier coefficients
`c_j = ∫ K_x(t) ρ(t) e^{2πijT(t)} dt`. The path of integration is moved to the curves `γ_±`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal FourierTransform
open MeasureTheory Filter Topology Complex Set Asymptotics

namespace HalfLine

local notation "𝕖" => eC

/-- The curves `γ_±(t) = t ± i h(t)/12`. -/
def cgam (ε σ t : ℝ) : ℂ := vcurve (ceta ε σ) 1 t

/-- The derivative of `γ_±`. -/
def cspeed (ε σ t : ℝ) : ℂ := 1 + ceta' ε σ t * I

theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem cgam_mem {ε σ : ℝ} (hε : 0 < ε) (hσ : |σ| = 1) (t : ℝ) : cgam ε σ t ∈ cOmega ε :=
  vcurve_mem hε hσ t one_mem_Icc

@[simp] theorem cgam_re (ε σ t : ℝ) : (cgam ε σ t).re = t := by simp [cgam]

theorem continuous_cspeed (ε σ : ℝ) : Continuous (cspeed ε σ) := by
  unfold cspeed
  exact continuous_const.add ((continuous_ofReal.comp (continuous_ceta' ε σ)).mul continuous_const)

theorem hasDerivAt_cgam (ε σ t : ℝ) : HasDerivAt (cgam ε σ) (cspeed ε σ t) t :=
  hasDerivAt_vcurve (hasDerivAt_ceta ε σ t)

namespace MassData

variable {ε ℓ σ : ℝ} {S : ℂ → ℕ}

/-- The Fourier coefficients on the real line and on the curves `γ_±`. -/
theorem integral_shift (h : MassData ε ℓ S) (hσ : |σ| = 1) (x : ℝ) (j : ℕ) :
    ∫ t : ℝ, cK ε x t * cRho ε ℓ S t * cw ε ℓ S σ t ^ j =
      ∫ t : ℝ, cK ε x (cgam ε σ t) * cRho ε ℓ S (cgam ε σ t) * cw ε ℓ S σ (cgam ε σ t) ^ j *
        cspeed ε σ t := by
  obtain ⟨C, hC0, hC⟩ := exists_cK_le h.pos h.le x
  set F : ℂ → ℂ := fun z => cK ε x z * cRho ε ℓ S z * cw ε ℓ S σ z ^ j with hF
  have hd : DifferentiableOn ℂ F (cOmega ε) :=
    ((differentiableOn_cK h.pos h.le x).mul (h.differentiableOn_cRho ℓ)).mul
      ((h.differentiableOn_cw σ).pow j)
  have hℓ := h.ell_pos
  have hb : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖F (vcurve (ceta ε σ) u t)‖ ≤ C * (ℓ / 2) * cdec t := fun t u hu => by
    have hm := vcurve_mem h.pos hσ t hu
    have h1 := hC _ hm
    rw [vcurve_re] at h1
    have h2 := h.norm_cRho_le h.sup_le hm
    have h3 := pow_le_one₀ (n := j) (norm_nonneg _) (h.norm_cw_le_one hσ t hu)
    rw [hF, norm_mul, norm_mul, norm_pow]
    calc _ ≤ (C * cdec t * (ℓ / 2)) * 1 := by
          have := cdec_pos t
          gcongr
      _ = _ := by ring
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => t ^ 2) l atTop →
      Tendsto (fun t => C * (ℓ / 2) * cdec t * |ceta ε σ t|) l (𝓝 0) := fun l hl => by
    have h1 := (tendsto_ch_mul_cdec h.pos h.le hl).const_mul (C * (ℓ / 2) / 12)
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [abs_ceta h.pos hσ]; ring
  have hc0 : Continuous fun t : ℝ => F t := by
    have := continuous_comp_vcurve h.pos hσ hd (u := 0) ⟨le_rfl, zero_le_one⟩
    simpa [vcurve] using this
  have hc1 := continuous_comp_vcurve h.pos hσ hd one_mem_Icc
  have hdom := integrable_cdec.const_mul (C * (ℓ / 2))
  refine integral_vcurve (isOpen_cOmega ε) (starZero_cOmega h.pos) hd (hasDerivAt_ceta ε σ)
    (fun t u hu => vcurve_mem h.pos hσ t hu) hb (hlim _ tendsto_sq_atBot)
    (hlim _ tendsto_sq_atTop) ?_ ?_
  · refine hdom.mono' hc0.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have := hb t 0 ⟨le_rfl, zero_le_one⟩
    simpa [vcurve] using this
  · refine (hdom.mul_const 2).mono' (hc1.mul (continuous_cspeed ε σ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb t 1 one_mem_Icc) (norm_speed_le h.pos h.le hσ t) (norm_nonneg _)
      (by have := cdec_pos t; positivity)

/-- The function `f_x(s) = K_x(T⁻¹(s))`. -/
def fx (h : MassData ε ℓ S) (x s : ℝ) : ℂ := cKr ε x (h.homeo.symm s)

theorem continuous_fx (h : MassData ε ℓ S) (x : ℝ) : Continuous (h.fx x) :=
  continuous_ofReal.comp ((continuous_cKr h.pos x).comp h.homeo.symm.continuous)

/-- The Fourier transform of `f_x` after the change of variable `s = T(t)`. -/
theorem fourier_fx (h : MassData ε ℓ S) (x y : ℝ) :
    𝓕 (h.fx x) y = ∫ t : ℝ, cK ε x t * cRho ε ℓ S t *
      cexp (2 * Real.pi * I * -(y : ℂ) * cT ε ℓ S t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun t _ => (h.hasDerivAt_rT t).hasDerivWithinAt) h.strictMono_rT.injective.injOn
    fun v => cexp ((-2 * Real.pi * v * y : ℝ) * I) • h.fx x v
  rw [image_univ, h.surjective_rT.range_eq, setIntegral_univ, setIntegral_univ] at h1
  rw [h1]
  congr 1 with t
  have h2 : h.homeo.symm (rT ε ℓ S t) = t := h.homeo.symm_apply_apply t
  rw [abs_of_pos (h.rRho_pos t), fx, h2, cK_ofReal, cRho_ofReal, h.cT_ofReal, real_smul,
    smul_eq_mul]
  have e : ((-2 * Real.pi * rT ε ℓ S t * y : ℝ) : ℂ) * I =
      2 * Real.pi * I * -(y : ℂ) * rT ε ℓ S t := by push_cast; ring
  rw [e]; ring

theorem fourier_fx_nat (h : MassData ε ℓ S) (x : ℝ) (j : ℕ) :
    𝓕 (h.fx x) (((j : ℤ) : ℝ)) = ∫ t : ℝ, cK ε x t * cRho ε ℓ S t * cw ε ℓ S (-1) t ^ j := by
  rw [h.fourier_fx]
  congr 1 with t
  rw [cw, ← exp_natCast_mul]
  congr 2
  push_cast; ring

theorem fourier_fx_neg (h : MassData ε ℓ S) (x : ℝ) (j : ℕ) :
    𝓕 (h.fx x) ((-(j : ℤ) : ℤ) : ℝ) = ∫ t : ℝ, cK ε x t * cRho ε ℓ S t * cw ε ℓ S 1 t ^ j := by
  rw [h.fourier_fx]
  congr 1 with t
  rw [cw, ← exp_natCast_mul]
  congr 2
  push_cast; ring

/-- The decay of `f_x`. -/
theorem fx_isBigO (h : MassData ε ℓ S) (x : ℝ) :
    h.fx x =O[cocompact ℝ] fun s : ℝ => |s| ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_cKr_le h.pos h.le x
  have hℓ := h.ell_pos
  refine IsBigO.of_bound (C * (2 / ℓ) ^ (-(3 / 2) : ℝ)) ?_
  have h0 : ∀ᶠ s : ℝ in cocompact ℝ, s ≠ 0 := by
    have := (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
    filter_upwards [this] with s hs using hs
  filter_upwards [h0] with s hs
  set t := h.homeo.symm s
  have h1 := h.abs_rT_le t
  rw [h.rT_symm] at h1
  have h2 : 0 < 2 / ℓ * |s| := by positivity
  have h3 : 2 / ℓ * |s| ≤ |t| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]; linarith
  have h4 : cdec t ≤ |t| ^ (-(3 / 2) : ℝ) := by
    have h5 : |t| ^ (-(3 / 2) : ℝ) = (t ^ 2) ^ (-(3 / 4) : ℝ) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]; norm_num
    rw [h5]
    exact Real.rpow_le_rpow_of_nonpos (by have := h2.trans_le h3; rw [← sq_abs]; positivity)
      (by linarith) (by norm_num)
  have h6 : |t| ^ (-(3 / 2) : ℝ) ≤ (2 / ℓ * |s|) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos h2 h3 (by norm_num)
  rw [Real.mul_rpow (by positivity) (abs_nonneg s)] at h6
  rw [fx, norm_real, Real.norm_of_nonneg (cKr_pos h.pos _ _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), mul_assoc]
  exact (hC t).trans (mul_le_mul_of_nonneg_left (h4.trans h6) hC0.le)

theorem summable_node (h : MassData ε ℓ S) (x : ℝ) : Summable fun n : ℤ => cKr ε x (h.node n) := by
  have h1 := summable_of_isBigO (Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num))
    ((h.fx_isBigO x).comp_tendsto Int.tendsto_coe_cofinite)
  exact (Complex.summable_ofReal).1 h1

end MassData

end HalfLine
