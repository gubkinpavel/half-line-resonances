module

public import HalfLine.DensitySum
public import HalfLine.CurvePrimitive

/-!
# The function `T` and the unit masses (Section 4.3)

`T` is the primitive of the density `ρ`. On the real line it is an increasing bijection; the masses
are placed at the points `t_n = T⁻¹(n)`. On the curves `t ± i h(t)/12` the function `e^{±2πiT}` is
small.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

local notation "𝕖" => eC

/-- The assumptions of Section 4.3: `ℓ ≥ 12 D(Λ)` and `ℓ ε ≥ 36`. -/
structure MassData (ε ℓ : ℝ) (S : ℂ → ℕ) : Prop extends DeepSet ε S where
  sup_le : 12 * dsup S ≤ ℓ
  big : 36 ≤ ℓ * ε

/-- The primitive `T` of the density in `Ω`. -/
def cT (ε ℓ : ℝ) (S : ℂ → ℕ) : ℂ → ℂ := starPrim (cRho ε ℓ S)

/-- The function `T` on the real line. -/
def rT (ε ℓ : ℝ) (S : ℂ → ℕ) (t : ℝ) : ℝ := (cT ε ℓ S t).re

namespace MassData

variable {ε ℓ : ℝ} {S : ℂ → ℕ}

theorem ell_pos (h : MassData ε ℓ S) : 0 < ℓ := by
  have := h.big
  have := h.pos
  by_contra hc
  push Not at hc
  nlinarith

theorem hasDerivAt_cT (h : MassData ε ℓ S) {z : ℂ} (hz : z ∈ cOmega ε) :
    HasDerivAt (cT ε ℓ S) (cRho ε ℓ S z) z :=
  hasDerivAt_starPrim (isOpen_cOmega ε) (starZero_cOmega h.pos) (h.differentiableOn_cRho ℓ) hz

theorem cT_ofReal (_h : MassData ε ℓ S) (t : ℝ) : cT ε ℓ S t = rT ε ℓ S t := by
  have e : cT ε ℓ S t = ((∫ s in (0 : ℝ)..1, t * rRho ε ℓ S (s * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, cT, starPrim]
    congr 1 with s
    rw [← ofReal_mul, cRho_ofReal, ofReal_mul]
  rw [rT, e, ofReal_re]

theorem hasDerivAt_rT (h : MassData ε ℓ S) (t : ℝ) : HasDerivAt (rT ε ℓ S) (rRho ε ℓ S t) t := by
  have := (h.hasDerivAt_cT (ofReal_mem_cOmega h.pos t)).real_of_complex
  rwa [cRho_ofReal, ofReal_re] at this

theorem rT_zero (_h : MassData ε ℓ S) : rT ε ℓ S 0 = 0 := by
  simp [rT, cT, starPrim_zero]

theorem slope_pos (h : MassData ε ℓ S) : 0 < ℓ / (2 * Real.pi) :=
  div_pos h.ell_pos (by positivity)

theorem rRho_pos (h : MassData ε ℓ S) (t : ℝ) : 0 < rRho ε ℓ S t :=
  h.slope_pos.trans_le (h.rRho_ge h.sup_le t)

theorem strictMono_rT (h : MassData ε ℓ S) : StrictMono (rT ε ℓ S) :=
  strictMono_of_hasDerivAt_pos (fun t => h.hasDerivAt_rT t) h.rRho_pos

theorem continuous_rT (h : MassData ε ℓ S) : Continuous (rT ε ℓ S) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_rT t).continuousAt

theorem rT_sub_ge (h : MassData ε ℓ S) {a b : ℝ} (hab : a ≤ b) :
    ℓ / (2 * Real.pi) * (b - a) ≤ rT ε ℓ S b - rT ε ℓ S a := by
  refine convex_univ.mul_sub_le_image_sub_of_le_deriv h.continuous_rT.continuousOn
    (fun t _ => (h.hasDerivAt_rT t).differentiableAt.differentiableWithinAt) (fun t _ => ?_)
    a (mem_univ _) b (mem_univ _) hab
  rw [(h.hasDerivAt_rT t).deriv]
  exact h.rRho_ge h.sup_le t

theorem abs_rT_le (h : MassData ε ℓ S) (t : ℝ) : |rT ε ℓ S t| ≤ ℓ / 2 * |t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := rT ε ℓ S) (C := ℓ / 2)
    (s := univ) (x := 0) (y := t) (fun x _ => (h.hasDerivAt_rT x).hasDerivWithinAt)
    (fun x _ => h.abs_rRho_le h.sup_le x) convex_univ (mem_univ _) (mem_univ _)
  simpa [h.rT_zero] using this

theorem tendsto_rT_atTop (h : MassData ε ℓ S) : Tendsto (rT ε ℓ S) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop h.slope_pos)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa [h.rT_zero] using h.rT_sub_ge ht

theorem tendsto_rT_atBot (h : MassData ε ℓ S) : Tendsto (rT ε ℓ S) atBot atBot := by
  refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot h.slope_pos)
  filter_upwards [eventually_le_atBot 0] with t ht
  have := h.rT_sub_ge ht
  rw [h.rT_zero] at this
  simp only [id]; linarith

theorem surjective_rT (h : MassData ε ℓ S) : Function.Surjective (rT ε ℓ S) :=
  h.continuous_rT.surjective h.tendsto_rT_atTop h.tendsto_rT_atBot

/-- `T` as a homeomorphism of the real line. -/
def homeo (h : MassData ε ℓ S) : ℝ ≃ₜ ℝ :=
  (h.strictMono_rT.orderIsoOfSurjective _ h.surjective_rT).toHomeomorph

theorem homeo_apply (h : MassData ε ℓ S) (t : ℝ) : h.homeo t = rT ε ℓ S t := rfl

theorem rT_symm (h : MassData ε ℓ S) (s : ℝ) : rT ε ℓ S (h.homeo.symm s) = s :=
  h.homeo.apply_symm_apply s

theorem rT_neg (h : MassData ε ℓ S) (hs : IsSymmetric S) (t : ℝ) :
    rT ε ℓ S (-t) = -rT ε ℓ S t := by
  have hd : ∀ t, HasDerivAt (fun t => rT ε ℓ S (-t) + rT ε ℓ S t) 0 t := fun t => by
    have h1 := ((h.hasDerivAt_rT (-t)).comp t (hasDerivAt_neg t)).add (h.hasDerivAt_rT t)
    convert! h1 using 1
    rw [h.rRho_neg hs]; ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [neg_zero, h.rT_zero, add_zero] at this
  linarith

/-- The points `t_n = T⁻¹(n)`. -/
def node (h : MassData ε ℓ S) (n : ℤ) : ℝ := h.homeo.symm n

theorem node_injective (h : MassData ε ℓ S) : Function.Injective h.node := fun _ _ hmn =>
  Int.cast_injective (h.homeo.symm.injective hmn)

theorem node_neg (h : MassData ε ℓ S) (hs : IsSymmetric S) (n : ℤ) : h.node (-n) = -h.node n := by
  refine h.strictMono_rT.injective ?_
  rw [h.rT_neg hs, node, node, h.rT_symm, h.rT_symm]; push_cast; rfl

/-! ### The curves `γ_±` -/

end MassData

/-- The function `± h/12`; the curves are `γ_±(t) = t ± i h(t)/12`. -/
def ceta (ε σ t : ℝ) : ℝ := σ * ch ε t / 12

/-- The derivative of `ceta`. -/
def ceta' (ε σ t : ℝ) : ℝ := σ * (ε * (2 * t / (𝕖 ^ 2 + t ^ 2))) / 12

theorem hasDerivAt_ceta (ε σ t : ℝ) : HasDerivAt (ceta ε σ) (ceta' ε σ t) t :=
  ((hasDerivAt_ch ε t).const_mul σ).div_const 12

theorem continuous_ceta (ε σ : ℝ) : Continuous (ceta ε σ) :=
  (continuous_const.mul (continuous_ch ε)).div_const 12

theorem continuous_ceta' (ε σ : ℝ) : Continuous (ceta' ε σ) := by
  unfold ceta'
  exact (continuous_const.mul (continuous_const.mul
    ((by fun_prop : Continuous fun t : ℝ => 2 * t).div (by fun_prop)
      fun t => (esq_pos t).ne'))).div_const 12

section Curve

variable {ε σ : ℝ}

theorem abs_ceta (hε : 0 < ε) (hσ : |σ| = 1) (t : ℝ) : |ceta ε σ t| = ch ε t / 12 := by
  rw [ceta, abs_div, abs_mul, hσ, one_mul, abs_of_pos (ch_pos hε t)]; norm_num

theorem abs_ceta'_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hσ : |σ| = 1) (t : ℝ) :
    |ceta' ε σ t| ≤ 1 := by
  rw [ceta', abs_div, abs_mul, hσ, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  linarith [abs_deriv_ch_le hε t]

theorem vcurve_mem (hε : 0 < ε) (hσ : |σ| = 1) (t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    vcurve (ceta ε σ) u t ∈ cOmega ε := by
  change |(vcurve (ceta ε σ) u t).im| < ch ε (vcurve (ceta ε σ) u t).re / 6
  rw [vcurve_re, vcurve_im, abs_mul, abs_ceta hε hσ, abs_of_nonneg hu.1]
  have := ch_pos hε t
  nlinarith [hu.2]

theorem continuous_vcurve (ε σ u : ℝ) : Continuous (vcurve (ceta ε σ) u) := by
  unfold vcurve
  exact continuous_ofReal.add ((continuous_ofReal.comp
    (continuous_const.mul (continuous_ceta ε σ))).mul continuous_const)

theorem norm_speed_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hσ : |σ| = 1) (t : ℝ) :
    ‖(1 + ceta' ε σ t * I : ℂ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  linarith [abs_ceta'_le hε hε' hσ t]

/-- A function holomorphic in `Ω` is continuous along the curves. -/
theorem continuous_comp_vcurve (hε : 0 < ε) (hσ : |σ| = 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (cOmega ε)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Continuous fun t => F (vcurve (ceta ε σ) u t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (hF.continuousOn.continuousAt ((isOpen_cOmega ε).mem_nhds (vcurve_mem hε hσ t hu))).comp
    (continuous_vcurve ε σ u).continuousAt

end Curve

/-- The function `e^{2πiσT}`, `σ = ±1`. -/
def cw (ε ℓ : ℝ) (S : ℂ → ℕ) (σ : ℝ) (z : ℂ) : ℂ := cexp (2 * Real.pi * I * σ * cT ε ℓ S z)

namespace MassData

variable {ε ℓ σ : ℝ} {S : ℂ → ℕ}

theorem differentiableOn_cw (h : MassData ε ℓ S) (σ : ℝ) :
    DifferentiableOn ℂ (cw ε ℓ S σ) (cOmega ε) := fun _ hz =>
  ((h.hasDerivAt_cT hz).differentiableAt.const_mul _).cexp.differentiableWithinAt

/-- `|Im T(t ± iu)| ≥ ℓ u/(2π)`, with the sign of the displacement. -/
theorem im_cT_ge (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ℓ / (2 * Real.pi) * (ch ε t / 12) * u ≤ σ * (cT ε ℓ S (vcurve (ceta ε σ) u t)).im := by
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun v => σ * (cT ε ℓ S (vcurve (ceta ε σ) v t)).im)
      (ch ε t / 12 * (cRho ε ℓ S (vcurve (ceta ε σ) v t)).re) v := fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => vcurve (ceta ε σ) v t) (ceta ε σ t * I) v := by
      have := ((((hasDerivAt_id v).mul_const (ceta ε σ t)).ofReal_comp).mul_const I).const_add
        (t : ℂ)
      convert! this using 1; simp
    have h2 := (h.hasDerivAt_cT (vcurve_mem h.pos hσ t hv)).comp v h1
    have h3 := (imCLM.hasFDerivAt.comp_hasDerivAt v h2).const_mul σ
    convert! h3 using 1
    have hs : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    simp only [imCLM_apply, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, ceta]
    linear_combination -(ch ε t / 12 * (cRho ε ℓ S (vcurve (ceta ε σ) v t)).re) * hs
  have h1 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (f := fun v => σ * (cT ε ℓ S (vcurve (ceta ε σ) v t)).im)
    (C := ℓ / (2 * Real.pi) * (ch ε t / 12))
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [(hd v (interior_subset hv)).deriv, mul_comm]
      exact mul_le_mul_of_nonneg_left (h.re_cRho_ge h.sup_le (vcurve_mem h.pos hσ t
        (interior_subset hv))) (by linarith [ch_pos h.pos t]))
    0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
  have h0 : vcurve (ceta ε σ) 0 t = t := by simp [vcurve]
  simp only [h0, h.cT_ofReal, ofReal_im, mul_zero, sub_zero] at h1
  exact h1

theorem norm_cw_le (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖cw ε ℓ S σ (vcurve (ceta ε σ) u t)‖ ≤ Real.exp (-(ℓ * ch ε t / 12 * u)) := by
  rw [cw, norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 := h.im_cT_ge hσ t hu
  have hpi := Real.pi_pos
  have e : (2 * Real.pi * I * σ * cT ε ℓ S (vcurve (ceta ε σ) u t)).re =
      -(2 * Real.pi) * (σ * (cT ε ℓ S (vcurve (ceta ε σ) u t)).im) := by
    simp; ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)
  have h3 : 2 * Real.pi * (ℓ / (2 * Real.pi) * (ch ε t / 12) * u) = ℓ * ch ε t / 12 * u := by
    field_simp
  linarith

theorem norm_cw_le_one (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ‖cw ε ℓ S σ (vcurve (ceta ε σ) u t)‖ ≤ 1 := by
  refine (h.norm_cw_le hσ t hu).trans (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (mul_nonneg h.ell_pos.le (ch_pos h.pos t).le) hu.1
  linarith

/-- On the curves `γ_±` the function `e^{±2πiT}` is at most `(e² + t²)^{-3}`. -/
theorem norm_cw_one_le (h : MassData ε ℓ S) (hσ : |σ| = 1) (t : ℝ) :
    ‖cw ε ℓ S σ (vcurve (ceta ε σ) 1 t)‖ ≤ ((𝕖 ^ 2 + t ^ 2) ^ 3)⁻¹ := by
  refine (h.norm_cw_le hσ t ⟨zero_le_one, le_rfl⟩).trans ?_
  rw [← Real.exp_log (inv_pos.2 (pow_pos (esq_pos t) 3)), Real.log_inv, Real.log_pow]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := two_le_log t
  have h2 := h.big
  unfold ch
  push_cast
  nlinarith

end MassData

end HalfLine
