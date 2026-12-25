module

public import HalfLine.Measure

/-!
# Integration of kernels against `ν`

Two general facts for the kernels `G(x,t)` controlled by the Poisson kernels of the points `φ(t)`:
the function `∫ G(x,t) n(t) dt` belongs to `L¹(dx)` (Fubini) and to `L²(dx)`. In the second case the
Cauchy-Schwarz inequality replaces Minkowski's integral inequality of the manuscript.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {ε : ℝ} {G : ℝ → ℝ → ℂ} {n : ℝ → ℂ}

theorem lintegral_pker {p : ℂ} (hp : p.im < 0) :
    ∫⁻ x, ENNReal.ofReal (pker p x) = ENNReal.ofReal Real.pi := by
  rw [← integral_pker hp, ofReal_integral_eq_lintegral_ofReal (integrable_pker hp)
    (Eventually.of_forall fun x => (pker_pos hp x).le)]

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- The Cauchy-Schwarz inequality with the weight `‖n‖`. -/
theorem enorm_integral_sq_le {g : ℝ → ℂ} (hg : Continuous g) (hn : Continuous n) :
    ‖∫ t, g t * n t‖ₑ ^ 2 ≤ (∫⁻ t, ‖n t‖ₑ) * ∫⁻ t, ‖g t‖ₑ ^ 2 * ‖n t‖ₑ := by
  have h1 : ‖∫ t, g t * n t‖ₑ ≤ ∫⁻ t, ‖n t‖ₑ ^ (1 / 2 : ℝ) * (‖g t‖ₑ * ‖n t‖ₑ ^ (1 / 2 : ℝ)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
    rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), eNorm_mul]
    norm_num
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.HolderConjugate.two_two) (f := fun t => ‖n t‖ₑ ^ (1 / 2 : ℝ))
    (g := fun t => ‖g t‖ₑ * ‖n t‖ₑ ^ (1 / 2 : ℝ))
    (hn.eNorm.measurable.pow_const _).aemeasurable
    (hg.eNorm.measurable.mul (hn.eNorm.measurable.pow_const _)).aemeasurable
  have e1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ a b : ℝ≥0∞, (a * b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a ^ 2 * b := fun a b => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1]; norm_num
  simp only [Pi.mul_apply, e1, e2] at h2
  have h3 := pow_le_pow_left₀ (zero_le) (h1.trans h2) 2
  refine h3.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, Nat.cast_ofNat, e1, e1]

/-- The `L²` estimate. -/
theorem memLp_kernel (hε : 0 < ε) (hG : Continuous (Function.uncurry G)) (hn : Continuous n)
    (hni : Integrable n) {B : ℝ → ℝ} (hB0 : ∀ t, 0 ≤ B t) (hBn : Integrable fun t => B t * ‖n t‖)
    (hb : ∀ x t, ‖G x t‖ ^ 2 ≤ B t * pker (cphi ε t) x) :
    MemLp (fun x => ∫ t, G x t * n t) 2 := by
  have hGn : Continuous (Function.uncurry fun x t => G x t * n t) :=
    hG.mul (hn.comp continuous_snd)
  have hm : AEStronglyMeasurable (fun x => ∫ t, G x t * n t) volume :=
    (hGn.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨(hm.norm.pow 2), ?_⟩
  have hx : ∀ x, Continuous (G x) := fun x => hG.comp (Continuous.prodMk_right x)
  have h1 : ∀ x, ‖‖∫ t, G x t * n t‖ ^ 2‖ₑ ≤
      (∫⁻ t, ‖n t‖ₑ) * ∫⁻ t, ‖G x t‖ₑ ^ 2 * ‖n t‖ₑ := fun x => by
    rw [eNorm_pow, eNorm_norm]; exact enorm_integral_sq_le (hx x) hn
  have h2 : ∫⁻ x, ∫⁻ t, ‖G x t‖ₑ ^ 2 * ‖n t‖ₑ ≤
      ENNReal.ofReal Real.pi * ∫⁻ t, ‖B t * ‖n t‖‖ₑ := by
    rw [lintegral_lintegral_swap ((hG.eNorm.measurable.pow_const 2).mul
      (hn.comp continuous_snd).eNorm.measurable).aemeasurable, ← lintegral_const_mul'
      _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    calc ∫⁻ x, ‖G x t‖ₑ ^ 2 * ‖n t‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal (pker (cphi ε t) x) * (ENNReal.ofReal (B t) * ‖n t‖ₑ) := by
          refine lintegral_mono fun x => ?_
          rw [← mul_assoc, enorm_sq_eq,
            ← ENNReal.ofReal_mul (pker_pos (cphi_ofReal_im_neg hε t) x).le]
          gcongr
          rw [mul_comm]; exact hb x t
      _ = ENNReal.ofReal Real.pi * (ENNReal.ofReal (B t) * ‖n t‖ₑ) := by
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top),
            lintegral_pker (cphi_ofReal_im_neg hε t)]
      _ ≤ _ := by
          rw [eNorm_mul, eNorm_norm, Real.eNorm_of_nonneg (hB0 t)]
  change ∫⁻ x, ‖‖∫ t, G x t * n t‖ ^ 2‖ₑ < ⊤
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_const_mul' _ _ hni.2.ne]
  exact ENNReal.mul_lt_top hni.2 (h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBn.2))

/-- The `L¹` estimate and Fubini's theorem. -/
theorem integrable_kernel (hε : 0 < ε) (hG : Continuous (Function.uncurry G)) (hn : Continuous n)
    (hni : Integrable n) {C : ℝ} (hb : ∀ x t, ‖G x t‖ ≤ C * pker (cphi ε t) x)
    {c : ℂ} (hc : ∀ t, ∫ x, G x t = c) :
    Integrable (fun x => ∫ t, G x t * n t) ∧ ∫ x, ∫ t, G x t * n t = c * ∫ t, n t := by
  have hGn : Continuous (Function.uncurry fun x t => G x t * n t) :=
    hG.mul (hn.comp continuous_snd)
  have hx : ∀ t, Integrable fun x => G x t := fun t =>
    ((integrable_pker (cphi_ofReal_im_neg hε t)).const_mul C).mono'
      (hG.comp (Continuous.prodMk_left t)).aestronglyMeasurable
      (Eventually.of_forall fun x => hb x t)
  have hprod : Integrable (Function.uncurry fun x t => G x t * n t) (volume.prod volume) := by
    rw [integrable_prod_iff' hGn.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => (hx t).mul_const (n t), ?_⟩
    refine (hni.norm.const_mul (C * Real.pi)).mono'
      ((hGn.comp continuous_swap).norm.aestronglyMeasurable (μ := volume.prod
        volume)).integral_prod_right' (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, norm_mul]
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← integral_pker (cphi_ofReal_im_neg hε t), ← integral_const_mul]
    exact integral_mono (hx t).norm ((integrable_pker (cphi_ofReal_im_neg hε t)).const_mul C)
      fun x => hb x t
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod, ← integral_const_mul]
  congr 1 with t
  rw [integral_mul_const, hc]

end HalfLine
