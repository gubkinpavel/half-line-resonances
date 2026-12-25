module

public import HalfLine.HormanderLimit
public import HalfLine.InterpolationSource
public import HalfLine.InterpolationZeros

/-!
# Solution of the interpolation problem in the plane

The entire function `f = χ p_σ - u`, where `u` is Hörmander's solution of `∂̄u = p_σ ∂̄χ` for the
weight `Ψ`. It vanishes at `-i`, coincides with `p_σ` on `Λ - i` with multiplicities, and
`∫ |f|² e^{-2τ|s|} = o(1)` as `σ → ∞`, where `τ` does not depend on `σ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric
open scoped ENNReal ContDiff

namespace HalfLine

namespace Hormander

variable {S : ℂ → ℕ} {c ε : ℝ}

theorem src_eventuallyEq_zero (hε : 0 < ε) (σ : ℝ) : src ε σ =ᶠ[𝓝 (-I)] fun _ => 0 := by
  have h1 : cutArg ε (-I) < 1 := by simp [cutArg]
  filter_upwards [(contDiff_cutArg hε).continuous.continuousAt.eventually (gt_mem_nhds h1)] with z hz
  rw [src, cut, step_eq_zero (le_of_lt hz), ofReal_zero, zero_mul]

theorem src_eventuallyEq_pSig (hc : 0 < c) (hS : OutsideLogStrip S c) (hε : 0 < ε)
    (hεc : ε ≤ c / 8) (σ : ℝ) {μ : ℂ} (hμ : S (μ + I) ≠ 0) : src ε σ =ᶠ[𝓝 μ] pSig σ := by
  have h1 : 2 < cutArg ε μ := by
    have h2 := four_prof_le hc hεc hS hμ
    simp only [add_re, I_re, add_zero, add_im, I_im] at h2
    have h3 := prof_pos hε μ.re
    rw [cutArg, lt_div_iff₀ h3]
    linarith
  filter_upwards [(contDiff_cutArg hε).continuous.continuousAt.eventually (lt_mem_nhds h1)] with z hz
  rw [src, cut, step_eq_one (le_of_lt hz), ofReal_one, one_mul]

/-- The bound `∫ |f|² e^{-2τ|s|} ≤ C η` for `f = h - u`, where `2τ = A + 2`: it follows from
`Ψ ≤ 2 + (A+2)|s|`. -/
theorem lintegral_exp_le {V : ℂ → ℕ} {A : ℝ} (hV : BlaschkeSet V) (h1 : ∀ z, V z ≠ 0 → z.im ≤ -1)
    (hA0 : 0 ≤ A) {h f : ℂ → ℂ} (hh : Continuous h) {η : ℝ} (hη : 0 ≤ η)
    (h2 : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ≤ ENNReal.ofReal η)
    (h3 : ∫⁻ z, ENNReal.ofReal (‖h z - f z‖ ^ 2 * Real.exp (-psi V A z)) ≤ ENNReal.ofReal η) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-(2 * ((A + 2) / 2) * |z.im|))) ≤
      ENNReal.ofReal ((2 + 2 * Real.exp 2) * η) := by
  have hm : Measurable fun z => ENNReal.ofReal 2 * ENNReal.ofReal (‖h z‖ ^ 2) :=
    ((hh.norm.pow 2).measurable.ennreal_ofReal).const_mul _
  calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-(2 * ((A + 2) / 2) * |z.im|)))
      ≤ ∫⁻ z, (ENNReal.ofReal 2 * ENNReal.ofReal (‖h z‖ ^ 2) +
          ENNReal.ofReal (2 * Real.exp 2) * ENNReal.ofReal (‖h z - f z‖ ^ 2 *
            Real.exp (-psi V A z))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_blaschke_ne_zero hV h1] with z hz
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e1 : ‖f z‖ ^ 2 ≤ 2 * ‖h z‖ ^ 2 + 2 * ‖h z - f z‖ ^ 2 := by
          have b1 : ‖f z‖ ≤ ‖h z‖ + ‖h z - f z‖ := by simpa using norm_sub_le (h z) (h z - f z)
          have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
          nlinarith [sq_nonneg (‖h z‖ - ‖h z - f z‖)]
        set q := Real.exp (-(2 * ((A + 2) / 2) * |z.im|)) with hq
        have e2 : q ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg z.im; nlinarith)
        have e3 : q ≤ Real.exp 2 * Real.exp (-psi V A z) := by
          rw [← Real.exp_add]
          have := psi_le hV hA0 hz
          apply Real.exp_le_exp.2; linarith
        have e0 : 0 < q := Real.exp_pos _
        calc _ ≤ (2 * ‖h z‖ ^ 2 + 2 * ‖h z - f z‖ ^ 2) * q := by gcongr
          _ = 2 * ‖h z‖ ^ 2 * q + 2 * ‖h z - f z‖ ^ 2 * q := by ring
          _ ≤ 2 * ‖h z‖ ^ 2 * 1 + 2 * ‖h z - f z‖ ^ 2 *
              (Real.exp 2 * Real.exp (-psi V A z)) := by gcongr
          _ = _ := by ring
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal η +
          ENNReal.ofReal (2 * Real.exp 2) * ENNReal.ofReal η := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The solution of the interpolation problem before the shift. -/
theorem exists_plane_solution (hD : poissonSup S < ⊤) (hc : 0 < c) (hS : OutsideLogStrip S c)
    (hS0 : InLowerHalfPlane S) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f (-I) = 0 ∧
        (∀ μ : ℂ, (S (μ + I) : ℕ∞) ≤ analyticOrderAt (fun z => f z - pSig σ z) μ) ∧
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-(2 * τ * |z.im|))) ≤ ENNReal.ofReal η := by
  set ε := min (1 / 2) (c / 8) with hεdef
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 / 2 := min_le_left _ _
  have hεc : ε ≤ c / 8 := min_le_right _ _
  have hDV := poissonSup_shiftSet_lt_top hD hc hS
  have h1 : ∀ z, shiftSet S z ≠ 0 → z.im ≤ -1 := fun z hz => shiftSet_im_le hc hS hz
  have hV := blaschkeSet_of_poissonSup h1 hDV
  set A := 4 * (poissonSup (shiftSet S)).toReal
  have hA0 : 0 ≤ A := by positivity
  have hA : ∀ x, 4 * (poisson (shiftSet S) x).toReal ≤ A := fun x => by
    have := ENNReal.toReal_mono hDV.ne (le_iSup (poisson (shiftSet S)) x)
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  refine ⟨(A + 2) / 2, by positivity, fun η hη => ?_⟩
  set η' := η / (2 + 2 * Real.exp 2)
  have hη' : 0 < η' := by positivity
  obtain ⟨σ₀, h2⟩ := src_small hD hc hS hε hε' hεc hA0 hη'
  refine ⟨σ₀, fun σ hσ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 σ hσ
  have hu : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hu1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hae := ae_blaschke_ne_zero hV h1
  obtain ⟨f, hf, hfM⟩ := exists_entire_limit (κ := lapBound) (ψ := psi (shiftSet S) A)
    (Ψ := fun n => psiReg (shiftSet S) A (1 / (n + 1))) (h := src ε σ)
    (fun n => hWeight_psiReg hV h1 hA (hu n))
    (by filter_upwards [hae] with z hz
        exact tendsto_psiReg tendsto_one_div_add_atTop_nhds_zero_nat hz)
    (fun k => ⟨2 + (A + 2) * k, fun n z hz => (psiReg_le hV hA0 (hu n) z).trans (by
      gcongr; exact (abs_im_le_norm z).trans hz)⟩)
    (contDiff_src hε σ) hη'.le (fun n => h3 _ (hu n) (hu1 n))
  have hfin : ∫⁻ z, ENNReal.ofReal (‖src ε σ z - f z‖ ^ 2 * Real.exp (-psi (shiftSet S) A z)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfM
  refine ⟨f, hf, ?_, fun μ => ?_, ?_⟩
  · have h5 := order_ge_of_psi hV h1 (G := fun z => -f z) (μ := -I) (by simp)
      (hf.neg.analyticAt _) ((src_eventuallyEq_zero hε σ).mono fun z hz => by
        change src ε σ z - f z = -f z
        rw [hz, zero_sub]) hfin
    have h6 : (1 : ℕ∞) ≤ (shiftSet S (-I) : ℕ∞) := by
      have : 1 ≤ shiftSet S (-I) := by simp [shiftSet]
      exact_mod_cast this
    have h7 : analyticOrderAt (fun z => -f z) (-I) ≠ 0 := fun h0 => by
      have := h6.trans h5
      rw [h0] at this
      simp at this
    have h8 := (hf.neg.analyticAt (-I)).analyticOrderAt_ne_zero.1 h7
    simpa using h8
  · by_cases hμ : S (μ + I) = 0
    · simp [hμ]
    have h5 := order_ge_of_psi hV h1 (G := fun z => pSig σ z - f z) (μ := μ)
      (by have := hS0 _ hμ; simp at this; linarith)
      (((differentiable_pSig σ).sub hf).analyticAt _)
      ((src_eventuallyEq_pSig hc hS hε hεc σ hμ).mono fun z hz => by
        change src ε σ z - f z = pSig σ z - f z
        rw [hz]) hfin
    have h6 : (S (μ + I) : ℕ∞) ≤ (shiftSet S μ : ℕ∞) := by
      have : S (μ + I) ≤ shiftSet S μ := Nat.le_add_right _ _
      exact_mod_cast this
    have h7 : (fun z => f z - pSig σ z) = -fun z => pSig σ z - f z := by
      ext z; simp
    rw [h7, analyticOrderAt_neg]
    exact h6.trans h5
  · refine (lintegral_exp_le hV h1 hA0 (contDiff_src hε σ).continuous hη'.le h4 hfM).trans_eq ?_
    congr 1
    simp only [η']; field_simp

end Hormander

end HalfLine
