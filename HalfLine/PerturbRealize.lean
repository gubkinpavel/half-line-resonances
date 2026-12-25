module

public import HalfLine.Perturb
public import HalfLine.ExpType

/-!
# Realization of a perturbation

The first half of Lemma 6.1: under (6.2) the function (6.5) is the Jost function of a potential
without eigenvalues whose support ends at `1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

/-- A function which on the ray `-iy` is at least `(e^{2y} - 1) d / (y² + A²)` has type `≥ 2`. -/
theorem two_le_expType {F : ℂ → ℂ} {τ d A : ℝ} (hd : 0 < d) (h : HasExpType F τ)
    (hF : ∀ y : ℝ, 0 < y → (Real.exp (2 * y) - 1) * (d / (y ^ 2 + A ^ 2)) ≤ ‖F (-(y * I))‖) :
    2 ≤ τ := by
  by_contra! hτ
  obtain ⟨c, hc1, hc2⟩ := exists_between hτ
  have hray : Tendsto (fun y : ℝ => -((y : ℂ) * I)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  have hb : 0 < 2 - c := by linarith
  have h1 : ∀ᶠ y : ℝ in atTop, y ^ 2 + A ^ 2 ≤ d / 2 * Real.exp ((2 - c) * y) := by
    have h2 := (isLittleO_pow_exp_pos_mul_atTop (k := 2) hb).add
      ((Asymptotics.isLittleO_const_left (c := A ^ 2)).2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)))))
    filter_upwards [h2.bound (half_pos hd)] with y hy
    simpa [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 + A ^ 2)] using hy
  have h3 : ∀ᶠ y : ℝ in atTop, (c : EReal) ≤
      ((‖(-((y : ℂ) * I))‖⁻¹ : ℝ) : EReal) * ENNReal.log ‖F (-((y : ℂ) * I))‖ₑ := by
    filter_upwards [h1, eventually_gt_atTop 1] with y hy hy1
    have hy0 : 0 < y := by linarith
    have h4 : Real.exp (c * y) ≤ ‖F (-(y * I))‖ := by
      refine le_trans ?_ (hF y hy0)
      have h5 : Real.exp (2 * y) / 2 ≤ Real.exp (2 * y) - 1 := by
        have := Real.add_one_le_exp (2 * y)
        linarith
      have h6 : 0 < y ^ 2 + A ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ h6]
      calc Real.exp (c * y) * (y ^ 2 + A ^ 2)
          ≤ Real.exp (c * y) * (d / 2 * Real.exp ((2 - c) * y)) := by gcongr
        _ = Real.exp (2 * y) / 2 * d := by
          rw [show 2 * y = c * y + (2 - c) * y by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr
    have h7 : ((c * y : ℝ) : EReal) ≤ ENNReal.log ‖F (-((y : ℂ) * I))‖ₑ := by
      rw [← Real.log_exp (c * y), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        ← ofReal_norm]
      exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal h4)
    have h8 : ‖(-((y : ℂ) * I))‖ = y := by simp [abs_of_pos hy0]
    rw [h8]
    calc (c : EReal) = ((y⁻¹ : ℝ) : EReal) * ((c * y : ℝ) : EReal) := by
          rw [← EReal.coe_mul]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by exact_mod_cast (inv_pos.2 hy0).le)
  have h9 := le_limsup_of_frequently_le (hray.frequently (p := fun z : ℂ => (c : EReal) ≤
    ((‖z‖⁻¹ : ℝ) : EReal) * ENNReal.log ‖F z‖ₑ) h3.frequently)
  rw [h] at h9
  exact absurd (EReal.coe_le_coe_iff.1 h9) (by linarith)

variable {ι : Type} [Nonempty ι] {k : ι → ℕ} {d : ι → ℝ}

omit [Nonempty ι] in
/-- `F` has no zeros in the closed upper half-plane. -/
theorem pertF_ne_zero (hd : ∀ j, 0 < d j) (hs : Summable fun j => d j / (Real.pi * k j))
    (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) {z : ℂ} (hz : 0 ≤ z.im) :
    pertF k d z ≠ 0 := by
  intro h
  have := norm_pertF_sub_one_le hd hs hz
  rw [h, zero_sub, norm_neg, norm_one] at this
  linarith

/-- The first half of Lemma 6.1. -/
theorem pert_exists (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) (hsmall : 2 * ∑' j, d j / (Real.pi * k j) < 1) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ supportEnd q = 1 ∧
      jostFunction q = pertF k d := by
  have : Countable ι := hk.countable
  have hs := pert_summable hk hd hd2
  have hne : ∀ z : ℂ, 0 ≤ z.im → pertF k d z ≠ 0 := fun z => pertF_ne_zero hd hs hsmall
  obtain ⟨q, hq, hq1, hqE, hqF⟩ := (jost_iff_main 1 one_pos (pertF k d)).2
    ⟨differentiable_pertF hd hs, pertF_symm k d, fun z hz => hne z hz.le,
      fun x _ => hne x (by simp), by
        rw [((differentiable_pertF hd hs).analyticAt 0).analyticOrderAt_eq_zero.2
          (hne 0 (by simp))]
        exact zero_le,
      0, by simpa using isPaleyWiener_pertF hk hk0 hd hd2⟩
  refine ⟨q, hq, hqE, le_antisymm hq1 ?_, hqF⟩
  have h1 := (jost_type_main q hq).1
  rw [hqF] at h1
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := two_le_expType (hd i) h1 fun y hy => le_pertF_neg_I hk0 hd hs i hy
  linarith

omit [Nonempty ι] in
theorem pert_isPerturbation (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) {q : ℝ → ℝ} (hq : jostFunction q = pertF k d) :
    IsPerturbation q k d := by
  have : Countable ι := hk.countable
  intro z hz
  rw [hq, pertF_eq hk0 hd (pert_summable hk hd hd2) hz]

end HalfLine
