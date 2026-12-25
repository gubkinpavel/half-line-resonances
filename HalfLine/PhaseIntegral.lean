module

public import HalfLine.ReconstructLog
public import HalfLine.Moments

/-!
# The function `D(x) = ∫_x^∞ Q(t) dt`

Consequences of the conditions (1.3), (1.4) for a function `Q` on the real line: `Q ∈ L¹ ∩ L²`,
`∫ Q = 0`, which is (3.7), and, if `Q` is even, `D` is odd and square integrable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

namespace PhaseCondition

variable {Q : ℝ → ℝ} {β : ℝ}

theorem aesm (h : PhaseCondition Q β) : AEStronglyMeasurable Q volume := by
  have h1 := memLp_inv_sqrt.aestronglyMeasurable.mul h.1.aestronglyMeasurable
  refine h1.congr (Eventually.of_forall fun x => ?_)
  have : √(1 + x ^ 2) ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  field_simp

theorem integrable (h : PhaseCondition Q β) : Integrable Q := by
  refine (memLp_inv_sqrt.integrable_mul h.1).congr (Eventually.of_forall fun x => ?_)
  have : √(1 + x ^ 2) ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  field_simp

theorem memLp (h : PhaseCondition Q β) : MemLp Q 2 := by
  refine h.1.mono h.aesm (Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [norm_nonneg (Q x)]

end PhaseCondition

theorem tendsto_tail_atBot {Q : ℝ → ℝ} (hQ : Integrable Q) :
    Tendsto (tail Q) atBot (𝓝 (∫ x, Q x)) := by
  have h := intervalIntegral_tendsto_integral_Iic 0 hQ.integrableOn tendsto_id
  have h1 := h.add_const (∫ x in Ioi 0, Q x)
  rw [intervalIntegral.integral_Iic_add_Ioi hQ.integrableOn hQ.integrableOn] at h1
  refine h1.congr fun x => ?_
  exact intervalIntegral.integral_interval_add_Ioi hQ.integrableOn hQ.integrableOn

/-- (3.7). -/
theorem integral_eq_zero_of_memLp_tail {Q : ℝ → ℝ} {β : ℝ} (hQ : Integrable Q)
    (h : MemLp (fun x : ℝ => x * (∫ t in Ioi x, Q t) - β) 2) : ∫ x, Q x = 0 := by
  by_contra hc
  set c := ∫ x, Q x with hcdef
  have hc0 : 0 < |c| := abs_pos.2 hc
  have h1 : ∀ᶠ x in atBot, |c| / 2 < |tail Q x| :=
    (tendsto_tail_atBot hQ).abs.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ in atBot, x ≤ -((|β| + 1) / (|c| / 2)) := eventually_le_atBot _
  obtain ⟨X, hX⟩ := eventually_atBot.1 (h1.and h2)
  have h3 : ∀ x ∈ Iic X, (1 : ℝ) ≤ (x * (∫ t in Ioi x, Q t) - β) ^ 2 := by
    intro x hx
    obtain ⟨a1, a2⟩ := hX x hx
    have h4 : (|β| + 1) / (|c| / 2) ≤ |x| := by
      have := neg_le_abs x; linarith
    have h5 : |β| + 1 ≤ |x * tail Q x| := by
      rw [abs_mul]
      calc |β| + 1 = (|β| + 1) / (|c| / 2) * (|c| / 2) := by field_simp
        _ ≤ _ := by gcongr
    have h6 : 1 ≤ |x * tail Q x - β| := by
      have := abs_sub_abs_le_abs_sub (x * tail Q x) β; linarith
    rw [← sq_abs]
    exact one_le_pow₀ h6
  have h4 := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  have h5 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic X) := by
    refine h4.integrableOn.mono' (by fun_prop) ?_
    exact (ae_restrict_mem measurableSet_Iic).mono fun x hx => by simpa using h3 x hx
  simp [integrableOn_const_iff] at h5

theorem PhaseCondition.integral_eq_zero {Q : ℝ → ℝ} {β : ℝ} (h : PhaseCondition Q β) :
    ∫ x, Q x = 0 := integral_eq_zero_of_memLp_tail h.integrable h.2

theorem tail_odd {Q : ℝ → ℝ} (hQ : Integrable Q) (h0 : ∫ x, Q x = 0) (he : ∀ x, Q (-x) = Q x)
    (x : ℝ) : tail Q (-x) = -tail Q x := by
  have h1 : tail Q (-x) = ∫ t in Iic x, Q t := by
    have := integral_comp_neg_Iic x Q
    simp only [he] at this
    exact this.symm
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := x) hQ.integrableOn hQ.integrableOn
  rw [h1, tail]; linarith

theorem PhaseCondition.memLp_tail {Q : ℝ → ℝ} {β : ℝ} (h : PhaseCondition Q β) :
    MemLp (fun x => ((tail Q x : ℝ) : ℂ)) 2 := by
  have hc : Continuous fun x => ((tail Q x : ℝ) : ℂ) :=
    continuous_ofReal.comp (isPrim_tail h.integrable).continuous
  refine memLp_of_le_inv (r := 1) (M := |β|) (k := fun x => x * (∫ t in Ioi x, Q t) - β) hc h.2
    fun x hx => ?_
  have hx0 : 0 < |x| := by linarith
  have h1 : |x| * |tail Q x| ≤ |β| + |x * tail Q x - β| := by
    rw [← abs_mul]
    have := abs_add_le β (x * tail Q x - β)
    rwa [add_sub_cancel] at this
  rw [norm_real, Real.norm_eq_abs]
  calc |tail Q x| = |x| * |tail Q x| / |x| := by field_simp
    _ ≤ (|β| + |x * tail Q x - β|) / |x| := by gcongr
    _ = |β| / |x| + |x * tail Q x - β| / |x| := add_div _ _ _
    _ ≤ _ := by gcongr; exact div_le_self (abs_nonneg _) hx

theorem IsPrim.ofReal {F f : ℝ → ℝ} (h : IsPrim F f) :
    IsPrim (fun x => (F x : ℂ)) fun x => (f x : ℂ) := by
  refine ⟨h.loc.mono (continuous_ofReal.comp_aestronglyMeasurable h.loc.aestronglyMeasurable)
    (by simp), fun a b => ?_⟩
  rw [intervalIntegral.integral_ofReal, ← h.eq]; simp

/-- The function `U` exists for every even `Q` with (1.3), (1.4). -/
theorem PhaseCondition.exists_log {Q : ℝ → ℝ} {β : ℝ} (h : PhaseCondition Q β)
    (he : ∀ x, Q (-x) = Q x) : ∃ U, IsPhaseLog U (tail Q) β := by
  have hP := isPrim_tail h.integrable
  refine exists_isPhaseLog hP.continuous (tail_odd h.integrable h.integral_eq_zero he)
    h.memLp_tail hP.ofReal h.memLp.neg.ofReal ?_
  refine h.2.ofReal.ae_eq (Eventually.of_forall fun x => ?_)
  simp [tail]

end HalfLine
