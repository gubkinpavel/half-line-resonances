module

public import HalfLine.InnerFactor
public import HalfLine.JostPW
public import HalfLine.ExpType

/-!
# The inner function of a potential

For a potential `q` without eigenvalues and with `w(0) ≠ 0` the Jost function satisfies the
conditions `InnerData`. Since the exponential type of `w` is `2ℓ(q)`, the exponential factor in the
factorization of `I(z) = e^{-2iℓz} w(z)/w(-z)` is trivial, so that `I` is the Blaschke product of the
resonances (`jost_eq_blaschke`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

/-- `F(z) = 1 + O(1/z)` for a function with (2.1). -/
theorem norm_sub_one_le_of_pw {F : ℂ → ℂ} {b L : ℝ} (hL : 0 ≤ L)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖z‖ * ‖F z - 1‖ ≤ C * Real.exp (L * max 0 (-z.im)) := by
  obtain ⟨C, hC0, hC⟩ := h.norm_le hL
  refine ⟨C + |b|, by positivity, fun z => ?_⟩
  have h1 := hC z
  have e : max (-0 * z.im) (-L * z.im) = L * max 0 (-z.im) := by
    rw [mul_max_of_nonneg _ _ hL]; congr 1 <;> ring
  rw [e] at h1
  have h2 : 1 ≤ Real.exp (L * max 0 (-z.im)) := Real.one_le_exp (by positivity)
  have h3 : ‖I * (b : ℂ)‖ = |b| := by simp
  calc ‖z‖ * ‖F z - 1‖ = ‖(z * (F z - 1) - I * b) + I * b‖ := by rw [sub_add_cancel, norm_mul]
    _ ≤ C * Real.exp (L * max 0 (-z.im)) + |b| * 1 := by
        rw [mul_one, ← h3]; exact (norm_add_le _ _).trans (by gcongr)
    _ ≤ _ := by rw [add_mul]; gcongr

/-- The growth of a function with (2.1). -/
theorem norm_le_of_pw {F : ℂ → ℂ} {b L : ℝ} (hL : 0 ≤ L) (hF : Continuous F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L) : ∃ C : ℝ, ∀ z : ℂ,
      ‖F z‖ ≤ C * Real.exp (L * max 0 (-z.im)) := by
  obtain ⟨C, hC0, hC⟩ := norm_sub_one_le_of_pw hL h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max M (1 + C), fun z => ?_⟩
  have h2 : 1 ≤ Real.exp (L * max 0 (-z.im)) := Real.one_le_exp (by positivity)
  rcases le_total ‖z‖ 1 with hz | hz
  · have h3 := hM z (by simpa using hz)
    have h4 : 0 ≤ M := (norm_nonneg _).trans h3
    calc _ ≤ M * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h3 : ‖F z - 1‖ ≤ C * Real.exp (L * max 0 (-z.im)) :=
      (le_mul_of_one_le_left (norm_nonneg _) hz).trans (hC z)
    have h4 : ‖F z‖ ≤ ‖F z - 1‖ + 1 := by simpa using norm_add_le (F z - 1) 1
    calc _ ≤ (1 + C) * Real.exp (L * max 0 (-z.im)) := by linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The lower bound for a function with (2.1) without zeros in the closed upper half-plane. -/
theorem le_norm_of_pw {F : ℂ → ℂ} {b L : ℝ} (hL : 0 ≤ L) (hF : Continuous F)
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L)
    (h0 : ∀ z : ℂ, 0 ≤ z.im → F z ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im → c ≤ ‖F z‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_sub_one_le_of_pw hL h
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (2 * C + 1) ∩ {z | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn ⟨0, by simp; positivity⟩ hF.norm.continuousOn
  refine ⟨min ‖F z₀‖ (1 / 2), lt_min (norm_pos_iff.2 (h0 z₀ hz₀.2)) (by norm_num), fun z hz => ?_⟩
  rcases le_total ‖z‖ (2 * C + 1) with h1 | h1
  · exact (min_le_left _ _).trans (hmin ⟨by simpa using h1, hz⟩)
  · refine (min_le_right _ _).trans ?_
    have h2 := hC z
    rw [max_eq_left (by linarith), mul_zero, Real.exp_zero, mul_one] at h2
    have h3 : ‖F z - 1‖ ≤ 1 / 2 := by
      by_contra h4
      rw [not_le] at h4
      nlinarith [norm_nonneg (F z - 1)]
    have h4 : 1 ≤ ‖F z‖ + ‖F z - 1‖ := by
      have := norm_sub_le (F z) (F z - 1)
      rwa [sub_sub_cancel, norm_one] at this
    linarith

/-- The exponential type from an upper estimate. -/
theorem HasExpType.le_of_norm_le {F : ℂ → ℂ} {τ m C : ℝ} (h : HasExpType F τ)
    (hF : ∀ z, ‖F z‖ ≤ C * Real.exp (m * ‖z‖)) : τ ≤ m := by
  refine le_of_forall_pos_le_add fun e he => ?_
  rw [← EReal.coe_le_coe_iff, ← h]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  set C' := max C 1
  have h1 : ∀ᶠ z : ℂ in cocompact ℂ, max 1 (Real.log C' / e) ≤ ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop _
  filter_upwards [h1] with z hz
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz2 : Real.log C' ≤ ‖z‖ * e := by
    have := (le_max_right _ _).trans hz
    rwa [div_le_iff₀ he] at this
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2 : ‖F z‖ ≤ Real.exp (‖z‖ * (m + e)) := by
    calc ‖F z‖ ≤ C' * Real.exp (m * ‖z‖) := (hF z).trans (by gcongr; exact le_max_left _ _)
      _ = Real.exp (Real.log C' + m * ‖z‖) := by rw [Real.exp_add, Real.exp_log hC']
      _ ≤ _ := by gcongr; linarith
  have h3 : ENNReal.log ‖F z‖ₑ ≤ ((‖z‖ * (m + e) : ℝ) : EReal) := by
    have h4 : ‖F z‖ₑ ≤ EReal.exp ((‖z‖ * (m + e) : ℝ) : EReal) := by
      rw [EReal.exp_coe, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h2
    simpa using ENNReal.log_monotone h4
  calc ((‖z‖⁻¹ : ℝ) : EReal) * ENNReal.log ‖F z‖ₑ
      ≤ ((‖z‖⁻¹ : ℝ) : EReal) * ((‖z‖ * (m + e) : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left h3 (by exact_mod_cast (by positivity : (0 : ℝ) ≤ ‖z‖⁻¹))
    _ = ((m + e : ℝ) : EReal) := by
        rw [← EReal.coe_mul, inv_mul_cancel_left₀ (by positivity)]

section Potential

variable {q : ℝ → ℝ} {S : ℂ → ℕ}

/-- (2.1) on `[0,2ℓ']` implies `ℓ(q) ≤ ℓ'`. -/
theorem supportEnd_le_of_pw (hq : IsPotential q) {b L : ℝ} (hL : 0 ≤ L)
    (h : IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * b) 0 L) :
    2 * supportEnd q ≤ L := by
  obtain ⟨C, hC⟩ := norm_le_of_pw hL (jostFunction_spec_main q hq).1.continuous h
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  refine (jost_type_main q hq).1.le_of_norm_le (C := C) fun z => (hC z).trans ?_
  gcongr
  exact max_le (norm_nonneg _) ((neg_le_abs _).trans (abs_im_le_norm z))

theorem resonance_order (hS : HasResonanceSet q S) {z : ℂ} (hz : z.im < 0) :
    analyticOrderAt (jostFunction q) z = S z := by
  have := hS z
  rwa [resonanceMult, ite_eq_left hz] at this

theorem resonance_low (hS : HasResonanceSet q S) : InLowerHalfPlane S := fun z hz => by
  by_contra h
  have := hS z
  rw [resonanceMult, ite_eq_right h] at this
  exact hz (by exact_mod_cast this.symm)

theorem isSymmetric_resonances (hq : IsPotential q) (hS : HasResonanceSet q S) :
    IsSymmetric S := fun z => by
  by_cases hz : z.im < 0
  · have h1 := analyticOrderAt_neg_conj (jostFunction_spec_main q hq).1 (jost_symm hq) z
    rw [resonance_order hS hz, resonance_order hS (by simpa using hz)] at h1
    exact_mod_cast h1
  · have h1 : S z = 0 := by_contra fun h => hz (resonance_low hS z h)
    have h2 : S (-conj z) = 0 := by_contra fun h => hz (by simpa using resonance_low hS _ h)
    rw [h1, h2]

theorem jost_ne_zero_of_im_nonneg (hq : IsPotential q) (hE : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) : jostFunction q z ≠ 0 := by
  rcases hz.lt_or_eq with h | h
  · exact (noEigenvalues_iff_main q hq).1 hE z h
  · have e : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h.symm]
    rw [e]
    by_cases hx : z.re = 0
    · rw [hx]; exact h0
    · exact jost_ne_zero_real hq hx

theorem innerData_jost (hq : IsPotential q) (hE : NoEigenvalues q) (h0 : jostFunction q 0 ≠ 0)
    (hS : HasResonanceSet q S) : InnerData (jostFunction q) (2 * supportEnd q) S where
  diff := (jostFunction_spec_main q hq).1
  symm := jost_symm hq
  ne _ hz := jost_ne_zero_of_im_nonneg hq hE h0 hz
  bound := norm_le_of_pw (by have := supportEnd_nonneg q; positivity)
    (jostFunction_spec_main q hq).1.continuous (jost_pw hq)
  inv := le_norm_of_pw (by have := supportEnd_nonneg q; positivity)
    (jostFunction_spec_main q hq).1.continuous (jost_pw hq)
    fun _ hz => jost_ne_zero_of_im_nonneg hq hE h0 hz
  order z := by
    by_cases hz : z.im < 0
    · exact resonance_order hS hz
    · rw [((jostFunction_spec_main q hq).1.analyticAt z).analyticOrderAt_eq_zero.2
        (jost_ne_zero_of_im_nonneg hq hE h0 (not_lt.1 hz)),
        by_contra fun h => hz (resonance_low hS z h)]
      rfl

/-- If `ℓ(q) = 0`, the Jost function is one. -/
theorem jost_eq_one_of_supportEnd (hq : IsPotential q) (h : supportEnd q = 0) (z : ℂ) :
    jostFunction q z = 1 := by
  obtain ⟨g, -, hg⟩ := jost_pw hq
  rw [h, mul_zero] at hg
  simp only [intervalIntegral.integral_same] at hg
  have h1 : ∀ z, z * (jostFunction q z - 1) = 0 := fun z => by
    have h2 := hg z
    have h3 := hg 0
    rw [zero_mul, zero_sub, neg_eq_zero] at h3
    rwa [h3, sub_zero] at h2
  have h2 : ∀ z, z ≠ 0 → jostFunction q z = 1 := fun z hz =>
    sub_eq_zero.1 ((mul_eq_zero.1 (h1 z)).resolve_left hz)
  by_cases hz : z = 0
  · refine eq_of_eventuallyEq_punctured (g := fun _ => 1)
      (jostFunction_spec_main q hq).1.continuous.continuousAt continuousAt_const ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact h2 w (by rintro rfl; exact hw hz.symm)
  · exact h2 z hz

/-- `I = B` in the proof of Lemma 3.1, where `I(z) = e^{-2iℓz} w(z)/w(-z)`. -/
theorem jost_eq_blaschke (hq : IsPotential q) (hE : NoEigenvalues q) (h0 : jostFunction q 0 ≠ 0)
    (hS : HasResonanceSet q S) {z : ℂ} (hz : z.im ≤ 0) :
    jostFunction q z = cexp (2 * I * supportEnd q * z) * blaschke S z * jostFunction q (-z) := by
  have hD := innerData_jost hq hE h0 hS
  obtain ⟨a, ha, h⟩ := hD.exists_factor
  suffices a = 0 by
    rw [h z hz, this]; congr 3; push_cast; ring
  by_contra hne
  have ha : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  have hℓ := supportEnd_nonneg q
  rcases hℓ.eq_or_lt with h1 | h1
  · have h2 := jost_eq_one_of_supportEnd hq h1.symm
    have h3 : blaschke S (-I) = 1 := by
      refine Eq.trans (tprod_congr fun l => ?_) tprod_one
      rw [show S l = 0 from not_not.1 ((hD.apply_eq_zero_iff l).not.1 (by rw [h2]; simp)), pow_zero]
    have h4 := congrArg norm (h (-I) (by simp))
    rw [h2, h2, h3, ← h1, mul_one, mul_one, norm_one, norm_exp] at h4
    have h5 : (I * (((2 * 0 : ℝ) : ℂ) - a) * -I).re = -a := by simp
    rw [h5] at h4
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha)
    linarith
  · obtain ⟨C, hC⟩ := hD.bound
    have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
    have h2 : ∀ z, ‖jostFunction q z‖ ≤
        C * Real.exp (max 0 (2 * supportEnd q - a) * ‖z‖) := fun z => by
      rcases le_total 0 z.im with h3 | h3
      · refine (hC z).trans ?_
        rw [max_eq_left (by linarith), mul_zero]
        gcongr; positivity
      · rw [h z h3, norm_mul, norm_mul, norm_exp]
        have h4 := hC (-z)
        rw [neg_im, neg_neg, max_eq_left h3, mul_zero, Real.exp_zero, mul_one] at h4
        have h5 : (I * (((2 * supportEnd q : ℝ) : ℂ) - a) * z).re =
            (2 * supportEnd q - a) * -z.im := by
          rw [← ofReal_sub, mul_assoc, I_mul_re, im_ofReal_mul]; ring
        have h6 : (2 * supportEnd q - a) * -z.im ≤ max 0 (2 * supportEnd q - a) * ‖z‖ := by
          have h7 : -z.im ≤ ‖z‖ := (neg_le_abs _).trans (abs_im_le_norm z)
          have h8 : 0 ≤ -z.im := by linarith
          exact mul_le_mul (le_max_right _ _) h7 h8 (le_max_left _ _)
        calc _ ≤ Real.exp (max 0 (2 * supportEnd q - a) * ‖z‖) * 1 * C := by
              rw [h5]; gcongr; exact norm_blaschke_le_one hD.blaschkeSet h3
          _ = _ := by ring
    have h3 := ((jost_type_main q hq).1).le_of_norm_le h2
    rcases max_cases 0 (2 * supportEnd q - a) with h4 | h4 <;> linarith [h4.1]

end Potential

end HalfLine
