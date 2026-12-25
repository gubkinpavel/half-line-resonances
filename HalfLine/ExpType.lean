module

public import HalfLine.TheoremA
public import HalfLine.Uniqueness
public import HalfLine.PaleyWienerCriterion

/-!
# The exponential type of the Jost function

The exponential type of `w` is `2ℓ(q)`: a smaller type gives (2.1) on a smaller interval by the
Phragmén–Lindelöf principle and the Paley–Wiener criterion, and then Theorem A gives a potential with a
smaller support and the same Jost function.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Bornology

namespace HalfLine

variable {q : ℝ → ℝ}

/-- An entire function of type at most `c`, bounded by `M` on the real line, is at most `M e^{c|Im z|}`
in the lower half-plane. -/
theorem norm_le_of_type {F : ℂ → ℂ} (dF : Differentiable ℂ F) {c M : ℝ} (hc : 0 ≤ c)
    (hF : ∀ᶠ z in cocompact ℂ, ‖F z‖ ≤ Real.exp (c * ‖z‖)) (hM : ∀ x : ℝ, ‖F x‖ ≤ M) {z : ℂ}
    (hz : z.im ≤ 0) : ‖F z‖ ≤ M * Real.exp (-c * z.im) := by
  set f : ℂ → ℂ := fun w => F (-I * w) * cexp (-c * w)
  have df : Differentiable ℂ f :=
    (dF.comp (differentiable_id.const_mul (-I))).mul (by fun_prop)
  have ht : Tendsto (fun w : ℂ => -I * w) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.mulLeft₀ (-I) (neg_ne_zero.2 I_ne_zero)).isClosedEmbedding.tendsto_cocompact
  have hev := ht.eventually hF
  have hn : ∀ w : ℂ, ‖f w‖ = ‖F (-I * w)‖ * Real.exp (-c * w.re) := fun w => by
    simp only [f]; rw [norm_mul, Complex.norm_exp]; congr 2
    rw [← ofReal_neg, re_ofReal_mul]
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := f) (C := M) (z := I * z)
    df.diffContOnCl ⟨1, by norm_num, 2 * c, ?_⟩ ?_ (fun x => ?_) (by simpa using hz)
  · rw [hn] at h
    have e1 : -I * (I * z) = z := by linear_combination -z * I_sq
    have e2 : (I * z).re = -z.im := by simp
    rw [e1, e2] at h
    have h3 : Real.exp (-c * -z.im) * Real.exp (-c * z.im) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    calc ‖F z‖ = ‖F z‖ * Real.exp (-c * -z.im) * Real.exp (-c * z.im) := by
          rw [mul_assoc, h3, mul_one]
      _ ≤ _ := by gcongr
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.filter_mono inf_le_left ?_)
    rw [← Metric.cobounded_eq_cocompact] at hev
    filter_upwards [hev] with w hw
    rw [hn, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    have h1 : -c * w.re ≤ c * ‖w‖ := by
      have := (abs_le.1 (abs_re_le_norm w)).1
      nlinarith
    calc _ ≤ Real.exp (c * ‖-I * w‖) * Real.exp (c * ‖w‖) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; simp; ring
  · refine ⟨1, eventually_map.2 ?_⟩
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atTop_atTop
    filter_upwards [h1.eventually hev, eventually_ge_atTop 0] with x hx hx0
    rw [hn, ofReal_re]
    have e : ‖-I * (x : ℂ)‖ = x := by simp [abs_of_nonneg hx0]
    rw [e] at hx
    calc _ ≤ Real.exp (c * x) * Real.exp (-c * x) := by gcongr
      _ = 1 := by rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  · rw [hn]
    have e : -I * (x * I) = (x : ℂ) := by linear_combination -(x : ℂ) * I_sq
    rw [e]
    simpa using hM x

/-- A Jost function with a smaller type. -/
theorem supportEnd_le_of_type (hq : IsPotential q) {c : ℝ} (hc : 0 < c)
    (hF : ∀ᶠ z in cocompact ℂ, ‖jostFunction q z‖ ≤ Real.exp (c * ‖z‖)) :
    2 * supportEnd q ≤ c := by
  have dw := differentiable_jost hq
  have hℓ := supportEnd_nonneg q
  set b : ℝ := 1 / 2 * ∫ t in Set.Ioi 0, q t
  have hpw := jost_pw hq
  -- the Jost function is bounded in the closed upper half-plane
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖jostFunction q z‖ ≤ M := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      dw.continuous.continuousOn
    refine ⟨max M₁ (nrm q * Real.exp (nrm q) + 1), fun z hz => ?_⟩
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact (hM₁ z (by simpa using h)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := norm_jost_sub_one_le_upper hq h.le hz
      have h2 : nrm q * Real.exp (nrm q) / ‖z‖ ≤ nrm q * Real.exp (nrm q) :=
        div_le_self (mul_nonneg (nrm_nonneg q) (Real.exp_pos _).le) h.le
      have h3 := norm_add_le (jostFunction q z - 1) 1
      rw [sub_add_cancel, norm_one] at h3
      linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hall : ∀ z : ℂ, ‖jostFunction q z‖ ≤ M * Real.exp (max (-0 * z.im) (-c * z.im)) := by
    intro z
    rcases le_total 0 z.im with h | h
    · rw [max_eq_left (by nlinarith)]
      simpa using hM z h
    · rw [max_eq_right (by nlinarith)]
      exact norm_le_of_type dw hc.le hF (fun x => hM x (by simp)) h
  have hpw' : IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * b) 0 (2 * (c / 2)) := by
    refine isPaleyWiener_of_growth (C := M + 1 + |b|) (N := 1) (by linarith)
      (hpw.differentiable (by linarith)) (hpw.memLp (by linarith)) fun z => ?_
    rw [show 2 * (c / 2) = c by ring]
    set E := Real.exp (max (-0 * z.im) (-c * z.im))
    have hE : 1 ≤ E := Real.one_le_exp (by simp)
    have h1 : ‖jostFunction q z - 1‖ ≤ M * E + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [hall z]
    have h2 : ‖I * (b : ℂ)‖ = |b| := by simp
    have hz := norm_nonneg z
    have hb := abs_nonneg b
    calc _ ≤ ‖z‖ * (M * E + 1) + |b| := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, h2]; gcongr
      _ ≤ ‖z‖ * (M * E + E) + |b| * E := by
          gcongr
          exact le_mul_of_one_le_right hb hE
      _ ≤ (M + 1 + |b|) * (1 + ‖z‖) ^ 1 * E := by
          have h3 : 0 ≤ (M + 1 + |b| * ‖z‖) * E := by positivity
          rw [pow_one]
          calc _ ≤ ‖z‖ * (M * E + E) + |b| * E + (M + 1 + |b| * ‖z‖) * E := by linarith
            _ = _ := by ring
  -- Theorem A on the smaller interval
  obtain ⟨K, hK, hE⟩ := exists_hasEigenvalues hq
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := (jost_iff_eigen_main (supportEnd q + 1) (by linarith) K hK
    (jostFunction q)).1 ⟨q, hq, by linarith, hE, rfl⟩
  obtain ⟨p, hp, hpl, -, hpw2⟩ := (jost_iff_eigen_main (c / 2) (by linarith) K hK
    (jostFunction q)).2 ⟨g1, g2, g3, g4, g5, g6, g7, b, hpw'⟩
  have h1 := supportEnd_congr (jost_injective_main p q hp hq hpw2)
  linarith

/-- `jost_type` of `Challenge.lean`. -/
theorem jost_type_main (q : ℝ → ℝ) (hq : IsPotential q) :
    HasExpType (jostFunction q) (2 * supportEnd q) ∧ ∀ ℓ b : ℝ, 0 ≤ ℓ →
      IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * b) 0 (2 * ℓ) →
      2 * b = ∫ t in Set.Ioi 0, q t := by
  have hℓ := supportEnd_nonneg q
  refine ⟨le_antisymm ?_ ?_, fun ℓ b h0 h => ?_⟩
  · -- the upper estimate
    set A := nrm q * Real.exp (nrm q)
    have hA : 0 ≤ A := mul_nonneg (nrm_nonneg q) (Real.exp_pos _).le
    have hlim : Tendsto (fun z : ℂ => ((‖z‖⁻¹ * Real.log (A + 1) + 2 * supportEnd q : ℝ) : EReal))
        (cocompact ℂ) (𝓝 ((2 * supportEnd q : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ?_
      have := ((tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop.mul_const
        (Real.log (A + 1))).add_const (2 * supportEnd q)
      simpa using this
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z hz
    have hz0 : 0 < ‖z‖ := by linarith
    have h1 : ‖jostFunction q z‖ ≤ Real.exp (Real.log (A + 1) + 2 * supportEnd q * ‖z‖) := by
      have h2 := norm_jost_sub_one_le hq hz
      have h3 := norm_add_le (jostFunction q z - 1) 1
      rw [sub_add_cancel, norm_one] at h3
      have h4 : sig z * supportEnd q ≤ 2 * supportEnd q * ‖z‖ := by
        have h5 : sig z ≤ 2 * ‖z‖ := max_le (by positivity) (by
          have := (abs_le.1 (abs_im_le_norm z)).1; linarith)
        nlinarith
      have h5 : 1 ≤ Real.exp (2 * supportEnd q * ‖z‖) := Real.one_le_exp (by positivity)
      rw [Real.exp_add, Real.exp_log (by positivity)]
      calc _ ≤ ‖z‖⁻¹ * (A * Real.exp (sig z * supportEnd q)) + 1 := h3.trans (by gcongr)
        _ ≤ 1 * (A * Real.exp (2 * supportEnd q * ‖z‖)) + Real.exp (2 * supportEnd q * ‖z‖) := by
          gcongr; exact inv_le_one_of_one_le₀ hz
        _ = _ := by ring
    have h2 : ENNReal.log ‖jostFunction q z‖ₑ ≤
        ((Real.log (A + 1) + 2 * supportEnd q * ‖z‖ : ℝ) : EReal) := by
      have h4 : ‖jostFunction q z‖ₑ ≤
          EReal.exp ((Real.log (A + 1) + 2 * supportEnd q * ‖z‖ : ℝ) : EReal) := by
        rw [EReal.exp_coe, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h1
      simpa using ENNReal.log_monotone h4
    refine (mul_le_mul_of_nonneg_left h2
      (by exact_mod_cast (by positivity : (0 : ℝ) ≤ ‖z‖⁻¹))).trans (le_of_eq ?_)
    rw [← EReal.coe_mul]
    congr 1; field_simp
  · -- the lower estimate
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hc2' : c < 2 * supportEnd q := by exact_mod_cast hc2
    have hev := eventually_lt_of_limsup_lt hc1 (by isBoundedDefault)
    have hgrow : ∀ c' : ℝ, c ≤ c' → ∀ᶠ z in cocompact ℂ,
        ‖jostFunction q z‖ ≤ Real.exp (c' * ‖z‖) := fun c' hc' => by
      filter_upwards [hev, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1]
        with z h1 hz
      have hz0 : 0 < ‖z‖ := by linarith
      by_cases h0 : jostFunction q z = 0
      · rw [h0, norm_zero]; positivity
      have h2 : ENNReal.log ‖jostFunction q z‖ₑ = ((Real.log ‖jostFunction q z‖ : ℝ) : EReal) := by
        rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 h0)]
      rw [h2, ← EReal.coe_mul, EReal.coe_lt_coe_iff, inv_mul_lt_iff₀ hz0] at h1
      rw [← Real.exp_log (norm_pos_iff.2 h0)]
      refine Real.exp_le_exp.2 (h1.le.trans ?_)
      rw [mul_comm]; gcongr
    rcases hℓ.eq_or_lt with h0 | h0
    · -- the zero potential
      have h1 : ∀ᶠ z : ℂ in cocompact ℂ, False := by
        have hs : ∀ z, jostFunction q z = 1 := fun z => by
          rw [jostFunction_eq hq]; exact (jostA_right hq z h0.symm.le).1
        filter_upwards [hgrow c le_rfl,
          (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z h2 h3
        rw [hs, norm_one, ← Real.exp_zero, Real.exp_le_exp] at h2
        nlinarith
      exact (NeBot.ne inferInstance) (eventually_false_iff_eq_bot.1 h1)
    · set c' := max c (supportEnd q)
      have h1 := supportEnd_le_of_type hq (lt_max_of_lt_right h0) (hgrow c' (le_max_left _ _))
      have h2 : c' < 2 * supportEnd q := max_lt hc2' (by linarith)
      linarith
  · have := pw_const_unique (by linarith) (by linarith) h (jost_pw hq)
    rw [this]; ring

end HalfLine
