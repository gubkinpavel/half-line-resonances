module

public import HalfLine.Phase
public import HalfLine.LogTail

/-!
# Necessity in Theorem 1.1

The resonances of a potential without eigenvalues satisfy conditions (1.3) and (1.4) of the
manuscript, Section 3.2. The case `w(0) = 0` is reduced to `w(0) ≠ 0` by formula (3.4). A nonzero
potential has infinitely many resonances.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace HalfLine

variable {q : ℝ → ℝ} {S : ℂ → ℕ}

/-- Necessity in Theorem 1.1 if `w(0) ≠ 0`. -/
theorem phaseCondition_of_ne_zero (hq : IsPotential q) (hE : NoEigenvalues q)
    (h0 : jostFunction q 0 ≠ 0) (hS : HasResonanceSet q S) :
    PhaseCondition (phaseQ S 0 (supportEnd q)) (1 / 2 * ∫ t in Set.Ioi 0, q t) := by
  have dw := (jostFunction_spec_main q hq).1
  have hL : 0 ≤ 2 * supportEnd q := by have := supportEnd_nonneg q; positivity
  have hw0 : ∀ z : ℂ, 0 ≤ z.im → jostFunction q z ≠ 0 := fun z hz =>
    jost_ne_zero_of_im_nonneg hq hE h0 hz
  have hP := (phase_derivative_main q hq hE h0 S hS).2
  have hQ : ∀ x, phaseQ S 0 (supportEnd q) x =
      -(deriv (jostFunction q) x / jostFunction q x).im := fun x => by
    rw [hP x, phaseQ]; simp
  constructor
  · refine (memLp_logDeriv hL dw (jost_pw hq) hw0).im.neg.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply, hQ]
    rw [RCLike.im_eq_complex_im, im_ofReal_mul]; ring
  · refine (memLp_log hL dw (jost_pw hq) hw0).im.ae_eq (Eventually.of_forall fun x => ?_)
    have hi := (integrable_logDeriv hL dw (jost_pw hq) hw0).integrableOn (s := Set.Ioi x)
    have h1 : ∫ t in Set.Ioi x, phaseQ S 0 (supportEnd q) t =
        -(∫ t : ℝ in Set.Ioi x, deriv (jostFunction q) t / jostFunction q t).im := by
      simp only [hQ]
      rw [integral_neg]
      congr 1
      exact integral_im hi
    simp only [h1]
    rw [RCLike.im_eq_complex_im, sub_im, im_ofReal_mul, I_mul_im, ofReal_re, neg_im]

/-- The extra point `-i` contributes `1/(1+x²)` to the Poisson density. -/
theorem poisson_addPoint (h : BlaschkeSet S) (x : ℝ) :
    (poisson (addPoint S (-I)) x).toReal = (poisson S x).toReal + 1 / (1 + x ^ 2) := by
  have h1 : poisson (addPoint S (-I)) x = poisson S x + ENNReal.ofReal (1 / (1 + x ^ 2)) := by
    have h2 : ∀ z : ℂ, ((addPoint S (-I) z : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) =
        (S z : ℝ≥0∞) * ENNReal.ofReal (|z.im| / ‖(x : ℂ) - z‖ ^ 2) +
          if z = -I then ENNReal.ofReal (1 / (1 + x ^ 2)) else 0 := fun z => by
      rw [addPoint, Nat.cast_add, add_mul]
      congr 1
      split_ifs with hz
      · have h3 : ‖(x : ℂ) - -I‖ ^ 2 = 1 + x ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
        rw [hz, h3]; simp
      · simp
    rw [poisson, tsum_congr h2, tsum_add, tsum_ite_eq]; rfl
  rw [h1, ENNReal.toReal_add (poisson_lt_top h x).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]

/-- Necessity in Theorem 1.1. -/
theorem phaseCondition_resonances (hq : IsPotential q) (hE : NoEigenvalues q)
    (hS : HasResonanceSet q S) : ∃ m : ℕ, m ≤ 1 ∧ analyticOrderAt (jostFunction q) 0 = m ∧
      PhaseCondition (phaseQ S m (supportEnd q)) (m + 1 / 2 * ∫ t in Set.Ioi 0, q t) := by
  have ha := (jostFunction_spec_main q hq).1.analyticAt 0
  by_cases h0 : jostFunction q 0 = 0
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · refine le_antisymm (by exact_mod_cast jost_order_zero_le hq) ?_
      exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (ha.analyticOrderAt_ne_zero.2 h0))
    · obtain ⟨q₁, hq₁, hE₁, hℓ, h1, -, hS₁, hint⟩ := exists_remove_zero hq hE h0 hS
      have h2 := phaseCondition_of_ne_zero hq₁ hE₁ h1 hS₁
      have h3 : phaseQ (addPoint S (-I)) 0 (supportEnd q₁) = phaseQ S 1 (supportEnd q) := by
        funext x
        rw [phaseQ, phaseQ, poisson_addPoint (blaschkeSet_resonances hq hE hS), hℓ]
        simp
      rw [h3, hint] at h2
      convert h2 using 1
      push_cast; ring
  · refine ⟨0, zero_le_one, ha.analyticOrderAt_eq_zero.2 h0, ?_⟩
    rw [Nat.cast_zero, zero_add]
    exact phaseCondition_of_ne_zero hq hE h0 hS

/-- The Poisson density of a finite multiset tends to zero at infinity. -/
theorem tendsto_poisson_of_finite (hf : {z | S z ≠ 0}.Finite) :
    Tendsto (fun x : ℝ => (poisson S x).toReal) atTop (𝓝 0) := by
  have h1 : ∀ x : ℝ, (poisson S x).toReal =
      ∑ l ∈ hf.toFinset, (S l : ℝ) * (|l.im| / ‖(x : ℂ) - l‖ ^ 2) := fun x => by
    rw [poisson_toReal]
    refine tsum_eq_sum fun l hl => ?_
    rw [show S l = 0 by simpa using hl]; simp
  simp only [h1]
  have h0 : (0 : ℝ) = ∑ _l ∈ hf.toFinset, (0 : ℝ) := Finset.sum_const_zero.symm
  refine h0 ▸ tendsto_finsetSum _ fun l _ => ?_
  have h2 : Tendsto (fun x : ℝ => ‖(x : ℂ) - l‖ ^ 2) atTop atTop := by
    refine (tendsto_pow_atTop two_ne_zero).comp ?_
    refine tendsto_atTop_mono (f := fun x : ℝ => x - ‖l‖) (fun x => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    have := norm_sub_norm_le (x : ℂ) l
    rw [norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self x]
  simpa using (h2.const_div_atTop |l.im|).const_mul (S l : ℝ)

/-- A remark in Section 3.2: a nonzero potential has infinitely many resonances. -/
theorem resonances_infinite_main (q : ℝ → ℝ) (hq : IsPotential q) (hE : NoEigenvalues q)
    (hℓ : 0 < supportEnd q) : {z : ℂ | resonanceMult q z ≠ 0}.Infinite := by
  intro hfin
  set S : ℂ → ℕ := fun z => (resonanceMult q z).toNat
  have dw := (jostFunction_spec_main q hq).1
  have hS : HasResonanceSet q S := fun z => by
    refine (ENat.natCast_toNat ?_).symm
    rw [resonanceMult]
    split_ifs with hz
    · intro h
      have h1 : ∀ᶠ w in 𝓝 z, jostFunction q w = 0 := analyticOrderAt_eq_top.1 h
      have h2 := (dw.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
        (g := 0) (fun _ _ => analyticAt_const) (z₀ := z) h1
      exact jost_ne_zero_real hq one_ne_zero (congrFun h2 _)
    · simp
  have hB := blaschkeSet_resonances hq hE hS
  obtain ⟨m, -, -, h1, -⟩ := phaseCondition_resonances hq hE hS
  have h2 := tendsto_poisson_of_finite (hfin.subset fun z hz h =>
    hz (show (resonanceMult q z).toNat = 0 by rw [h]; rfl))
  have h3 : Tendsto (phaseQ S m (supportEnd q)) atTop (𝓝 (0 + 0 - supportEnd q)) := by
    refine (h2.add ?_).sub_const _
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  have h4 : ∀ᶠ x in atTop, phaseQ S m (supportEnd q) x < -(supportEnd q / 2) :=
    h3.eventually_lt_const (by linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.1 h4
  have h5 := (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
  have h6 : IntegrableOn (fun _ : ℝ => (supportEnd q / 2) ^ 2) (Set.Ici X) := by
    refine (h5.integrableOn (s := Set.Ici X)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have h7 := hX x hx
    have h8 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonpos (by linarith)]
    have h9 : supportEnd q / 2 ≤ -phaseQ S m (supportEnd q) x := by linarith
    gcongr
    calc _ ≤ 1 * -phaseQ S m (supportEnd q) x := by rwa [one_mul]
      _ ≤ _ := by gcongr; linarith
  rw [integrableOn_const_iff] at h6
  simp at h6
  linarith

end HalfLine
