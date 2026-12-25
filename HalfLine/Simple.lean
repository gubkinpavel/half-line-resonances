module

public import HalfLine.FullMain
public import HalfLine.StripLower

/-!
# Corollary 3.2

If `Q` is integrable and square integrable with zero mean and `r = x²Q - β` is square integrable,
then `Q` satisfies the conditions (1.3) and (1.4) of Theorem 1.1. The second one is a Hardy type
inequality for `T(x) = x ∫_x^∞ Q - β = x ∫_x^∞ r(t) t⁻² dt`. It follows from the identity
`(x T²)' = 3T² - 2Tr` and the bound `x T(x)² ≤ ‖r‖² / 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal ComplexConjugate

namespace HalfLine

namespace Simple

variable {Q : ℝ → ℝ} {β : ℝ}

/-- `∫_x^∞ dt/t² = 1/x` and `∫_x^∞ dt/t⁴ = 1/(3x³)`. -/
theorem integral_inv_sq {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi x) ∧ ∫ t in Ioi x, (t ^ 2)⁻¹ = x⁻¹ := by
  have h1 := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hx
  have h2 := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hx
  have e : ∀ t ∈ Ioi x, t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := fun t ht => by
    rw [Real.rpow_neg (hx.trans ht).le]; norm_cast
  refine ⟨h1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h2]
  norm_num [Real.rpow_neg_one]

theorem integral_inv_four {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => ((t ^ 2)⁻¹) ^ 2) (Ioi x) ∧
      ∫ t in Ioi x, ((t ^ 2)⁻¹) ^ 2 = (3 * x ^ 3)⁻¹ := by
  have h1 := integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hx
  have h2 := integral_Ioi_rpow_of_lt (a := -4) (by norm_num) hx
  have e : ∀ t ∈ Ioi x, t ^ (-4 : ℝ) = ((t ^ 2)⁻¹) ^ 2 := fun t ht => by
    rw [Real.rpow_neg (hx.trans ht).le, inv_pow, ← pow_mul]; norm_cast
  refine ⟨h1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h2]
  have h3 : x ^ (-4 + 1 : ℝ) = (x ^ 3)⁻¹ := by
    rw [show (-4 + 1 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [h3, mul_inv]; ring

/-- The pointwise bound `x T(x)² ≤ ‖r‖² / 3`. -/
theorem mul_sq_le (hc : Continuous Q) (hQ : Integrable Q)
    (hr : MemLp (fun x : ℝ => x ^ 2 * Q x - β) 2) {x : ℝ} (hx : 0 < x) :
    x * (x * tail Q x - β) ^ 2 ≤ (∫ t, (t ^ 2 * Q t - β) ^ 2) / 3 := by
  obtain ⟨a1, a2⟩ := integral_inv_sq hx
  obtain ⟨b1, b2⟩ := integral_inv_four hx
  set r : ℝ → ℝ := fun x => x ^ 2 * Q x - β
  have hrc : Continuous r := by fun_prop
  have hr2 : Integrable fun x => r x ^ 2 :=
    (memLp_two_iff_integrable_sq hrc.aestronglyMeasurable).1 hr
  have h1 : tail Q x - β * x⁻¹ = ∫ t in Ioi x, r t * (t ^ 2)⁻¹ := by
    rw [← a2, ← integral_const_mul, tail, ← integral_sub hQ.integrableOn (a1.const_mul β)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : t ≠ 0 := (hx.trans ht).ne'
    simp only [r]; field_simp
  have h2 : |tail Q x - β * x⁻¹| ≤ ∫ t in Ioi x, |r t| * (t ^ 2)⁻¹ := by
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
    refine Eventually.of_forall fun t => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹)]
  have hm : MemLp (fun t : ℝ => (t ^ 2)⁻¹) 2 (volume.restrict (Ioi x)) :=
    (memLp_two_iff_integrable_sq a1.aestronglyMeasurable).2 b1
  have h3 := integral_mul_sq_le (μ := volume.restrict (Ioi x)) (u := fun t => |r t|)
    (v := fun t => (t ^ 2)⁻¹) (fun t => abs_nonneg _) (fun t => by positivity)
    (hr.restrict _).abs hm
  simp only [sq_abs] at h3
  have h4 : ∫ t in Ioi x, r t ^ 2 ≤ ∫ t, r t ^ 2 :=
    setIntegral_le_integral hr2 (Eventually.of_forall fun t => sq_nonneg _)
  rw [b2] at h3
  have h5 : (tail Q x - β * x⁻¹) ^ 2 ≤ (∫ t, r t ^ 2) * (3 * x ^ 3)⁻¹ := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (h3.trans (by gcongr))
  have h6 : x * (x * tail Q x - β) ^ 2 = x ^ 3 * (tail Q x - β * x⁻¹) ^ 2 := by field_simp
  rw [h6]
  calc _ ≤ x ^ 3 * ((∫ t, r t ^ 2) * (3 * x ^ 3)⁻¹) := by gcongr
    _ = (∫ t, r t ^ 2) / 3 := by field_simp

/-- The Hardy type inequality: `T` is square integrable. -/
theorem memLp_tail (hc : Continuous Q) (hQ : Integrable Q) (h0 : ∫ x, Q x = 0)
    (he : ∀ x, Q (-x) = Q x) (hr : MemLp (fun x : ℝ => x ^ 2 * Q x - β) 2) :
    MemLp (fun x : ℝ => x * tail Q x - β) 2 := by
  set r : ℝ → ℝ := fun x => x ^ 2 * Q x - β
  set T : ℝ → ℝ := fun x => x * tail Q x - β
  have hrc : Continuous r := by fun_prop
  have htc : Continuous (tail Q) := (isPrim_tail hQ).continuous
  have hTc : Continuous T := by fun_prop
  have hr2 : Integrable fun x => r x ^ 2 :=
    (memLp_two_iff_integrable_sq hrc.aestronglyMeasurable).1 hr
  have hD : ∀ x, HasDerivAt (tail Q) (-Q x) x := fun x => (isPrim_tail hQ).hasDerivAt hc.neg x
  have hd : ∀ x, HasDerivAt (fun x => x * T x ^ 2) (3 * T x ^ 2 - 2 * T x * r x) x := fun x => by
    have h1 : HasDerivAt T (1 * tail Q x + x * -Q x) x := ((hasDerivAt_id x).mul (hD x)).sub_const β
    convert! (hasDerivAt_id x).mul (h1.pow 2) using 1
    simp only [T, r, id, Pi.pow_apply]; push_cast; ring
  set R := ∫ t, r t ^ 2
  have hT2 : Integrable fun x => T x ^ 2 := by
    refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun b : ℝ => -b)
      (b := fun b : ℝ => b) (R / 3 + R / 2) (fun b => (hTc.pow 2).integrableOn_Ioc)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    have i1 : IntervalIntegrable (fun x => T x ^ 2) volume (-b) b :=
      (hTc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => r x ^ 2) volume (-b) b :=
      (hrc.pow 2).intervalIntegrable _ _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -b) (b := b)
      (fun x _ => hd x) ((by fun_prop : Continuous fun x => 3 * T x ^ 2 - 2 * T x * r x)
        |>.intervalIntegrable _ _)
    have h2 : T (-b) = T b := by simp only [T]; rw [tail_odd hQ h0 he]; ring
    rw [h2] at h1
    have h3 : b * T b ^ 2 ≤ R / 3 := mul_sq_le hc hQ hr hb
    have h4 : (∫ x in (-b)..b, (2 * T x ^ 2 - r x ^ 2)) ≤
        ∫ x in (-b)..b, (3 * T x ^ 2 - 2 * T x * r x) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun x => 2 * T x ^ 2 - r x ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => 3 * T x ^ 2 - 2 * T x * r x).intervalIntegrable _ _)
        fun x _ => ?_
      nlinarith [sq_nonneg (T x - r x)]
    rw [intervalIntegral.integral_sub (i1.const_mul 2) i2, intervalIntegral.integral_const_mul]
      at h4
    have h5 : ∫ x in (-b)..b, r x ^ 2 ≤ R := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hr2 (Eventually.of_forall fun t => sq_nonneg _)
    simp only [Real.norm_eq_abs, abs_sq]
    linarith
  exact (memLp_two_iff_integrable_sq hTc.aestronglyMeasurable).2 hT2

/-- Dividing `Q + r + β` by `√(1 + x²)` gives (1.3). -/
theorem memLp_sqrt_mul (hc : Continuous Q) (h2 : MemLp Q 2)
    (hr : MemLp (fun x : ℝ => x ^ 2 * Q x - β) 2) :
    MemLp (fun x : ℝ => √(1 + x ^ 2) * Q x) 2 := by
  have h1 : MemLp (fun x : ℝ => |Q x| + |x ^ 2 * Q x - β| + |β| * (√(1 + x ^ 2))⁻¹) 2 :=
    (h2.abs.add hr.abs).add (memLp_inv_sqrt.const_mul |β|)
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hs : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  have hs0 : 0 < √(1 + x ^ 2) := by linarith
  have hs2 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  have e : √(1 + x ^ 2) * Q x =
      Q x * (√(1 + x ^ 2))⁻¹ + (x ^ 2 * Q x - β) * (√(1 + x ^ 2))⁻¹ + β * (√(1 + x ^ 2))⁻¹ := by
    rw [← add_mul, ← add_mul, eq_mul_inv_iff_mul_eq₀ hs0.ne']; linear_combination Q x * hs2
  have hi : (√(1 + x ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hi0 : 0 ≤ (√(1 + x ^ 2))⁻¹ := by positivity
  rw [e, Real.norm_eq_abs]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hi0]
  gcongr
  · exact mul_le_of_le_one_right (abs_nonneg _) hi
  · exact mul_le_of_le_one_right (abs_nonneg _) hi

end Simple

/-- **Corollary 3.2**, a simple sufficient condition. -/
theorem full_of_simple_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hsymm : IsSymmetric S) (ℓ β : ℝ)
    (hℓ : 0 < ℓ) (hfin : ∀ᵐ x : ℝ, poisson S x < ⊤)
    (h1 : Integrable (phaseQ S 0 ℓ)) (h2 : MemLp (phaseQ S 0 ℓ) 2)
    (h0 : ∫ x, phaseQ S 0 ℓ x = 0) (hx : MemLp (fun x : ℝ => x ^ 2 * phaseQ S 0 ℓ x - β) 2) :
    ∃ q : ℝ → ℝ, IsPotential q ∧ NoEigenvalues q ∧ HasResonanceSet q S ∧ supportEnd q = ℓ ∧
      jostFunction q 0 ≠ 0 := by
  have hc : Continuous (phaseQ S 0 ℓ) := continuous_phaseQ (blaschkeSet_of_integrable hS hfin h1)
  have hP : PhaseCondition (phaseQ S 0 ℓ) β := ⟨Simple.memLp_sqrt_mul hc h2 hx,
    Simple.memLp_tail hc h1 h0 (phaseQ_neg hsymm 0 ℓ) hx⟩
  obtain ⟨q, hq, hE, hR, -, ho⟩ := exists_potential_of_phase hS hsymm hfin hℓ zero_le_one hP
  obtain ⟨m₀, -, -, h₀⟩ := phaseCondition_resonances hq hE hR
  refine ⟨q, hq, hE, hR, (phaseCondition_unique hP h₀).1.symm, ?_⟩
  exact ((jostFunction_spec_main q hq).1.analyticAt 0).analyticOrderAt_eq_zero.1 (by rw [ho]; rfl)

end HalfLine
