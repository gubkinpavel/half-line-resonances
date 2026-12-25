module

public import HalfLine.PaleyWiener
public import HalfLine.PerturbCos

/-!
# The candidate Jost function of a perturbation

The function (6.5), `F(z) = 1 + ½ (1 - e^{2iz}) S(z)`, where `S` is the sum (6.3). Since
`(1 - e^{2iz}) / (z² - a²) = -a⁻¹ ∫₀² sin (a t) e^{itz} dt` for `a ∈ πℕ`, we define it by an
integral with the continuous density `-∑ (d_j / a_j) sin (a_j t)`; the poles disappear and the estimate
`|F - 1| ≤ 2 ∑ d_j / a_j` in the closed upper half-plane is immediate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

variable {ι : Type}

theorem pert_summable {k : ι → ℕ} {d : ι → ℝ} (hk : Function.Injective k) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) : Summable fun j => d j / (Real.pi * k j) := by
  have h1 : Summable fun j => 1 / (k j : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective hk
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (hd j).le (by positivity)) (fun j => ?_)
    ((hd2.add h1).mul_left (1 / 2))
  have h2 : d j / (Real.pi * k j) ≤ d j * (1 / k j) := by
    rw [mul_one_div]
    rcases Nat.eq_zero_or_pos (k j) with h | h
    · simp [h]
    · have : (0 : ℝ) < k j := by exact_mod_cast h
      gcongr
      · exact (hd j).le
      · nlinarith [Real.pi_gt_three]
  have h3 := two_mul_le_add_sq (d j) (1 / (k j : ℝ))
  rw [one_div_pow] at h3
  linarith

/-- The density of `F - 1`. -/
def pertH (k : ι → ℕ) (d : ι → ℝ) (t : ℝ) : ℝ :=
  -∑' j, d j / (Real.pi * k j) * Real.sin (Real.pi * k j * t)

/-- The candidate Jost function (6.5), extended to the poles of `S`. -/
def pertF (k : ι → ℕ) (d : ι → ℝ) (z : ℂ) : ℂ :=
  1 + ∫ t in (0 : ℝ)..2, (pertH k d t : ℂ) * cexp (I * t * z)

variable {k : ι → ℕ} {d : ι → ℝ}

theorem pert_norm_term_le (hd : ∀ j, 0 < d j) (j : ι) (t : ℝ) :
    ‖d j / (Real.pi * k j) * Real.sin (Real.pi * k j * t)‖ ≤ d j / (Real.pi * k j) := by
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (hd j).le (by positivity))]
  exact mul_le_of_le_one_right (div_nonneg (hd j).le (by positivity)) (Real.abs_sin_le_one _)

theorem continuous_pertH (hd : ∀ j, 0 < d j) (hs : Summable fun j => d j / (Real.pi * k j)) :
    Continuous (pertH k d) :=
  (continuous_tsum (fun j => by fun_prop) hs (pert_norm_term_le hd)).neg

theorem abs_pertH_le (hd : ∀ j, 0 < d j) (hs : Summable fun j => d j / (Real.pi * k j)) (t : ℝ) :
    |pertH k d t| ≤ ∑' j, d j / (Real.pi * k j) := by
  rw [pertH, abs_neg]
  exact tsum_of_norm_bounded hs.hasSum fun j => pert_norm_term_le hd j t

/-- `z ∫ sin (a t) e^{itz} = i a ∫ cos (a t) e^{itz}`, `a = π k`. -/
theorem pert_mul_integral_sin (m : ℕ) (z : ℂ) :
    z * ∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z) =
      I * (Real.pi * m) * ∫ t in (0 : ℝ)..2, (Real.cos (Real.pi * m * t) : ℂ) *
        cexp (I * t * z) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt
      (fun t : ℝ => (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z))
      ((Real.pi * m) * ((Real.cos (Real.pi * m * t) : ℂ) * cexp (I * t * z)) +
        I * z * ((Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin (Real.pi * m * t) : ℂ))
        ((Real.cos (Real.pi * m * t) * (Real.pi * m) : ℝ) : ℂ) t := by
      have := (((hasDerivAt_id t).const_mul (Real.pi * m)).sin).ofReal_comp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => cexp (I * t * z)) (cexp (I * t * z) * (I * z)) t := by
      have := (((hasDerivAt_id t).ofReal_comp.const_mul I).mul_const z).cexp
      simpa using this
    convert h1.mul h2 using 1
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : Real.sin (Real.pi * m * 2) = 0 := by
    rw [show Real.pi * m * 2 = ((m * 2 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  rw [h0] at h
  simp only [ofReal_zero, zero_mul, mul_zero, Real.sin_zero, sub_self] at h
  linear_combination -I * h +
    z * (∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z)) * I_sq

/-- `∫₀² sin (a t) e^{itz} dt = a (e^{2iz} - 1) / (z² - a²)`, `a = π k`. -/
theorem pert_integral_sin (m : ℕ) {z : ℂ} (hz : z ^ 2 ≠ (Real.pi * m : ℂ) ^ 2) :
    ∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z) =
      Real.pi * m * (cexp (2 * I * z) - 1) / (z ^ 2 - (Real.pi * m : ℂ) ^ 2) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt
      (fun t : ℝ => (Real.cos (Real.pi * m * t) : ℂ) * cexp (I * t * z))
      (-(Real.pi * m) * ((Real.sin (Real.pi * m * t) : ℂ) * cexp (I * t * z)) +
        I * z * ((Real.cos (Real.pi * m * t) : ℂ) * cexp (I * t * z))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (Real.cos (Real.pi * m * t) : ℂ))
        ((-Real.sin (Real.pi * m * t) * (Real.pi * m) : ℝ) : ℂ) t := by
      have := (((hasDerivAt_id t).const_mul (Real.pi * m)).cos).ofReal_comp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => cexp (I * t * z)) (cexp (I * t * z) * (I * z)) t := by
      have := (((hasDerivAt_id t).ofReal_comp.const_mul I).mul_const z).cexp
      simpa using this
    convert h1.mul h2 using 1
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : Real.cos (Real.pi * m * 2) = 1 := by
    rw [show Real.pi * m * 2 = (m : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi m
  rw [h0, show I * ((2 : ℝ) : ℂ) * z = 2 * I * z by push_cast; ring] at h
  simp only [ofReal_zero, zero_mul, mul_zero, Real.cos_zero, ofReal_one, one_mul,
    Complex.exp_zero] at h
  have h3 := pert_mul_integral_sin m z
  rw [eq_div_iff (sub_ne_zero.2 hz)]
  linear_combination z * h3 + Real.pi * m * h

theorem norm_cexp_mul_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) (z : ℂ) :
    ‖cexp (I * t * z)‖ ≤ Real.exp (2 * ‖z‖) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

/-- The series of `F - 1`. -/
theorem hasSum_pertF [Countable ι] (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) (z : ℂ) :
    HasSum (fun j => -((d j / (Real.pi * k j) : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..2, (Real.sin (Real.pi * k j * t) : ℂ) * cexp (I * t * z))
      (pertF k d z - 1) := by
  have h : HasSum (fun j => ∫ t in (0 : ℝ)..2, -((d j / (Real.pi * k j) : ℝ) : ℂ) *
      ((Real.sin (Real.pi * k j * t) : ℂ) * cexp (I * t * z)))
      (∫ t in (0 : ℝ)..2, (pertH k d t : ℂ) * cexp (I * t * z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => d j / (Real.pi * k j) * Real.exp (2 * ‖z‖))
      (fun j => Continuous.aestronglyMeasurable (by fun_prop)) (fun j => ?_)
      (Eventually.of_forall fun t _ => hs.mul_right _) (by simp) ?_
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le (by norm_num)] at ht
      rw [← mul_assoc, norm_mul]
      refine mul_le_mul ?_ (norm_cexp_mul_le ht z) (norm_nonneg _)
        (div_nonneg (hd j).le (by positivity))
      rw [neg_mul, norm_neg, ← ofReal_mul, Complex.norm_real]
      exact pert_norm_term_le hd j t
    · refine Eventually.of_forall fun t _ => ?_
      have h1 : Summable fun j => d j / (Real.pi * k j) * Real.sin (Real.pi * k j * t) :=
        Summable.of_norm_bounded hs fun j => pert_norm_term_le hd j t
      have h2 := ((ofRealCLM.hasSum h1.hasSum).neg).mul_right (cexp (I * t * z))
      convert h2 using 1
      · ext j
        simp only [ofRealCLM_apply, ofReal_mul]
        ring
      · simp [pertH]
  simp only [intervalIntegral.integral_const_mul] at h
  simpa [pertF] using h

/-- Off the poles `F` is given by (6.5). -/
theorem pertF_eq [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) {z : ℂ}
    (hz : ∀ j, z ^ 2 ≠ (Real.pi * k j : ℂ) ^ 2) :
    pertF k d z = 1 + 1 / 2 * (1 - cexp (2 * I * z)) * pertS k d z := by
  have h := (hasSum_pertF hd hs z).tsum_eq
  rw [pertS, ← tsum_mul_left, ← sub_eq_iff_eq_add', ← h]
  refine tsum_congr fun j => ?_
  rw [pert_integral_sin _ (hz j)]
  have h1 := sub_ne_zero.2 (hz j)
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (k j : ℂ) ≠ 0 := by exact_mod_cast (hk0 j).ne'
  push_cast
  field_simp
  ring

/-- Condition (2.1) with `ℓ = 1` and `b = 0`; the density is the sum of `-i d_j cos (a_j t)`. -/
theorem isPaleyWiener_pertF (hk : Function.Injective k) (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hd2 : Summable fun j => d j ^ 2) :
    IsPaleyWiener (fun z => z * (pertF k d z - 1)) 0 2 := by
  have : Countable ι := hk.countable
  obtain ⟨g, hg, h⟩ := pert_exists_density k d hk hk0 hd2
  refine ⟨fun t => -I * g t, hg.const_mul _, fun z => ?_⟩
  have h1 := (hasSum_pertF hd (pert_summable hk hd hd2) z).mul_left z
  have h2 := (h z).mul_left (-I)
  rw [← intervalIntegral.integral_const_mul] at h2
  simp_rw [← mul_assoc] at h2 ⊢
  refine h1.unique ?_
  convert h2 using 2 with j
  have h3 := pert_mul_integral_sin (k j) z
  have h4 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h5 : (k j : ℂ) ≠ 0 := by exact_mod_cast (hk0 j).ne'
  have h6 : ((d j / (Real.pi * k j) : ℝ) : ℂ) * (Real.pi * k j) = d j := by
    push_cast
    field_simp
  rw [mul_left_comm, h3, ← h6]
  ring

theorem differentiable_pertF (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) : Differentiable ℂ (pertF k d) := by
  suffices h : IsPaleyWiener (fun z => pertF k d z - 1) 0 2 by
    simpa using (h.differentiable (by norm_num)).add_const 1
  refine ⟨fun t => pertH k d t, ?_, fun z => by simp [pertF]⟩
  refine MemLp.of_bound (C := ∑' j, d j / (Real.pi * k j)) ?_ (Eventually.of_forall fun t => ?_)
  · exact (continuous_ofReal.comp (continuous_pertH hd hs)).aestronglyMeasurable
  · rw [Complex.norm_real]
    exact abs_pertH_le hd hs t

/-- `|F - 1| ≤ 2 ∑ d_j / a_j` in the closed upper half-plane. -/
theorem norm_pertF_sub_one_le (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖pertF k d z - 1‖ ≤ 2 * ∑' j, d j / (Real.pi * k j) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2)
    (f := fun t => (pertH k d t : ℂ) * cexp (I * t * z)) (C := ∑' j, d j / (Real.pi * k j)) ?_
  · simpa [pertF, mul_comm] using h
  · intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    rw [norm_mul, Complex.norm_real]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_pertH_le hd hs t)
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (I * t * z).re = -(t * z.im) := by simp
    rw [this]
    exact neg_nonpos.2 (mul_nonneg ht.1.le hz)

theorem pertF_symm (k : ι → ℕ) (d : ι → ℝ) (z : ℂ) :
    pertF k d (-conj z) = conj (pertF k d z) := by
  rw [pertF, pertF, map_add, map_one, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  ring

/-- The lower bound for `F(-iy)`, `y > 0`, used to find the type of `F`. -/
theorem le_pertF_neg_I [Countable ι] (hk0 : ∀ j, 0 < k j) (hd : ∀ j, 0 < d j)
    (hs : Summable fun j => d j / (Real.pi * k j)) (i : ι) {y : ℝ} (hy : 0 < y) :
    (Real.exp (2 * y) - 1) * (d i / (y ^ 2 + (Real.pi * k i) ^ 2)) ≤ ‖pertF k d (-(y * I))‖ := by
  have hz : (-(y * I) : ℂ) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (y : ℂ) ^ 2 * I_sq
  have hpos : ∀ j, 0 < y ^ 2 + (Real.pi * k j) ^ 2 := fun j => by positivity
  have hne : ∀ j, (-(y * I) : ℂ) ^ 2 ≠ (Real.pi * k j : ℂ) ^ 2 := by
    intro j h
    rw [hz] at h
    have h2 : -y ^ 2 = (Real.pi * k j) ^ 2 := by exact_mod_cast h
    linarith [hpos j]
  have hS : pertS k d (-(y * I)) =
      ((-(2 * ∑' j, d j / (y ^ 2 + (Real.pi * k j) ^ 2)) : ℝ) : ℂ) := by
    rw [pertS, ← tsum_mul_left, ← tsum_neg, ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [hz]
    push_cast
    rw [show -(y : ℂ) ^ 2 - (Real.pi * k j) ^ 2 = -((y : ℂ) ^ 2 + (Real.pi * k j) ^ 2) by ring,
      div_neg]
    ring
  have hsum : Summable fun j => d j / (y ^ 2 + (Real.pi * k j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (hd j).le (hpos j).le) (fun j => ?_) hs
    have h0 : (0 : ℝ) < Real.pi * k j := mul_pos Real.pi_pos (by exact_mod_cast hk0 j)
    have h1 : (1 : ℝ) ≤ Real.pi * k j := by
      have : (1 : ℝ) ≤ k j := by exact_mod_cast hk0 j
      nlinarith [Real.pi_gt_three]
    refine div_le_div_of_nonneg_left (hd j).le h0 ?_
    nlinarith [sq_nonneg y]
  have h1 := hsum.le_tsum i fun j _ => div_nonneg (hd j).le (hpos j).le
  have h2 : pertF k d (-(y * I)) =
      ((1 + (Real.exp (2 * y) - 1) * ∑' j, d j / (y ^ 2 + (Real.pi * k j) ^ 2) : ℝ) : ℂ) := by
    rw [pertF_eq hk0 hd hs hne, hS,
      show 2 * I * -(y * I) = ((2 * y : ℝ) : ℂ) by push_cast; linear_combination -2 * y * I_sq]
    push_cast
    ring
  have h3 : 0 ≤ Real.exp (2 * y) - 1 := by linarith [Real.one_le_exp (x := 2 * y) (by linarith)]
  rw [h2, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left h1 h3]

end HalfLine
