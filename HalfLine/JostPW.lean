module

public import HalfLine.JostBounds
public import HalfLine.PaleyWienerRational

/-!
# The Paley-Wiener property of the Jost function

Formula (2.1): `z (w(z) - 1) - ib` with `b = ½ ∫ q` belongs to `PW([0, 2ℓ(q)])`. The number `b` is
determined by this property.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

variable {q : ℝ → ℝ}

theorem memLp_cpx_ext0 (hq : IsPotential q) : MemLp (cpx (ext0 q)) 2 volume :=
  (memLp_ext0 hq).ofReal

/-- The Fourier transform of the potential as a function of the class `PW`. -/
theorem integral_q_exp (hq : IsPotential q) (z : ℂ) :
    ∫ y, cpx (ext0 q) y * cexp (2 * I * z * y) =
      ∫ t in (0 : ℝ)..supportEnd q, cpx (ext0 q) t * cexp (I * t * (2 * z)) := by
  rw [intervalIntegral.integral_of_le (supportEnd_nonneg q), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [ext0_eq_indicator hq] with y hy
  by_cases h : y ∈ Icc 0 (supportEnd q)
  · rw [indicator_of_mem h]; ring_nf
  · rw [indicator_of_notMem h] at hy ⊢
    simp [cpx, hy]

theorem memLp_integral_q_exp (hq : IsPotential q) :
    MemLp (fun x : ℝ => ∫ y, cpx (ext0 q) y * cexp (2 * I * (x : ℂ) * y)) 2 := by
  have h : IsPaleyWiener (fun z => ∫ t in (0 : ℝ)..supportEnd q,
      cpx (ext0 q) t * cexp (I * t * z)) 0 (supportEnd q) :=
    ⟨_, (memLp_cpx_ext0 hq).restrict _, fun z => rfl⟩
  have := memLp_comp_mul_left (h.memLp (supportEnd_nonneg q)) (c := 2) two_ne_zero
  convert this using 2 with x
  rw [integral_q_exp hq]
  push_cast; rfl

/-- (2.1) for the Jost function of a potential. -/
theorem jost_pw (hq : IsPotential q) :
    IsPaleyWiener (fun z => z * (jostFunction q z - 1) - I * ((1 / 2 * ∫ t in Set.Ioi 0, q t : ℝ) : ℂ))
      0 (2 * supportEnd q) := by
  set b : ℝ := 1 / 2 * ∫ t in Set.Ioi 0, q t
  set G : ℂ → ℂ := fun z => z * (jostFunction q z - 1) - I * (b : ℂ)
  have hℓ := supportEnd_nonneg q
  have hw := differentiable_jost hq
  have hG : Differentiable ℂ G := by fun_prop
  have hN := nrm_nonneg q
  set A := nrm q * Real.exp (nrm q)
  have hA : 0 ≤ A := by positivity
  have key : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤
      (A + |b|) * Real.exp (max (-0 * z.im) (-(2 * supportEnd q) * z.im)) := by
    intro z hz
    have h1 := norm_jost_sub_one_le hq hz
    have e : sig z * supportEnd q = max (-0 * z.im) (-(2 * supportEnd q) * z.im) := by
      rw [sig, max_mul_of_nonneg _ _ hℓ]; congr 1 <;> ring
    rw [e] at h1
    set X := max (-0 * z.im) (-(2 * supportEnd q) * z.im)
    have hX : 1 ≤ Real.exp X := Real.one_le_exp (by simp [X])
    have hz0 : 0 < ‖z‖ := by linarith
    have h2 : ‖z * (jostFunction q z - 1)‖ ≤ A * Real.exp X := by
      rw [norm_mul]
      calc _ ≤ ‖z‖ * (‖z‖⁻¹ * (A * Real.exp X)) := by gcongr
        _ = _ := by field_simp
    have h3 : ‖I * (b : ℂ)‖ = |b| := by simp
    calc ‖G z‖ ≤ A * Real.exp X + |b| := (norm_sub_le _ _).trans (by rw [h3]; gcongr)
      _ ≤ _ := by nlinarith [abs_nonneg b]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine isPaleyWiener_of_growth (by linarith) hG ?_ (C := A + |b| + M) (N := 0) fun z => ?_
  · refine memLp_of_le_inv (k := fun x : ℝ => ‖1 / 2 * ∫ y, cpx (ext0 q) y * cexp (2 * I * (x : ℂ) * y)‖)
      (hG.continuous.comp continuous_ofReal) ((memLp_integral_q_exp hq).const_mul _).norm
      (M := nrm q ^ 2 * Real.exp (nrm q)) (r := 1) fun x hx => ?_
    have hx' : 1 ≤ ‖(x : ℂ)‖ := by simpa using hx
    have h1 := norm_jost_asymp hq hx'
    rw [sig_of_im_nonneg (by simp), zero_mul, Real.exp_zero, mul_one, norm_real,
      Real.norm_eq_abs] at h1
    have h2 := mul_integral_kap hq x
    have e : G x = x * (jostFunction q x - 1 - ∫ y, kap (x : ℂ) y * cpx (ext0 q) y) -
        I * (1 / 2 * ∫ y, cpx (ext0 q) y * cexp (2 * I * (x : ℂ) * y)) := by
      simp only [G, b]; linear_combination h2
    have hx0 : 0 < |x| := by linarith
    rw [e, abs_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ |x| * (|x|⁻¹ ^ 2 * (nrm q ^ 2 * Real.exp (nrm q))) := by gcongr
      _ = _ := by field_simp
  · rw [pow_zero, mul_one]
    have hX : 1 ≤ Real.exp (max (-0 * z.im) (-(2 * supportEnd q) * z.im)) :=
      Real.one_le_exp (by simp)
    rcases le_total 1 ‖z‖ with hz | hz
    · refine (key z hz).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · refine (hM z (by simpa using hz)).trans ?_
      nlinarith [abs_nonneg b]

/-- The number `b` in (2.1) is unique. -/
theorem pw_const_unique {F : ℂ → ℂ} {b b' L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (h : IsPaleyWiener (fun z => z * (F z - 1) - I * b) 0 L)
    (h' : IsPaleyWiener (fun z => z * (F z - 1) - I * b') 0 L') : b = b' := by
  have h1 := (h.memLp hL).sub (h'.memLp hL')
  have h2 : MemLp (fun _ : ℝ => I * ((b' - b : ℝ) : ℂ)) 2 volume := by
    refine h1.congr_norm aestronglyMeasurable_const (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    congr 1; push_cast; ring
  rw [memLp_const_iff ENNReal.ofNat_ne_top] at h2
  rcases h2 with h2 | h2
  · have : ((b' - b : ℝ) : ℂ) = 0 := by simpa using h2
    have : b' - b = 0 := by exact_mod_cast this
    linarith
  · simp at h2

end HalfLine
