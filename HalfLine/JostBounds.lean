module

public import HalfLine.Eigenvalues

/-!
# Estimates for the Jost function

`a(x,z) - 1 = O(1/|z|)` with the exact exponential factor, the first term of the asymptotics of
`w`, finiteness of the set of eigenvalues, the sign of `w'` at an eigenvalue and formula (6.1).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- The exponent `2 max(0, -Im z)`. -/
def sig (z : ℂ) : ℝ := max 0 (-2 * z.im)

theorem sig_nonneg (z : ℂ) : 0 ≤ sig z := le_max_left _ _

theorem sig_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : sig z = 0 := max_eq_left (by linarith)

theorem sig_eq (z : ℂ) : sig z = 2 * max 0 (-z.im) := by
  rw [sig, mul_max_of_nonneg _ _ zero_le_two]; ring_nf

theorem norm_kap_le_sig {z : ℂ} (hz : 1 ≤ ‖z‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖kap z s‖ ≤ ‖z‖⁻¹ * Real.exp (sig z * s) :=
  norm_kap_le_inv (norm_pos_iff.1 (by linarith)) (sig_nonneg z) (le_max_right _ _) hs

variable {q : ℝ → ℝ}

/-- `‖q‖₁`. -/
def nrm (q : ℝ → ℝ) : ℝ := ∫ y, ‖cpx (ext0 q) y‖

theorem nrm_nonneg (q : ℝ → ℝ) : 0 ≤ nrm q := integral_nonneg fun _ => norm_nonneg _

theorem wtail_zero_le_nrm (hq : IsPotential q) (x : ℝ) : wtail (cpx (ext0 q)) 0 x ≤ nrm q := by
  simpa [nrm] using wtail_le (em_cpx hq) 0 x

theorem exp_wtail_le (hq : IsPotential q) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    Real.exp (-c * x) * wtail (cpx (ext0 q)) c x ≤
      nrm q * Real.exp (c * max 0 (supportEnd q - x)) := by
  have hi : Integrable fun y => ‖cpx (ext0 q) y‖ := (em_cpx hq).integrable.norm
  rw [wtail, tail, ← integral_const_mul]
  have h1 : ∫ y in Ioi x, Real.exp (-c * x) * (‖cpx (ext0 q) y‖ * Real.exp (c * y)) ≤
      ∫ y in Ioi x, ‖cpx (ext0 q) y‖ * Real.exp (c * max 0 (supportEnd q - x)) := by
    refine integral_mono_ae (((em_cpx hq).mul_exp c).integrableOn.const_mul _)
      (hi.integrableOn.mul_const _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 ((ext0_ae_eq_zero hq).mono fun y hy hxy => ?_)
    rcases le_or_gt y (supportEnd q) with h | h
    · simp only
      rw [show Real.exp (-c * x) * (‖cpx (ext0 q) y‖ * Real.exp (c * y)) =
        ‖cpx (ext0 q) y‖ * Real.exp (c * (y - x)) by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf]
      gcongr
      exact (by linarith : y - x ≤ supportEnd q - x).trans (le_max_right _ _)
    · simp [cpx, hy h]
  refine h1.trans ?_
  rw [integral_mul_const]
  gcongr
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)

/-- The estimate of `a(x,z) - 1` with the exact exponential factor. -/
theorem norm_a_sub_one_le (hq : IsPotential q) {z : ℂ} (hz : 1 ≤ ‖z‖) (x : ℝ) :
    ‖jostA (cpx (ext0 q)) z x - 1‖ ≤ ‖z‖⁻¹ * (nrm q * Real.exp (nrm q) *
      Real.exp (sig z * max 0 (supportEnd q - x))) := by
  refine (norm_jostA_sub_one_le (em_cpx hq) (fun s hs => norm_kap_le_sig hz hs) x).trans ?_
  have h0 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  have h1 : ‖z‖⁻¹ * wtail (cpx (ext0 q)) 0 x ≤ nrm q :=
    (mul_le_of_le_one_left (wtail_nonneg _ _ _) h0).trans (wtail_zero_le_nrm hq x)
  have h2 := exp_wtail_le hq (sig_nonneg z) x
  have h3 := wtail_nonneg (cpx (ext0 q)) (sig z) x
  have h4 := nrm_nonneg q
  calc _ = ‖z‖⁻¹ * (Real.exp (-sig z * x) * wtail (cpx (ext0 q)) (sig z) x) *
        Real.exp (‖z‖⁻¹ * wtail (cpx (ext0 q)) 0 x) := by ring
    _ ≤ ‖z‖⁻¹ * (nrm q * Real.exp (sig z * max 0 (supportEnd q - x))) * Real.exp (nrm q) := by
        gcongr
    _ = _ := by ring

theorem norm_jost_sub_one_le (hq : IsPotential q) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖jostFunction q z - 1‖ ≤ ‖z‖⁻¹ * (nrm q * Real.exp (nrm q) *
      Real.exp (sig z * supportEnd q)) := by
  have := norm_a_sub_one_le hq hz 0
  rwa [sub_zero, max_eq_right (supportEnd_nonneg q), ← congrFun (jostFunction_eq hq) z] at this

/-- `w → 1` at infinity in the closed upper half-plane. -/
theorem norm_jost_sub_one_le_upper (hq : IsPotential q) {z : ℂ} (hz : 1 ≤ ‖z‖) (h : 0 ≤ z.im) :
    ‖jostFunction q z - 1‖ ≤ nrm q * Real.exp (nrm q) / ‖z‖ := by
  have := norm_jost_sub_one_le hq hz
  rw [sig_of_im_nonneg h, zero_mul, Real.exp_zero, mul_one] at this
  rwa [div_eq_inv_mul]

/-- The first two terms of the asymptotics of the Jost function. -/
theorem norm_jost_asymp (hq : IsPotential q) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖jostFunction q z - 1 - ∫ y, kap z y * cpx (ext0 q) y‖ ≤ ‖z‖⁻¹ ^ 2 *
      (nrm q ^ 2 * Real.exp (nrm q) * Real.exp (sig z * supportEnd q)) := by
  set p := cpx (ext0 q)
  have hp : EM p := em_cpx hq
  have hneg : ∀ y, y ≤ 0 → p y = 0 := fun y hy => by simp [p, cpx, ext0_of_nonpos hy]
  have hk : ∀ f : ℝ → ℂ, Continuous f → EM (fun y => p y * f y) →
      IntegrableOn (fun y => kap z y * (p y * f y)) (Ioi 0) := fun f _ h => by
    simpa only [mul_comm] using
      (h.mul_bdd (continuous_kap z).aestronglyMeasurable (C := 1) (by
        simpa using norm_kap_le z)).integrable.integrableOn
  have hca := continuous_jostA hp z
  have i1 := hk _ hca (em_jostA hp z)
  have i2 := hk (fun _ => 1) continuous_const (by simpa using hp)
  have e1 : ∫ y, kap z y * p y = ∫ y in Ioi 0, kap z y * (p y * 1) := by
    simp_rw [mul_one]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [hneg y (by simpa using hy), mul_zero]
  have e2 : jostFunction q z - 1 = ∫ y in Ioi 0, kap z y * (p y * jostA p z y) := by
    rw [congrFun (jostFunction_eq hq) z, jostA_eq hp, volt]; simp [p]
  rw [e1, e2, ← integral_sub i1 i2]
  have h4 := nrm_nonneg q
  refine (norm_integral_le_of_norm_le ((hp.integrable.norm.mul_const (‖z‖⁻¹ ^ 2 *
    (nrm q * Real.exp (nrm q) * Real.exp (sig z * supportEnd q)))).integrableOn) (g := fun y =>
      ‖p y‖ * (‖z‖⁻¹ ^ 2 * (nrm q * Real.exp (nrm q) * Real.exp (sig z * supportEnd q)))) ?_).trans
      ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 ((ext0_ae_eq_zero hq).mono fun y hy hy0 => ?_)
    rcases le_or_gt y (supportEnd q) with h | h
    · have h1 := norm_a_sub_one_le hq hz y
      rw [max_eq_right (by linarith)] at h1
      have h2 := norm_kap_le_sig hz (mem_Ioi.1 hy0).le
      rw [show kap z y * (p y * jostA p z y) - kap z y * (p y * 1) =
        p y * (kap z y * (jostA p z y - 1)) by ring, norm_mul, norm_mul]
      gcongr ‖p y‖ * ?_
      calc _ ≤ (‖z‖⁻¹ * Real.exp (sig z * y)) * (‖z‖⁻¹ * (nrm q * Real.exp (nrm q) *
            Real.exp (sig z * (supportEnd q - y)))) := by gcongr
        _ = ‖z‖⁻¹ ^ 2 * (nrm q * Real.exp (nrm q) *
            (Real.exp (sig z * y) * Real.exp (sig z * (supportEnd q - y)))) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · simp [p, cpx, hy h]
  · rw [integral_mul_const]
    calc _ ≤ nrm q * (‖z‖⁻¹ ^ 2 * (nrm q * Real.exp (nrm q) *
          Real.exp (sig z * supportEnd q))) := by
          gcongr
          exact setIntegral_le_integral hp.integrable.norm
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ = _ := by ring

/-- `z ∫ κ(y) q(y) dy = (i/2) ∫ q - (i/2) ∫ q(y) e^{2izy} dy`. -/
theorem mul_integral_kap (hq : IsPotential q) (z : ℂ) :
    z * ∫ y, kap z y * cpx (ext0 q) y =
      I * ((1 / 2 * ∫ t in Ioi 0, q t : ℝ) : ℂ) -
        I / 2 * ∫ y, cpx (ext0 q) y * cexp (2 * I * z * y) := by
  have hp : EM (cpx (ext0 q)) := em_cpx hq
  have hi : Integrable fun y => cpx (ext0 q) y * cexp (2 * I * z * y) := by
    refine (hp.mul_bdd (f := fun y : ℝ => cexp (2 * I * z * y)) (by fun_prop) (C := 1)
      (a := 2 * ‖z‖) fun y => ?_).integrable
    rw [one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    simp
  have e : ((1 / 2 * ∫ t in Ioi 0, q t : ℝ) : ℂ) = 1 / 2 * ∫ y, cpx (ext0 q) y := by
    rw [← integral_ext0]; push_cast; rw [← integral_complex_ofReal]
  have key : ∀ y : ℝ, z * (kap z y * cpx (ext0 q) y) =
      I / 2 * cpx (ext0 q) y - I / 2 * (cpx (ext0 q) y * cexp (2 * I * z * y)) := by
    intro y
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [kap_eq hz]
      generalize cexp (2 * I * z * y) = e
      field_simp
      linear_combination ((e - 1) * cpx (ext0 q) y) * I_sq
  rw [e, ← integral_const_mul]
  simp_rw [key]
  rw [integral_sub (hp.integrable.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

/-- Formula (6.1), `regular_solution` of `Challenge.lean`. -/
theorem regular_solution_main (q : ℝ → ℝ) (hq : IsPotential q) (hℓ : supportEnd q ≤ 1) (z : ℂ)
    (u u' : ℝ → ℂ) (hu : IsSolution q (z ^ 2) u u') (h0 : u 0 = 0) (h1 : u' 0 = 1) :
    z * u 1 + I * u' 1 = I * cexp (-I * z) * jostFunction q z := by
  have h := (hu.sol hq).wr_const ((isJostSolution_psi hq z).1.sol hq) 0 1
  simp only [wr, le_refl, zero_le_one, ite_true, h0, h1, (psi_right hq z hℓ).1,
    (psi_right hq z hℓ).2, psi_zero hq] at h
  have e : cexp (-I * z) * cexp (I * z * (1 : ℝ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (I * cexp (-I * z)) * h + (I ^ 2 * z * u 1 - I * u' 1) * e +
    (z * u 1) * I_sq

end HalfLine
