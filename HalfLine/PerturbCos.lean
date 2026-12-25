module

public import HalfLine.Defs

/-!
# The Paley–Wiener density of a perturbation

The functions `cos (π k t)`, `k ≥ 1`, are orthonormal in `L²(0,2)`. Hence for square summable `d`
and distinct `k_j ≥ 1` the series `∑ d_j cos (π k_j t)` converges in `L²(0,2)`. This is the
convergence of the series (6.6) in `PW([0,2])`, written for the densities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ComplexConjugate

namespace HalfLine

theorem pert_integral_cos_int {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..2, Real.cos (Real.pi * m * t) = 0 := by
  have h : Real.pi * m ≠ 0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hm)
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) h, integral_cos]
  have : Real.sin (Real.pi * m * 2) = 0 := by
    rw [show Real.pi * m * 2 = ((m * 2 : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  simp [this]

theorem pert_integral_cos_mul_cos {k l : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..2, Real.cos (Real.pi * k * t) * Real.cos (Real.pi * l * t) =
      if k = l then 1 else 0 := by
  have h1 : ∀ t : ℝ, Real.cos (Real.pi * k * t) * Real.cos (Real.pi * l * t) =
      1 / 2 * Real.cos (Real.pi * ((k - l : ℤ) : ℝ) * t) +
        1 / 2 * Real.cos (Real.pi * ((k + l : ℤ) : ℝ) * t) := by
    intro t
    push_cast
    rw [show Real.pi * ((k : ℝ) - l) * t = Real.pi * k * t - Real.pi * l * t by ring,
      show Real.pi * ((k : ℝ) + l) * t = Real.pi * k * t + Real.pi * l * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    pert_integral_cos_int (m := k + l) (by positivity)]
  split_ifs with h
  · simp [h]
  · rw [pert_integral_cos_int (m := k - l) (by omega)]
    simp

/-- The function `cos (π k t)` as an element of `L²(0,2)`. -/
theorem pert_memLp_cos (k : ℕ) :
    MemLp (fun t : ℝ => (Real.cos (Real.pi * k * t) : ℂ)) 2 (volume.restrict (Icc (0 : ℝ) 2)) := by
  refine MemLp.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_real]
  exact Real.abs_cos_le_one _

theorem pert_memLp_exp (z : ℂ) :
    MemLp (fun t : ℝ => conj (cexp (I * t * z))) 2 (volume.restrict (Icc (0 : ℝ) 2)) := by
  have hc : Continuous fun t : ℝ => conj (cexp (I * t * z)) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  exact MemLp.of_bound (C := C) hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

theorem pert_orthonormal {ι : Type} (k : ι → ℕ) (hk : Function.Injective k)
    (hk0 : ∀ j, 0 < k j) : Orthonormal ℂ fun j => (pert_memLp_cos (k j)).toLp := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      inner ℂ ((pert_memLp_cos (k i)).toLp _ t) ((pert_memLp_cos (k j)).toLp _ t) =
        ((Real.cos (Real.pi * k i * t) * Real.cos (Real.pi * k j * t) : ℝ) : ℂ) := by
    filter_upwards [(pert_memLp_cos (k i)).coeFn_toLp, (pert_memLp_cos (k j)).coeFn_toLp]
      with t h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae h, integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), pert_integral_cos_mul_cos (hk0 i)]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, hk.ne hij]

/-- For square summable `d` the series `∑ d_j cos (π k_j t)` converges in `L²(0,2)`; hence the
corresponding series of Fourier integrals converges for every complex `z`. -/
theorem pert_exists_density {ι : Type} (k : ι → ℕ) (d : ι → ℝ) (hk : Function.Injective k)
    (hk0 : ∀ j, 0 < k j) (hd2 : Summable fun j => d j ^ 2) :
    ∃ g : ℝ → ℂ, MemLp g 2 (volume.restrict (Icc (0 : ℝ) 2)) ∧ ∀ z : ℂ,
      HasSum (fun j => (d j : ℂ) * ∫ t in (0 : ℝ)..2,
        (Real.cos (Real.pi * k j * t) : ℂ) * cexp (I * t * z))
        (∫ t in (0 : ℝ)..2, g t * cexp (I * t * z)) := by
  have hv := pert_orthonormal k hk hk0
  have hs : Summable fun j => (d j : ℂ) • (pert_memLp_cos (k j)).toLp :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable fun j => (d j : ℂ)).2 (by simpa using hd2)
  refine ⟨_, Lp.memLp (∑' j, (d j : ℂ) • (pert_memLp_cos (k j)).toLp), fun z => ?_⟩
  have key : ∀ f : Lp ℂ 2 (volume.restrict (Icc (0 : ℝ) 2)),
      inner ℂ ((pert_memLp_exp z).toLp _) f = ∫ t in (0 : ℝ)..2, f t * cexp (I * t * z) := by
    intro f
    rw [L2.inner_def, intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [(pert_memLp_exp z).coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, Complex.conj_conj]
  have h := hs.hasSum.mapL (innerSL ℂ ((pert_memLp_exp z).toLp _))
  simp only [innerSL_apply_apply, key] at h
  have h2 : ∀ j, inner ℂ ((pert_memLp_exp z).toLp _) ((d j : ℂ) • (pert_memLp_cos (k j)).toLp) =
      (d j : ℂ) * ∫ t in (0 : ℝ)..2,
        (Real.cos (Real.pi * k j * t) : ℂ) * cexp (I * t * z) := by
    intro j
    rw [inner_smul_right, key]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (pert_memLp_cos (k j)).coeFn_toLp] with t ht
    rw [ht]
  simp only [← key, h2] at h ⊢
  exact h

end HalfLine
