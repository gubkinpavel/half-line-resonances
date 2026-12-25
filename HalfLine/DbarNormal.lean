module

public import HalfLine.Defs

/-!
# Mean value inequalities and normal families of entire functions

The mean value inequality over disks of radius one and Montel's theorem for entire functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric
open scoped ENNReal

namespace HalfLine

namespace Hormander

/-- The mean value property written with the interval `(-π,π)`. -/
theorem two_pi_mul_enorm_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) (c : ℂ) (r : ℝ) :
    ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖g (c + r * cexp (θ * I))‖ₑ := by
  have h1 := DiffContOnCl.circleAverage (f := g) (c := c) (R := r) hg.diffContOnCl
  rw [Real.circleAverage_def] at h1
  have hper : Function.Periodic (fun θ : ℝ => g (circleMap c r θ)) (2 * Real.pi) := fun θ => by
    simp only [periodic_circleMap c r θ]
  have h2 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h2
  have h3 : ((2 * Real.pi : ℝ) : ℂ) * g c = ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap c r θ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      h2, ← h1, ← real_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  calc ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ = ‖((2 * Real.pi : ℝ) : ℂ) * g c‖ₑ := by
        rw [eNorm_mul, ← ofReal_norm (((2 * Real.pi : ℝ) : ℂ)), norm_real,
          Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by rw [h3]; exact eNorm_integral_le_lintegral_eNorm _

theorem lintegral_Ioo_ofReal :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_id'.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr => hr.1.le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- The mean value inequality over the unit disk. -/
theorem enorm_le_lintegral {g : ℂ → ℂ} (hg : Differentiable ℂ g) (c : ℂ) :
    ‖g c‖ₑ ≤ ∫⁻ z in ball c 1, ‖g z‖ₑ := by
  have e1 : ∫⁻ z in ball c 1, ‖g z‖ₑ = ∫⁻ w, (ball 0 1).indicator (fun w => ‖g (c + w)‖ₑ) w := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self (μ := volume) _ c]
    refine lintegral_congr fun w => ?_
    simp [indicator]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (ball (0 : ℂ) 1).indicator (fun w => ‖g (c + w)‖ₑ) (Complex.polarCoord.symm p) := by
    have h1 : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) := by
        ext p; exact Complex.polarCoord_symm_apply p
      rw [this]; fun_prop
    have h2 : Measurable ((ball (0 : ℂ) 1).indicator fun w => ‖g (c + w)‖ₑ) :=
      (Continuous.measurable (by have := hg.continuous; fun_prop)).indicator measurableSet_ball
    exact (measurable_fst.ennreal_ofReal).smul (h2.comp h1)
  rw [← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  calc ‖g c‖ₑ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * ‖g c‖ₑ) := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioo_ofReal, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine le_mul_of_one_le_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r •
          (ball (0 : ℂ) 1).indicator (fun w => ‖g (c + w)‖ₑ) (Complex.polarCoord.symm (r, θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        simp only [smul_eq_mul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        refine (two_pi_mul_enorm_le hg c r).trans (le_of_eq ?_)
        refine lintegral_congr fun θ => ?_
        have hb : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]; exact hr.2
        rw [indicator_of_mem hb, Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

/-- The mean value inequality for the square of the modulus. -/
theorem enorm_sq_le_lintegral {g : ℂ → ℂ} (hg : Differentiable ℂ g) (c : ℂ) :
    ‖g c‖ₑ ^ 2 ≤ ∫⁻ z in ball c 1, ‖g z‖ₑ ^ 2 := by
  simpa [eNorm_pow] using enorm_le_lintegral (hg.pow 2) c

/-- A family of functions, bounded and Lipschitz on every disk, with fixed constants. -/
def lipFamily (B L : ℕ → ℝ) : Set (ℂ → ℂ) :=
  {f | (∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ n → ‖f z‖ ≤ B n) ∧
    ∀ (n : ℕ) (z w : ℂ), ‖z‖ ≤ n → ‖w‖ ≤ n → ‖f z - f w‖ ≤ L n * ‖z - w‖}

theorem isCompact_lipFamily (B L : ℕ → ℝ) : IsCompact (lipFamily B L) := by
  have hK : IsCompact (univ.pi fun z : ℂ => closedBall (0 : ℂ) (B ⌈‖z‖⌉₊)) :=
    isCompact_univ_pi fun z => isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ fun f hf z _ => ?_
  · have : lipFamily B L = (⋂ (n : ℕ) (z : ℂ) (_ : ‖z‖ ≤ n), {f : ℂ → ℂ | ‖f z‖ ≤ B n}) ∩
        ⋂ (n : ℕ) (z : ℂ) (w : ℂ) (_ : ‖z‖ ≤ n) (_ : ‖w‖ ≤ n),
          {f : ℂ → ℂ | ‖f z - f w‖ ≤ L n * ‖z - w‖} := by
      ext f; simp [lipFamily]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun n => isClosed_iInter fun z => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
    · refine isClosed_iInter fun n => isClosed_iInter fun z => isClosed_iInter fun w =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [mem_closedBall_zero_iff]
    exact hf.1 _ z (Nat.le_ceil _)

theorem equicontinuous_lipFamily (B L : ℕ → ℝ) :
    Equicontinuous ((↑) : lipFamily B L → ℂ → ℂ) := by
  intro z₀
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z₀‖ + 1)
  have hz₀ : ‖z₀‖ ≤ n := by linarith
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (|L n| + 1)), by positivity, fun z hz f => ?_⟩
  have hz1 : ‖z‖ ≤ n := by
    have h1 : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact hz.trans_le (min_le_left _ _)
    have h2 := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at h2; linarith
  have h2 : ‖z₀ - z‖ < ε / (|L n| + 1) := by
    rw [← dist_eq_norm, dist_comm]; exact hz.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc _ ≤ L n * ‖z₀ - z‖ := f.2.2 n z₀ z hz₀ hz1
    _ ≤ (|L n| + 1) * ‖z₀ - z‖ := by gcongr; linarith [le_abs_self (L n)]
    _ < (|L n| + 1) * (ε / (|L n| + 1)) := by gcongr
    _ = ε := by field_simp

/-- **Montel's theorem** for sequences of entire functions. -/
theorem montel {f : ℕ → ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (f n)) {B : ℕ → ℝ}
    (hB : ∀ (n k : ℕ) (z : ℂ), ‖z‖ ≤ k → ‖f n z‖ ≤ B k) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  set L : ℕ → ℝ := fun k => B (k + 1)
  have hmem : ∀ n, f n ∈ lipFamily B L := fun n => by
    refine ⟨fun k z hz => hB n k z hz, fun k z w hz hw => ?_⟩
    have hder : ∀ x ∈ closedBall (0 : ℂ) k, ‖deriv (f n) x‖ ≤ L k := fun x hx => by
      have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (R := 1) (C := B (k + 1)) (f := f n)
        one_pos (hd n).diffContOnCl fun y hy => hB n (k + 1) y (by
          have h1 : ‖y - x‖ = 1 := by simpa [dist_eq_norm] using hy
          have h2 := norm_add_le (y - x) x
          rw [sub_add_cancel] at h2
          rw [mem_closedBall_zero_iff] at hx
          push_cast; linarith)
      simpa using this
    exact (convex_closedBall (0 : ℂ) k).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd n x) hder (by simpa using hw) (by simpa using hz)
  set S : Set C(ℂ, ℂ) := {h | (h : ℂ → ℂ) ∈ lipFamily B L}
  have hS1 : ContinuousMap.toFun '' S = lipFamily B L := by
    ext h
    refine ⟨?_, fun hh => ?_⟩
    · rintro ⟨h, hh, rfl⟩; exact hh
    · exact ⟨⟨h, (equicontinuous_lipFamily B L).continuous ⟨h, hh⟩⟩, hh, rfl⟩
  have hS : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S
    (by rw [hS1]; exact isCompact_lipFamily B L)
    ((equicontinuous_lipFamily B L).comp fun h : S => ⟨h.1, h.2⟩)
  obtain ⟨g, -, φ, hφ, hlim⟩ := hS.isSeqCompact
    (x := fun n => (⟨f n, (hd n).continuous⟩ : C(ℂ, ℂ))) hmem
  have hlim' := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim
  refine ⟨g, ?_, φ, hφ, hlim'⟩
  rw [← differentiableOn_univ]
  exact (tendstoLocallyUniformlyOn_univ.2 hlim').differentiableOn
    (.of_forall fun n => (hd _).differentiableOn) isOpen_univ

end Hormander

end HalfLine
