module

public import HalfLine.HalfLineFourier
public import HalfLine.PaleyWienerRational

/-!
# The projection to the functions with positive frequencies

If `d, x d ∈ L²(ℝ)` and `∫ d = 0`, then the function `V(x) = ∫_0^∞ d̂(w) e^{2πixw} dw` satisfies
`x V ∈ L²(ℝ)`. On the Fourier side this is the identity `x H d = H (x d)` of the manuscript: the
function `1_{w>0} d̂(w)` has a square integrable derivative, because `d̂(0) = 0`. We also compute
the transform of `x/(1+x²)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped ENNReal ComplexConjugate

namespace HalfLine

variable {d f g : ℝ → ℂ}

/-- If `f` and `x f` are square integrable, then `f` is integrable. -/
theorem integrable_of_memLp_mul (hf : MemLp f 2) (hx : MemLp (fun x : ℝ => (x : ℂ) * f x) 2) :
    Integrable f := by
  have h1 : MemLp (fun x : ℝ => ((√(1 + x ^ 2))⁻¹ : ℝ)) 2 := memLp_inv_sqrt
  have h2 : MemLp (fun x : ℝ => ‖f x‖ + ‖(x : ℂ) * f x‖) 2 := hf.norm.add hx.norm
  refine (h1.integrable_mul h2).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hs : 0 < √(1 + x ^ 2) := by positivity
  have hs1 : √(1 + x ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [abs_nonneg x, sq_abs x]
  simp only [Pi.mul_apply]
  rw [← div_eq_inv_mul, le_div_iff₀ hs, norm_mul, norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg (f x), mul_le_mul_of_nonneg_left hs1 (norm_nonneg (f x))]

theorem mul_integral_cexp (c : ℂ) (a b : ℝ) :
    c * ∫ s in a..b, cexp (c * s) = cexp (c * b) - cexp (c * a) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => cexp (c * s))
    (fun s _ => ?_)
    ((by fun_prop : Continuous fun s : ℝ => c * cexp (c * s)).intervalIntegrable _ _)
  have : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c s := by
    simpa using (hasDerivAt_id s).ofReal_comp.const_mul c
  convert! this.cexp using 1; ring

/-- The transform of the indicator of an interval. -/
theorem memLp_indicator_one (a b : ℝ) (p : ℝ≥0∞) :
    MemLp ((Ioc a b).indicator fun _ => (1 : ℂ)) p :=
  memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)

/-- Multiplication by `-2πix` becomes the derivative of the transform. -/
theorem isPrim_fourier (hf : MemLp f 2) (hx : MemLp (fun x : ℝ => (x : ℂ) * f x) 2) :
    IsPrim (𝓕 f) (ftL2 fun x => -2 * Real.pi * I * (x * f x)) := by
  have hi := integrable_of_memLp_mul hf hx
  have hx' : MemLp (fun x : ℝ => -2 * Real.pi * I * (x * f x)) 2 := hx.const_mul _
  refine ⟨(memLp_ftL2 _).locallyIntegrable (by norm_num), ?_⟩
  have key : ∀ a b : ℝ, a ≤ b → 𝓕 f b - 𝓕 f a =
      ∫ x in a..b, ftL2 (fun x => -2 * Real.pi * I * (x * f x)) x := by
    intro a b hab
    have h1 := integral_ftL2_mul hx' (memLp_indicator_one a b 2)
    have h2 : ∫ x, ftL2 (fun x => -2 * Real.pi * I * (x * f x)) x *
        (Ioc a b).indicator (fun _ => (1 : ℂ)) x =
        ∫ x in a..b, ftL2 (fun x => -2 * Real.pi * I * (x * f x)) x := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases h : x ∈ Ioc a b <;> simp [h]
    have hex : ∀ w : ℝ, Integrable fun x : ℝ => cexp (((-2 * Real.pi * x * w : ℝ) : ℂ) * I) • f x :=
      fun w => hi.bdd_mul (c := 1) (by fun_prop :
        Continuous fun x : ℝ => cexp (((-2 * Real.pi * x * w : ℝ) : ℂ) * I)).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [norm_exp_ofReal_mul_I])
    rw [← h2, h1, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_sub (hex b) (hex a)]
    refine integral_congr_ae ?_
    filter_upwards [ftL2_ae_eq (memLp_indicator_one a b 2)
      (memLp_one_iff_integrable.1 (memLp_indicator_one a b 1))] with x h3
    have h4 : 𝓕 ((Ioc a b).indicator fun _ => (1 : ℂ)) x =
        ∫ s in a..b, cexp (-2 * Real.pi * I * x * s) := by
      rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le hab,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases h : s ∈ Ioc a b
      · simp only [indicator_of_mem h, smul_eq_mul, mul_one]
        congr 1; push_cast; ring
      · simp [h]
    have h5 := mul_integral_cexp (-2 * Real.pi * I * x) a b
    rw [h3, h4]
    calc _ = (cexp (-2 * Real.pi * I * x * b) - cexp (-2 * Real.pi * I * x * a)) * f x := by
          rw [smul_eq_mul, smul_eq_mul, sub_mul]
          congr 3 <;> · push_cast; ring
      _ = _ := by rw [← h5]; ring
  intro a b
  rcases le_total a b with h | h
  · exact key a b h
  · rw [intervalIntegral.integral_symm, ← key b a h]; ring

/-- One-sided integrals in terms of the Fourier transform. -/
theorem halfLap_two_pi (g : ℝ → ℂ) (x : ℝ) :
    halfLap g (2 * Real.pi * x) = 𝓕 ((Ioi 0).indicator g) (-x) := by
  have h := integral_mul_cexp_eq_fourier ((Ioi 0).indicator g) (2 * Real.pi * x)
  have hp : -(2 * Real.pi)⁻¹ * (2 * Real.pi * x) = -x := by
    have := Real.pi_ne_zero
    field_simp
  rw [hp] at h
  rw [← h, halfLap, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioi 0
  · simp [indicator_of_mem ht]
  · simp [indicator_of_notMem ht]

theorem memLp_halfLap (h1 : IntegrableOn g (Ioi 0)) (h2 : MemLp g 2) :
    MemLp (fun x : ℝ => halfLap g (2 * Real.pi * x)) 2 := by
  simp only [halfLap_two_pi]
  refine memLp_comp_neg ((memLp_congr_ae
    (ftL2_ae_eq (h2.indicator measurableSet_Ioi.nullMeasurableSet)
    ((integrable_indicator_iff measurableSet_Ioi).2 h1))).1 (memLp_ftL2 _))

/-- The main step in (3.8). -/
theorem memLp_mul_halfLap (hd : MemLp d 2) (hx : MemLp (fun x : ℝ => (x : ℂ) * d x) 2)
    (h0 : ∫ x, d x = 0) (hi : IntegrableOn (𝓕 d) (Ioi 0)) :
    MemLp (fun x : ℝ => (x : ℂ) * halfLap (𝓕 d) (2 * Real.pi * x)) 2 := by
  have hP := isPrim_fourier hd hx
  set d' := ftL2 fun x => -2 * Real.pi * I * (x * d x)
  have hz : 𝓕 d 0 = 0 := by rw [Real.fourier_real_eq_integral_exp_smul]; simpa using h0
  have hd2 : MemLp (𝓕 d) 2 :=
    (memLp_congr_ae (ftL2_ae_eq hd (integrable_of_memLp_mul hd hx))).1 (memLp_ftL2 _)
  have hk2 : MemLp ((Ioi 0).indicator (𝓕 d)) 2 := hd2.indicator measurableSet_Ioi.nullMeasurableSet
  have hk1 : Integrable ((Ioi 0).indicator (𝓕 d)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hi
  have hk' : MemLp ((Ioi 0).indicator d') 2 :=
    (memLp_ftL2 _).indicator measurableSet_Ioi.nullMeasurableSet
  have hk : IsPrim ((Ioi 0).indicator (𝓕 d)) ((Ioi 0).indicator d') := by
    have key : ∀ b : ℝ, (Ioi 0).indicator (𝓕 d) b = ∫ x in (0 : ℝ)..b, (Ioi 0).indicator d' x := by
      intro b
      rcases le_or_gt b 0 with hb | hb
      · rw [indicator_of_notMem (by simpa using hb), intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le hb, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
        exact fun x hx => indicator_of_notMem (by simpa using hx.2) _
      · rw [indicator_of_mem (by simpa using hb), ← sub_zero (𝓕 d b), ← hz, hP.eq,
          intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        exact (indicator_of_mem (mem_Ioi.2 hx.1) _).symm
    have hloc : LocallyIntegrable ((Ioi 0).indicator d') := hk'.locallyIntegrable (by norm_num)
    refine ⟨hloc, fun a b => ?_⟩
    rw [key a, key b, intervalIntegral.integral_interval_sub_left hloc.ii hloc.ii]
  have h1 := ftL2_of_isPrim hk hk2 hk'
  have h2 : MemLp (fun w : ℝ => (w : ℂ) * 𝓕 ((Ioi 0).indicator (𝓕 d)) w) 2 := by
    refine (memLp_congr_ae ?_).1 ((memLp_ftL2 ((Ioi 0).indicator d')).const_mul
      (2 * Real.pi * I : ℂ)⁻¹)
    filter_upwards [h1, ftL2_ae_eq hk2 hk1] with w h3 h4
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [h3, h4]; field_simp
  refine (memLp_comp_neg h2).neg.ae_eq (Eventually.of_forall fun x => ?_)
  simp [halfLap_two_pi]

end HalfLine
