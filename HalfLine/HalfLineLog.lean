module

public import HalfLine.HalfLineProjection

/-!
# The function `U = -HD + iD`

Let `D` be a real odd function with `D, D' ∈ L²(ℝ)` and `x D - β ∈ L²(ℝ)`. We construct the
function `U` of (3.6), analytic in the upper half-plane, with `Im U = D` on the real line, and prove
(3.8): `x U - iβ ∈ L²(ℝ)`. The function is defined by its Fourier transform `2i D̂`, which is
restricted to the positive half-line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set FourierTransform
open scoped ENNReal ComplexConjugate

namespace HalfLine

/-- The function `1_{w>0} e^{-2πw}`. -/
def expPos : ℝ → ℂ := (Ioi 0).indicator fun w => cexp (((-2 * Real.pi : ℝ) : ℂ) * w)

theorem integrable_expPos : Integrable expPos :=
  (integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_exp_mul_complex_Ioi (by simp [Real.pi_pos]) 0)

theorem memLp_expPos : MemLp expPos 2 := by
  refine (memLp_two_iff_integrable_sq_norm integrable_expPos.aestronglyMeasurable).2 ?_
  refine integrable_expPos.norm.mono' (integrable_expPos.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun w => ?_)
  have h : ‖expPos w‖ ≤ 1 := by
    by_cases hw : w ∈ Ioi 0
    · rw [expPos, indicator_of_mem hw, norm_exp, Real.exp_le_one_iff]
      have : 0 < w := hw
      simp; positivity
    · simp [expPos, indicator_of_notMem hw]
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (expPos w)]

theorem integral_exp_half {c : ℂ} (hc : c.re < 0) : ∫ w in Ioi (0 : ℝ), cexp (c * w) = -c⁻¹ := by
  rw [integral_exp_mul_complex_Ioi hc 0]; simp [div_eq_inv_mul]

theorem fourier_expPos (x : ℝ) : 𝓕 expPos x = (2 * Real.pi * (1 + I * x))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h := integral_exp_half (c := -(2 * Real.pi * (1 + I * x))) (by simp [Real.pi_pos])
  rw [inv_neg, neg_neg] at h
  rw [← h, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Ioi 0
  · simp only [expPos, indicator_of_mem hw, smul_eq_mul]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · simp [expPos, indicator_of_notMem hw]

theorem one_add_I_mul_ne (x : ℝ) : (1 : ℂ) + I * x ≠ 0 := fun h => by
  have := congrArg re h; simp at this

theorem one_sub_I_mul_ne (x : ℝ) : (1 : ℂ) - I * x ≠ 0 := fun h => by
  have := congrArg re h; simp at this

theorem one_add_sq_ne (x : ℝ) : (1 : ℂ) + x ^ 2 ≠ 0 := by
  have : (0 : ℝ) < 1 + x ^ 2 := by positivity
  exact_mod_cast this.ne'

/-- `x/(1+x²)` as a combination of transforms. -/
theorem cauchy_eq (x : ℝ) : (x : ℂ) / (1 + x ^ 2) = I * Real.pi * (𝓕 expPos x - 𝓕 expPos (-x)) := by
  rw [fourier_expPos, fourier_expPos]
  have h1 := one_add_I_mul_ne x
  have h2 := one_sub_I_mul_ne x
  have h3 := one_add_sq_ne x
  have h4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h5 : (1 : ℂ) + I * ((-x : ℝ) : ℂ) = 1 - I * x := by push_cast; ring
  have h6 : (1 : ℂ) + x ^ 2 = (1 + I * x) * (1 - I * x) := by linear_combination (x : ℂ) ^ 2 * I_sq
  rw [h5, h6]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 + I * x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = 1 - I * x := ⟨_, rfl⟩
  rw [← ha] at h1 ⊢
  rw [← hb] at h2 ⊢
  field_simp
  rw [ha, hb]
  linear_combination (2 * x : ℂ) * I_sq

theorem memLp_fourier_expPos : MemLp (𝓕 expPos) 2 :=
  (memLp_congr_ae (ftL2_ae_eq memLp_expPos integrable_expPos)).1 (memLp_ftL2 _)

theorem memLp_cauchy : MemLp (fun x : ℝ => (x : ℂ) / (1 + x ^ 2)) 2 := by
  simp only [cauchy_eq]
  exact (memLp_fourier_expPos.sub (memLp_comp_neg memLp_fourier_expPos)).const_mul _

/-- The transform of `x/(1+x²)` on the positive half-line. -/
theorem ftL2_cauchy : ∀ᵐ w : ℝ, 0 < w → ftL2 (fun x : ℝ => (x : ℂ) / (1 + x ^ 2)) w =
    -(I * Real.pi) * expPos w := by
  have h0 := ftL2_ae_eq memLp_expPos integrable_expPos
  have h1 : ftL2 (𝓕 expPos) =ᵐ[volume] fun w => expPos (-w) := by
    rw [← ftL2_congr h0]; exact ftL2_ftL2 memLp_expPos
  have h2 := ftL2_comp_neg memLp_fourier_expPos
  have h3 := ftL2_sub memLp_fourier_expPos (memLp_comp_neg memLp_fourier_expPos)
  have h4 := ftL2_const_mul (memLp_fourier_expPos.sub (memLp_comp_neg memLp_fourier_expPos))
    (I * Real.pi)
  have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
  simp only [cauchy_eq]
  filter_upwards [h1, h2, h3, h4, h5] with w a1 a2 a3 a4 a5 hw
  have a6 : expPos (-w) = 0 := indicator_of_notMem (by simpa using hw.le) _
  refine a4.trans ?_
  refine (congrArg _ a3).trans ?_
  rw [a1, a2, a5, neg_neg, a6]; ring

theorem halfLap_expPos (x : ℝ) : halfLap expPos (2 * Real.pi * x) = (2 * Real.pi * (1 - I * x))⁻¹ := by
  have h : (Ioi 0).indicator expPos = expPos := by
    rw [expPos, indicator_indicator, inter_self]
  rw [halfLap_two_pi, h, fourier_expPos]
  congr 2; push_cast; ring

theorem halfLap_congr {g h : ℝ → ℂ} (e : ∀ᵐ w : ℝ, 0 < w → g w = h w) : halfLap g = halfLap h := by
  funext z
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [e] with w hw hw'
  rw [hw hw']

theorem halfLap_add {g h : ℝ → ℂ} {z : ℂ} (hg : IntegrableOn g (Ioi 0))
    (hh : IntegrableOn h (Ioi 0)) (hz : 0 ≤ z.im) :
    halfLap (fun t => g t + h t) z = halfLap g z + halfLap h z := by
  unfold halfLap
  rw [← integral_add (integrableOn_halfLap hg hz) (integrableOn_halfLap hh hz)]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

theorem halfLap_const_mul (c : ℂ) (g : ℝ → ℂ) (z : ℂ) :
    halfLap (fun t => c * g t) z = c * halfLap g z := by
  unfold halfLap
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

/-- If `D, D' ∈ L²(ℝ)`, then the transform of `D` is integrable. -/
theorem integrable_ftL2_of_isPrim {F f : ℝ → ℂ} (h : IsPrim F f) (hF : MemLp F 2)
    (hf : MemLp f 2) : Integrable (ftL2 F) := by
  refine integrable_of_memLp_mul (memLp_ftL2 F) ?_
  refine (memLp_congr_ae ?_).1 ((memLp_ftL2 f).const_mul (2 * Real.pi * I : ℂ)⁻¹)
  filter_upwards [ftL2_of_isPrim h hF hf] with w hw
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hw]; field_simp

/-- (3.8). -/
theorem memLp_mul_halfLap_of_odd {D : ℝ → ℂ} {β : ℝ} (hD : MemLp D 2) (hodd : ∀ x, D (-x) = -D x)
    (hi : Integrable (ftL2 D)) (hx : MemLp (fun x : ℝ => (x : ℂ) * D x - β) 2) :
    MemLp (fun x : ℝ => (x : ℂ) * halfLap (fun w => 2 * I * ftL2 D w) (2 * Real.pi * x) - I * β)
      2 := by
  set e : ℝ → ℂ := fun x => (x : ℂ) / (1 + x ^ 2) with he
  set d : ℝ → ℂ := fun x => D x - β * e x with hd
  have he2 : MemLp (fun x => (β : ℂ) * e x) 2 := memLp_cauchy.const_mul _
  have hd2 : MemLp d 2 := hD.sub he2
  have hsq : MemLp (fun x : ℝ => ((1 : ℂ) - I * x)⁻¹) 2 := by
    have := (memLp_comp_neg memLp_fourier_expPos).const_mul (2 * Real.pi : ℂ)
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    have h4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h5 : (1 : ℂ) + I * ((-x : ℝ) : ℂ) = 1 - I * x := by push_cast; ring
    simp only [fourier_expPos, h5]
    have := one_sub_I_mul_ne x
    field_simp
  have hxd : MemLp (fun x : ℝ => (x : ℂ) * d x) 2 := by
    have h1 : MemLp (fun x : ℝ => (β : ℂ) * (2 : ℂ)⁻¹ * (((1 : ℂ) - I * x)⁻¹ +
        ((1 : ℂ) - I * ((-x : ℝ) : ℂ))⁻¹)) 2 := (hsq.add (memLp_comp_neg hsq)).const_mul _
    refine (hx.add h1).ae_eq (Eventually.of_forall fun x => ?_)
    have h1 := one_add_I_mul_ne x
    have h2 := one_sub_I_mul_ne x
    have h3 := one_add_sq_ne x
    have h5 : (1 : ℂ) - I * ((-x : ℝ) : ℂ) = 1 + I * x := by push_cast; ring
    have h6 : (1 : ℂ) + x ^ 2 = (1 + I * x) * (1 - I * x) := by
      linear_combination (x : ℂ) ^ 2 * I_sq
    simp only [Pi.add_apply, hd, he, h5]
    rw [h6]
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 + I * x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b = 1 - I * x := ⟨_, rfl⟩
    rw [← ha] at h1 ⊢
    rw [← hb] at h2 ⊢
    field_simp
    rw [ha, hb]
    linear_combination (2 * β * (x : ℂ) ^ 2) * I_sq
  have hd0 : ∫ x, d x = 0 := by
    have h1 : ∫ x, d (-x) = -∫ x, d x := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hd, he, hodd]; push_cast; ring
    rw [integral_neg_eq_self (fun x => d x)] at h1
    have h2 : (2 : ℂ) * ∫ x, d x = 0 := by linear_combination h1
    simpa using h2
  have hdi := integrable_of_memLp_mul hd2 hxd
  have hE : IntegrableOn (fun w => (2 * Real.pi * β : ℂ) * expPos w) (Ioi 0) :=
    (integrable_expPos.const_mul _).integrableOn
  -- the transform on the positive half-line
  have h1 : ∀ᵐ w : ℝ, 0 < w → 𝓕 d w = ftL2 D w + β * (I * Real.pi) * expPos w := by
    filter_upwards [ftL2_ae_eq hd2 hdi, ftL2_sub hD he2, ftL2_const_mul memLp_cauchy (β : ℂ),
      ftL2_cauchy] with w a1 a2 a3 a4 hw
    rw [← a1, hd, a2, a3, a4 hw]; ring
  have hFd : IntegrableOn (𝓕 d) (Ioi 0) := by
    refine Integrable.congr (f := fun w => ftL2 D w + β * (I * Real.pi) * expPos w)
      (hi.integrableOn.add (integrable_expPos.const_mul _).integrableOn) ?_
    exact ((ae_restrict_iff' measurableSet_Ioi).2 h1).mono fun w hw => hw.symm
  have h2 : halfLap (fun w => 2 * I * ftL2 D w) =
      halfLap fun w => 2 * I * 𝓕 d w + (2 * Real.pi * β : ℂ) * expPos w := by
    refine halfLap_congr (h1.mono fun w hw hw' => ?_)
    rw [hw hw']; linear_combination (-(2 * Real.pi * β : ℂ) * expPos w) * I_sq
  have h3 := (memLp_mul_halfLap hd2 hxd hd0 hFd).const_mul (2 * I)
  refine (h3.add (hsq.const_mul (-I * β))).ae_eq (Eventually.of_forall fun x => ?_)
  have h4 := one_sub_I_mul_ne x
  have h5 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h6 : (0 : ℝ) ≤ (2 * Real.pi * x : ℂ).im := by
    rw [show (2 * Real.pi * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring, ofReal_im]
  simp only [Pi.add_apply]
  rw [h2, halfLap_add (hFd.const_mul _) hE h6, halfLap_const_mul, halfLap_const_mul, halfLap_expPos]
  field_simp
  linear_combination (-(β * x : ℂ)) * I_sq

end HalfLine
