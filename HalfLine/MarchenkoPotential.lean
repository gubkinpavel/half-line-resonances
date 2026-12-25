module

public import HalfLine.MarchenkoApprox

/-!
# The potential in the smooth case

The potential `V = 2i ∂_x ∫ ψ e^{2ilx} a_x du` is estimated in `L²(0,ℓ)` by the norm of `g` in `L²(0,L)` and
the norms of the inverse operators. The linear part of `V` is a Fourier transform, and the remaining
part is bounded.
-/

@[expose] public section

noncomputable section

open scoped FourierTransform BoundedContinuousFunction
open MeasureTheory Filter Topology Complex Set

namespace HalfLine

/-- Plancherel's theorem for `∫ m(u) e^{iux} du`. -/
theorem integral_norm_sq_fourier {m : ℝ → ℂ} (h1 : Integrable m) (h2 : MemLp m 2) :
    Integrable (fun x : ℝ => ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ ^ 2) ∧
      ∫ x : ℝ, ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ ^ 2 = Real.pi * ∫ u, ‖m u‖ ^ 2 := by
  have e : ∀ x : ℝ, ∫ u, m u * cexp (I * u * (2 * x : ℝ)) = 𝓕 m (-Real.pi⁻¹ * x) := fun x => by
    rw [integral_mul_cexp_eq_fourier]; field_simp
  simp_rw [e]
  have h3 := ftL2_ae_eq h2 h1
  have h4 : MemLp (𝓕 m) 2 := (memLp_congr_ae h3).1 (memLp_ftL2 m)
  have hpi : -Real.pi⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero Real.pi_ne_zero)
  have h5 := memLp_comp_mul_left h4 hpi
  refine ⟨(memLp_two_iff_integrable_sq_norm h5.aestronglyMeasurable).1 h5, ?_⟩
  rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 m x‖ ^ 2), ← integral_norm_sq_ftL2 h2,
    smul_eq_mul]
  congr 1
  · rw [abs_inv, abs_neg, abs_inv, inv_inv, abs_of_pos Real.pi_pos]
  · exact integral_congr_ae (h3.mono fun u hu => by simp only [hu])

variable {Y : ℝ} [hY : Fact (0 < Y)] {L ℓ : ℝ} {g : ℝ → ℂ}

/-- The bound for the norm of the multiplier. -/
def PB (Y L N : ℝ) : ℝ := √(Real.pi / Y) * (cY Y L * N)

/-- The bound for the potential in `L²(0,ℓ)`. -/
def VB (Y L ℓ M N : ℝ) : ℝ :=
  32 * Real.pi * (cY Y L * N) ^ 2 + 2 * ℓ *
    (2 * (PB Y L N * ((2 * PB Y L N + 2 * PB Y L N) * M) +
      PB Y L N * (M * (2 * PB Y L N * M)))) ^ 2

namespace Dat

variable (h : Dat Y L g) (hg : Sm L g)
include h

theorem ker_phi1_le (hg : Sm L g) {x : ℝ} (hx : 0 ≤ x) (z : KY Y) :
    ∫ u, ‖ker z u‖ * ‖(smCurve h hg).φ1 x u‖ ≤ 2 * PB Y L (n2 L g) := by
  have h0 := hY.out
  have hP : 0 ≤ PB Y L (n2 L g) := by
    have := cY_nonneg Y L; have := n2_nonneg L g; unfold PB; positivity
  have hle : ∀ᵐ u, ‖(smCurve h hg).φ1 x u‖ ≤ 2 * ‖hat L g (-ln Y u)‖ := by
    filter_upwards [(smCurve h hg).m1 x, coeFn_mkL (h.integrable_line x)] with u e1 e2
    have e3 : (smCurve h hg).φ0 x u = mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) := e2
    rw [e1, e3, norm_mul]
    have : ‖2 * I * ln Y u‖ = 2 * ‖ln Y u‖ := by simp
    rw [this, mul_assoc]
    gcongr
    exact h.norm_mul_line_le hx u
  by_cases hz : (z : ℂ) = 0
  · obtain ⟨z, hz'⟩ := z
    obtain rfl : z = 0 := hz
    simp only [ker_zero, norm_zero, zero_mul, integral_zero]
    linarith
  · obtain ⟨h1, h2⟩ := ker_inv hz
    simp only [h2]
    obtain ⟨a1, a2⟩ := integral_hat_inv_le h.L0 h.mem (c := (z : ℂ)⁻¹) h0
      (by linarith : Y ≤ Y + ((z : ℂ)⁻¹).im)
    have hle' : ∀ᵐ u, ‖(ln Y u + (z : ℂ)⁻¹)⁻¹‖ * ‖(smCurve h hg).φ1 x u‖ ≤
        2 * (‖(ln Y u + (z : ℂ)⁻¹)⁻¹‖ * ‖hat L g (-ln Y u)‖) := hle.mono fun u hu => by
      calc _ ≤ ‖(ln Y u + (z : ℂ)⁻¹)⁻¹‖ * (2 * ‖hat L g (-ln Y u)‖) := by gcongr
        _ = _ := by ring
    refine (integral_mono_of_nonneg (Eventually.of_forall fun u => by positivity)
      (a1.const_mul 2) hle').trans ?_
    rw [integral_const_mul]
    gcongr
    exact a2

/-- The linear part of the potential. -/
theorem linear_part (hg : Sm L g) (x : ℝ) : 2 * I * Jf Y ((smCurve h hg).φ1 x) 1 =
    -4 * Real.exp (-2 * Y * x) *
      ∫ u, ln Y u * mpl L g (ln Y u) * cexp (I * u * (2 * x : ℝ)) := by
  have hi : Integrable fun u => 2 * I * ln Y u * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x) := by
    simpa using h.integrable_line_pow hg (j := 1) (by norm_num) x
  have e1 : Jf Y ((smCurve h hg).φ1 x) 1 =
      ∫ u, 1 * (2 * I * ln Y u * mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)) *
        (1 : XY Y) (pt Y u) := pairInt_mkL hi 1
  rw [e1, ← integral_const_mul, ← integral_const_mul]
  congr 1; ext u
  have e2 : cexp (2 * I * ln Y u * x) =
      (Real.exp (-2 * Y * x) : ℂ) * cexp (I * u * (2 * x : ℝ)) := by
    push_cast; rw [← Complex.exp_add]; congr 1; simp only [ln]
    linear_combination (2 * Y * x : ℂ) * I_sq
  rw [e2, one_XY]
  linear_combination (4 * ln Y u * mpl L g (ln Y u) *
    ((Real.exp (-2 * Y * x) : ℂ) * cexp (I * u * (2 * x : ℝ)))) * I_sq

/-- The estimate of the potential in `L²(0,ℓ)`. -/
theorem integral_Vc_sq_le (hg : Sm L g) (hℓ : 0 ≤ ℓ) {M N : ℝ} (hN : n2 L g ≤ N)
    (hU : Icc 0 ℓ ⊆ (smCurve h hg).U) (hM : ∀ x ∈ Icc 0 ℓ, ‖(smCurve h hg).Ri x‖ ≤ M) :
    IntegrableOn (fun x => ‖(smCurve h hg).Vc x‖ ^ 2) (Icc 0 ℓ) ∧
      ∫ x in Icc 0 ℓ, ‖(smCurve h hg).Vc x‖ ^ 2 ≤ VB Y L ℓ M N := by
  have h0 := hY.out
  set C := smCurve h hg
  have hc := cY_nonneg Y L
  have hn := n2_nonneg L g
  have hN0 : 0 ≤ N := hn.trans hN
  have hPN : PB Y L (n2 L g) ≤ PB Y L N := by unfold PB; gcongr
  have hP0 : 0 ≤ PB Y L N := by unfold PB; positivity
  -- the function `l ψ(l)` on the line
  set m : ℝ → ℂ := fun u => ln Y u * mpl L g (ln Y u)
  have hmc : Continuous m := (continuous_ln Y).mul (by simpa using h.continuous_line 0)
  have hmb : ∀ u, ‖m u‖ ≤ ‖hat L g (-ln Y u)‖ := fun u => by
    have := h.norm_mul_line_le (x := 0) le_rfl u
    simpa [m] using this
  obtain ⟨b1, b2⟩ := memLp_hat_line h0.le h.L0 h.mem
  have hm2 : MemLp m 2 := b1.of_le hmc.aestronglyMeasurable (Eventually.of_forall hmb)
  have hm1 : Integrable m := by
    refine ((h.integrable_pow hg (j := 1) (by norm_num))).mono' hmc.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    simp [m]
  obtain ⟨p1, p2⟩ := integral_norm_sq_fourier hm1 hm2
  have hm3 : ∫ u, ‖m u‖ ^ 2 ≤ (cY Y L * N) ^ 2 := by
    have q1 : ∫ u, ‖m u‖ ^ 2 ≤ ∫ u, ‖hat L g (-ln Y u)‖ ^ 2 :=
      integral_mono ((memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).1 hm2)
        ((memLp_two_iff_integrable_sq_norm b1.aestronglyMeasurable).1 b1)
        fun u => pow_le_pow_left₀ (norm_nonneg _) (hmb u) 2
    refine q1.trans ((Real.sqrt_le_left (by positivity)).1 (b2.trans (by gcongr)))
  set O := 2 * (PB Y L N * ((2 * PB Y L N + 2 * PB Y L N) * M) +
      PB Y L N * (M * (2 * PB Y L N * M)))
  set W : ℝ → ℝ := fun x => ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ ^ 2
  have key : ∀ x ∈ Icc 0 ℓ, ‖C.Vc x‖ ^ 2 ≤ 32 * W x + 2 * O ^ 2 := by
    intro x hx
    have k1 := C.norm_Vc_sub_le (hU hx) (hM x hx) ((h.norm_phi0_le hx.1).trans hPN)
      fun z => (h.ker_phi1_le hg hx.1 z).trans (by linarith : _ ≤ 2 * PB Y L N)
    have k2 : ‖2 * I * Jf Y (C.φ1 x) 1‖ ≤ 4 * ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ := by
      rw [h.linear_part hg x, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have : Real.exp (-2 * Y * x) ≤ 1 := Real.exp_le_one_iff.2 (by
        nlinarith [mul_nonneg h0.le hx.1])
      have e : ‖(-4 : ℂ)‖ = 4 := by simp
      rw [e]
      have := norm_nonneg (∫ u, m u * cexp (I * u * (2 * x : ℝ)))
      calc _ ≤ 4 * 1 * ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ := by gcongr
        _ = _ := by ring
    have k3 : ‖C.Vc x‖ ≤ 4 * ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ + O := by
      have := norm_sub_norm_le (C.Vc x) (2 * I * Jf Y (C.φ1 x) 1)
      linarith
    calc ‖C.Vc x‖ ^ 2 ≤ (4 * ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ + O) ^ 2 := by gcongr
      _ ≤ _ := by
        simp only [W]
        nlinarith [sq_nonneg (4 * ‖∫ u, m u * cexp (I * u * (2 * x : ℝ))‖ - O)]
  have hVc : ContinuousOn C.Vc (Icc 0 ℓ) := fun x hx =>
    (C.continuousAt_Vc (hU hx)).continuousWithinAt
  have i1 : IntegrableOn (fun x => ‖C.Vc x‖ ^ 2) (Icc 0 ℓ) :=
    (hVc.norm.pow 2).integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun x => 32 * W x + 2 * O ^ 2) (Icc 0 ℓ) :=
    (p1.integrableOn.const_mul 32).add (integrableOn_const (by simp))
  refine ⟨i1, (setIntegral_mono_on i1 i2 measurableSet_Icc key).trans ?_⟩
  rw [integral_add (p1.integrableOn.const_mul 32) (integrableOn_const (by simp)),
    integral_const_mul, setIntegral_const]
  have q2 : ∫ x in Icc 0 ℓ, W x ≤ Real.pi * (cY Y L * N) ^ 2 := by
    refine (setIntegral_le_integral p1 (Eventually.of_forall fun x => sq_nonneg _)).trans ?_
    rw [p2]; gcongr
  have q3 : volume.real (Icc 0 ℓ) = ℓ := by simp [Measure.real, hℓ]
  rw [q3, smul_eq_mul, VB]
  change _ ≤ 32 * Real.pi * (cY Y L * N) ^ 2 + 2 * ℓ * O ^ 2
  linarith

end Dat

end HalfLine
