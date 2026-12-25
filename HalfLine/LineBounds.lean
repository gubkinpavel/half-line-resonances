module

public import HalfLine.LineData

/-!
# Estimates of the Marchenko multiplier

The function `ĝ(-l)` belongs to `L²` on the line `Im l = Y`, by Plancherel's theorem. Hence the
multiplier `ψ e^{2ilx}` is integrable, and its product with `l / (l + k)` is integrable uniformly in
`k`. All constants are explicit multiples of the norm of `g` in `L²(0,L)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace HalfLine

/-- The Cauchy–Schwarz inequality for products of norms. -/
theorem integral_norm_mul_norm_le {f₁ f₂ : ℝ → ℂ} (h₁ : MemLp f₁ 2) (h₂ : MemLp f₂ 2) :
    Integrable (fun u => ‖f₁ u‖ * ‖f₂ u‖) ∧
      ∫ u, ‖f₁ u‖ * ‖f₂ u‖ ≤ √(∫ u, ‖f₁ u‖ ^ 2) * √(∫ u, ‖f₂ u‖ ^ 2) := by
  constructor
  · have := (h₁.norm).integrable_mul (h₂.norm)
    exact this
  · have h : ENNReal.ofReal 2 = 2 := by simp
    have := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f₁) (g := f₂)
      Real.HolderConjugate.two_two (by rwa [h]) (by rwa [h])
    simp only [Real.rpow_ofNat] at this
    rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at this

/-- The norm of `g` in `L²(0,L)`. -/
def n2 (L : ℝ) (g : ℝ → ℂ) : ℝ := √(∫ t in Icc 0 L, ‖g t‖ ^ 2)

theorem n2_nonneg (L : ℝ) (g : ℝ → ℂ) : 0 ≤ n2 L g := Real.sqrt_nonneg _

/-- The constant in the estimate of `ĝ` on the line `Im l = -Y`. -/
def cY (Y L : ℝ) : ℝ := √(2 * Real.pi) * Real.exp (Y * L)

theorem cY_nonneg (Y L : ℝ) : 0 ≤ cY Y L := by unfold cY; positivity

/-- `ĝ(-l)` on the line `Im l = Y`. -/
theorem memLp_hat_line {Y L : ℝ} {g : ℝ → ℂ} (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (hg : MemLp g 2 (volume.restrict (Icc 0 L))) :
    MemLp (fun u => hat L g (-ln Y u)) 2 ∧
      √(∫ u, ‖hat L g (-ln Y u)‖ ^ 2) ≤ cY Y L * n2 L g := by
  set g' : ℝ → ℂ := fun t => g t * (Real.exp (Y * t) : ℂ)
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 L), ‖g' t‖ ≤ Real.exp (Y * L) * ‖g t‖ :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      simp only [g']
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      gcongr; exact ht.2
  have hg' : MemLp g' 2 (volume.restrict (Icc 0 L)) := by
    refine hg.of_le_mul (hg.aestronglyMeasurable.mul ?_) hb
    exact (by fun_prop : Continuous fun t : ℝ => (Real.exp (Y * t) : ℂ)).aestronglyMeasurable
  have e : ∀ u : ℝ, hat L g (-ln Y u) = hat L g' ((-u : ℝ) : ℂ) := fun u => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [g', ofReal_exp]
    rw [mul_assoc (g t), ← Complex.exp_add]
    congr 2
    simp only [ln]; push_cast; linear_combination (-(t : ℂ) * Y) * I_sq
  have hm := (isPaleyWiener_hat hg').memLp hL
  have e2 : (fun u => hat L g (-ln Y u)) = fun u : ℝ => (fun x : ℝ => hat L g' x) (-u) :=
    funext e
  refine ⟨by rw [e2]; exact memLp_comp_neg hm, ?_⟩
  simp_rw [e]
  rw [integral_neg_eq_self (fun u : ℝ => ‖hat L g' u‖ ^ 2)]
  have h1 : ∫ x : ℝ, ‖hat L g' x‖ ^ 2 = 2 * Real.pi * ∫ t in Icc 0 L, ‖g' t‖ ^ 2 := by
    have := integral_norm_sq_paleyWiener hL hg'
    rwa [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] at this
  have h2 : ∫ t in Icc 0 L, ‖g' t‖ ^ 2 ≤ Real.exp (Y * L) ^ 2 * ∫ t in Icc 0 L, ‖g t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).1 hg')
      (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg).const_mul _) ?_
    exact hb.mono fun t ht => by
      simp only; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [h1, cY, n2]
  calc _ ≤ √(2 * Real.pi * (Real.exp (Y * L) ^ 2 * ∫ t in Icc 0 L, ‖g t‖ ^ 2)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : 0 ≤ Real.exp (Y * L) ^ 2), Real.sqrt_sq (Real.exp_pos _).le,
        mul_assoc]

variable {Y : ℝ} [hY : Fact (0 < Y)]

omit hY in
theorem memLp_inv_line {c : ℂ} (hc : 0 < Y + c.im) :
    MemLp (fun u => (ln Y u + c)⁻¹) 2 ∧
      √(∫ u, ‖(ln Y u + c)⁻¹‖ ^ 2) = √(Real.pi / (Y + c.im)) := by
  obtain ⟨h1, h2⟩ := integral_inv_line_sq hc
  have e : (fun u => ‖(ln Y u + c)⁻¹‖ ^ 2) = fun u => (‖ln Y u + c‖ ^ 2)⁻¹ := by
    ext u; rw [norm_inv, inv_pow]
  have hc' : Continuous fun u => (ln Y u + c)⁻¹ :=
    ((continuous_ln Y).add continuous_const).inv₀ (ln_add_ne (by linarith))
  exact ⟨(memLp_two_iff_integrable_sq_norm hc'.aestronglyMeasurable).2 (by rwa [e]), by rw [e, h2]⟩

/-- `ĝ(-l) / (l + c)` on the line. -/
theorem integral_hat_inv_le {L : ℝ} {g : ℝ → ℂ} (hL : 0 ≤ L)
    (hg : MemLp g 2 (volume.restrict (Icc 0 L))) {c : ℂ} {d : ℝ} (hd : 0 < d) (hc : d ≤ Y + c.im) :
    Integrable (fun u => ‖(ln Y u + c)⁻¹‖ * ‖hat L g (-ln Y u)‖) ∧
      ∫ u, ‖(ln Y u + c)⁻¹‖ * ‖hat L g (-ln Y u)‖ ≤ √(Real.pi / d) * (cY Y L * n2 L g) := by
  obtain ⟨a1, a2⟩ := memLp_hat_line hY.out.le hL hg
  obtain ⟨b1, b2⟩ := memLp_inv_line (Y := Y) (c := c) (by linarith)
  obtain ⟨c1, c2⟩ := integral_norm_mul_norm_le b1 a1
  refine ⟨c1, c2.trans ?_⟩
  rw [b2]
  gcongr

theorem norm_exp_line (Y u x : ℝ) : ‖cexp (2 * I * ln Y u * x)‖ = Real.exp (-2 * Y * x) := by
  rw [Complex.norm_exp]; simp

namespace Dat

variable {L : ℝ} {g : ℝ → ℂ} (h : Dat Y L g)
include h

theorem norm_mpl_line_le (u : ℝ) :
    ‖mpl L g (ln Y u)‖ ≤ ‖(ln Y u + 0)⁻¹‖ * ‖hat L g (-ln Y u)‖ := by
  have := h.norm_mpl_le (l := ln Y u) (by simp)
  rw [add_zero]
  rwa [mul_comm, ← norm_inv] at this

/-- The multiplier is integrable. -/
theorem integrable_mpl : Integrable (fun u => mpl L g (ln Y u)) ∧
    ∫ u, ‖mpl L g (ln Y u)‖ ≤ √(Real.pi / Y) * (cY Y L * n2 L g) := by
  obtain ⟨h1, h2⟩ := integral_hat_inv_le (c := 0) h.L0 h.mem hY.out (by simp : Y ≤ Y + (0 : ℂ).im)
  have hc : Continuous fun u => mpl L g (ln Y u) := by simpa using h.continuous_line 0
  have h3 := h1.mono' hc.aestronglyMeasurable (Eventually.of_forall h.norm_mpl_line_le)
  exact ⟨h3, (integral_mono h3.norm h1 h.norm_mpl_line_le).trans h2⟩

theorem integrable_line (x : ℝ) :
    Integrable (fun u => mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)) := by
  refine (h.integrable_mpl.1.norm.mul_const (Real.exp (-2 * Y * x))).mono'
    (h.continuous_line x).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_exp_line]

omit h in
theorem norm_line_le {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    ‖mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)‖ ≤ ‖mpl L g (ln Y u)‖ := by
  rw [norm_mul, norm_exp_line]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  nlinarith [mul_nonneg hY.out.le hx]

/-- The multiplier multiplied by `l`. -/
theorem norm_mul_line_le {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    ‖ln Y u‖ * ‖mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)‖ ≤ ‖hat L g (-ln Y u)‖ := by
  have h1 := h.norm_mpl_le (l := ln Y u) (by simp)
  have h2 : 0 < ‖ln Y u‖ := norm_pos_iff.2 (ln_ne_zero u)
  calc _ ≤ ‖ln Y u‖ * (‖hat L g (-ln Y u)‖ * ‖ln Y u‖⁻¹) := by
        gcongr; exact (norm_line_le hx u).trans h1
    _ = _ := by field_simp

end Dat

/-- The Marchenko multiplier as an element of `L¹(ℝ)`. -/
def phi0 (Y L : ℝ) (g : ℝ → ℂ) (x : ℝ) : LO :=
  mkL fun u => mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)

namespace Dat

variable {L : ℝ} {g : ℝ → ℂ} (h : Dat Y L g)
include h

theorem Tm_phi0 (x : ℝ) (G : XY Y) (z : KY Y) : Tm (phi0 Y L g x) G z =
    ∫ u, ker z u * (mpl L g (ln Y u) * cexp (2 * I * ln Y u * x)) * G (pt Y u) := by
  rw [Tm_apply]; exact pairInt_mkL (h.integrable_line x) G

theorem norm_phi0_le {x : ℝ} (hx : 0 ≤ x) :
    ‖phi0 Y L g x‖ ≤ √(Real.pi / Y) * (cY Y L * n2 L g) := by
  rw [phi0, norm_mkL (h.integrable_line x)]
  exact (integral_mono (h.integrable_line x).norm h.integrable_mpl.1.norm
    (norm_line_le hx)).trans h.integrable_mpl.2

/-- For `x ≥ L/2` the operator annihilates constants. -/
theorem Tm_phi0_one {x : ℝ} (hx : L ≤ 2 * x) : Tm (phi0 Y L g x) (1 : XY Y) = 0 := by
  ext z
  rw [h.Tm_phi0]
  simp only [one_XY, mul_one]
  by_cases hz : (z : ℂ) = 0
  · obtain ⟨z, hz'⟩ := z
    obtain rfl : z = 0 := hz
    simp [ker_zero]
  · obtain ⟨h1, h2⟩ := ker_inv hz
    simp only [h2]
    exact h.integral_eq_zero hx (by linarith [hY.out])

theorem ellk_phi0_one {x : ℝ} (hx : L ≤ 2 * x) {k : ℂ} (hk : -Y < k.im) :
    ellk Y k hk (phi0 Y L g x) 1 = 0 := by
  have : ellk Y k hk (phi0 Y L g x) 1 = _ := pairInt_mkL (h.integrable_line x) 1
  rw [this]
  simp only [one_XY, mul_one]
  exact h.integral_eq_zero hx hk

/-- The function `F` as an element of `C(KY Y)`. -/
theorem exists_Fh_fixed : ∃ G : XY Y, G = 1 + Tm (phi0 Y L g 0) G ∧
    ∀ k : ℂ, Y ≤ k.im → ∀ z : KY Y, (z : ℂ) = k⁻¹ → G z = Fh L g k := by
  classical
  have h0 := hY.out
  have hd := differentiable_Fh h.L0 h.mem
  set f : KY Y → ℂ := fun z => if (z : ℂ) = 0 then 1 else Fh L g (z : ℂ)⁻¹
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : (z : ℂ) = 0
    · have e : f z = 1 := by simp [f, hz]
      rw [ContinuousAt, e, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun w : KY Y => 2 * n1 L g * ‖(w : ℂ)‖) (𝓝 z) (𝓝 0) := by
        have : Continuous fun w : KY Y => 2 * n1 L g * ‖(w : ℂ)‖ := by fun_prop
        simpa [hz] using this.tendsto z
      refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) h1
      by_cases hw : (w : ℂ) = 0
      · simp [f, hw]
      · have h2 := norm_Fh_sub_le h.L0 h.mem (y := 0) le_rfl (z := (w : ℂ)⁻¹)
          (by linarith [(ker_inv hw).1]) (inv_ne_zero hw)
        simpa [f, hw] using h2
    · have h1 : ∀ᶠ w : KY Y in 𝓝 z, (w : ℂ) ≠ 0 :=
        continuous_subtypeVal.continuousAt.eventually_ne hz
      have h2 : ContinuousAt (fun w : KY Y => Fh L g (w : ℂ)⁻¹) z :=
        hd.continuous.continuousAt.comp (continuous_subtypeVal.continuousAt.inv₀ hz)
      exact h2.congr (h1.mono fun w hw => by simp [f, hw])
  set G : XY Y := BoundedContinuousFunction.mkOfCompact ⟨f, hc⟩
  have hG : ∀ z, G z = f z := fun _ => rfl
  have hpt : ∀ u, G (pt Y u) = Fh L g (ln Y u) := fun u => by
    have : ((pt Y u : KY Y) : ℂ) = (ln Y u)⁻¹ := rfl
    rw [hG]; simp only [f, this]
    simp [ln_ne_zero]
  refine ⟨G, ?_, fun k hk z hz => ?_⟩
  · ext z
    rw [add_apply, one_XY, h.Tm_phi0, hG]
    by_cases hz : (z : ℂ) = 0
    · simp only [f, hz, ite_true]
      obtain ⟨z, hz'⟩ := z
      obtain rfl : z = 0 := hz
      simp [ker_zero]
    · obtain ⟨h1, h2⟩ := ker_inv hz
      simp only [h2, hpt, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_assoc]
      rw [h.integral_eq_Fh h1]
      simp [f, hz]
  · have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
    rw [hG]; simp [f, hz, hk0]

end Dat

end HalfLine
