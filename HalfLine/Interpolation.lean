module

public import HalfLine.InterpolationSolution
public import HalfLine.PaleyWienerCriterion

/-!
# The interpolation problem (5.1)

The function `g(z) = f(z - i)`, where `f` is the solution of the problem in the plane. The mean
value inequality on unit disks gives `|g(z)| ≤ C e^{τ|Im z|}` and `‖g‖_{L²(ℝ)} = o(1)`, so that
`g ∈ PW([-τ,τ])` by the Paley-Wiener theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric
open scoped ENNReal

namespace HalfLine

namespace Hormander

/-- Integration over the unit disks with centres on the line `Im z = -1`. -/
theorem lintegral_line_ball_le {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : ℝ, ∫⁻ z in ball ((x : ℂ) - I) 1, F z ≤ 2 * ∫⁻ z in {z : ℂ | |z.im| ≤ 2}, F z := by
  set U : Set (ℝ × ℂ) := {p | ‖p.2 - ((p.1 : ℂ) - I)‖ < 1}
  have hU : MeasurableSet U := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    fun_prop
  have hm : Measurable (U.indicator fun p : ℝ × ℂ => F p.2) :=
    (hF.comp measurable_snd).indicator hU
  have hS : MeasurableSet {z : ℂ | |z.im| ≤ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  calc ∫⁻ x : ℝ, ∫⁻ z in ball ((x : ℂ) - I) 1, F z
      = ∫⁻ x : ℝ, ∫⁻ z : ℂ, U.indicator (fun p : ℝ × ℂ => F p.2) (x, z) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun z => ?_
        simp only [indicator, mem_ball_iff_norm]
        rfl
    _ = ∫⁻ z : ℂ, ∫⁻ x : ℝ, U.indicator (fun p : ℝ × ℂ => F p.2) (x, z) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ z : ℂ, 2 * {z : ℂ | |z.im| ≤ 2}.indicator F z := by
        refine lintegral_mono fun z => ?_
        have hsub : ∀ x : ℝ, (x, z) ∈ U → x ∈ Ioo (z.re - 1) (z.re + 1) ∧ |z.im| ≤ 2 := by
          intro x hx
          have hx' : ‖z - ((x : ℂ) - I)‖ < 1 := hx
          have h1 := (abs_re_le_norm _).trans_lt hx'
          have h2 := (abs_im_le_norm _).trans_lt hx'
          simp only [sub_re, ofReal_re, I_re, sub_zero, sub_im, ofReal_im, I_im, zero_sub] at h1 h2
          rw [abs_lt] at h1 h2
          exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
        by_cases hz : |z.im| ≤ 2
        · rw [indicator_of_mem (show z ∈ {z : ℂ | |z.im| ≤ 2} from hz)]
          calc _ ≤ ∫⁻ x : ℝ, (Ioo (z.re - 1) (z.re + 1)).indicator (fun _ => F z) x := by
                refine lintegral_mono fun x => ?_
                by_cases hx : (x, z) ∈ U
                · rw [indicator_of_mem hx, indicator_of_mem (hsub x hx).1]
                · rw [indicator_of_notMem hx]; exact zero_le
            _ = 2 * F z := by
                rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
                  mul_comm]
                congr 1
                rw [show z.re + 1 - (z.re - 1) = 2 by ring]; simp
        · have : ∀ x : ℝ, U.indicator (fun p : ℝ × ℂ => F p.2) (x, z) = 0 := fun x =>
            indicator_of_notMem (fun hx => hz (hsub x hx).2) _
          simp [this]
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator hS]

/-- The unweighted integral over a set where `|Im z| ≤ R`. -/
theorem lintegral_strip_le {f : ℂ → ℂ} {τ R : ℝ} (hτ : 0 ≤ τ) {s : Set ℂ} (hs : MeasurableSet s)
    (hR : ∀ z ∈ s, |z.im| ≤ R) : ∫⁻ z in s, ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * τ * R)) *
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-(2 * τ * |z.im|))) :=
  lintegral_sq_le_of_weight (ψ := fun z => 2 * τ * |z.im|) hs fun z hz => by
    have := hR z hz; gcongr

theorem max_eq_mul_abs (τ y : ℝ) (hτ : 0 ≤ τ) : max (-(-τ) * y) (-τ * y) = τ * |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, neg_neg]
    exact max_eq_left (by nlinarith [mul_nonneg hτ h])
  · rw [abs_of_nonpos h, neg_neg, max_eq_right] <;> nlinarith

/-- An entire function with `∫ |f|² e^{-2τ|Im z|} < ∞` belongs, after the shift, to `PW([-τ,τ])`. -/
theorem shift_isPaleyWiener {f : ℂ → ℂ} (hf : Differentiable ℂ f) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 ≤ η) (h : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-(2 * τ * |z.im|))) ≤
      ENNReal.ofReal η) :
    IsPaleyWiener (fun z => f (z - I)) (-τ) τ ∧
      ∫ x : ℝ, ‖f (x - I)‖ ^ 2 ≤ 2 * Real.exp (4 * τ) * η := by
  have hd : Differentiable ℂ fun z => f (z - I) := hf.comp (by fun_prop)
  have hgc : Continuous fun x : ℝ => f (x - I) := hd.continuous.comp continuous_ofReal
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (‖f (x - I)‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.exp (4 * τ) * η) := by
    calc _ ≤ ∫⁻ x : ℝ, ∫⁻ z in ball ((x : ℂ) - I) 1, ‖f z‖ₑ ^ 2 := by
          refine lintegral_mono fun x => ?_
          rw [ofReal_norm_sq]; exact enorm_sq_le_lintegral hf _
      _ ≤ 2 * ∫⁻ z in {z : ℂ | |z.im| ≤ 2}, ‖f z‖ₑ ^ 2 :=
          lintegral_line_ball_le (hf.continuous.measurable.eNorm.pow_const 2)
      _ ≤ 2 * (ENNReal.ofReal (Real.exp (2 * τ * 2)) * ENNReal.ofReal η) := by
          gcongr
          exact (lintegral_strip_le hτ.le (measurableSet_le (by fun_prop) measurable_const)
            fun z hz => hz).trans (by gcongr)
      _ = _ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; ring_nf
  have hi : Integrable fun x : ℝ => ‖f (x - I)‖ ^ 2 :=
    ⟨(hgc.norm.pow 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)]
      exact h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨?_, ?_⟩
  · refine isPaleyWiener_of_growth (N := 0) (C := √(Real.exp (4 * τ) * η)) (by linarith) hd
      ((memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).2 hi) fun z => ?_
    rw [pow_zero, mul_one, max_eq_mul_abs τ _ hτ.le]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    have h2 : ‖f (z - I)‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * τ * (|z.im| + 2))) *
        ENNReal.ofReal η := by
      refine (enorm_sq_le_lintegral hf (z - I)).trans ((lintegral_strip_le hτ.le
        measurableSet_ball (R := |z.im| + 2) fun w hw => ?_).trans (by gcongr))
      rw [mem_ball_iff_norm] at hw
      have h3 := (abs_im_le_norm _).trans_lt hw
      simp only [sub_im, I_im] at h3
      have h4 : |w.im| ≤ |w.im - (z.im - 1)| + |z.im| + 1 := by
        have := abs_add_le (w.im - (z.im - 1)) (z.im - 1)
        have h5 := abs_sub z.im 1
        rw [sub_add_cancel] at this
        rw [abs_one] at h5
        linarith
      linarith
    rw [← ofReal_norm_sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    refine h3.trans (le_of_eq ?_)
    rw [mul_right_comm (Real.exp (4 * τ)), ← Real.exp_add]
    congr 2; push_cast; ring
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end Hormander

open Hormander in
/-- **Section 5**, the interpolation problem (5.1), from which the second proof of Theorem 1.2
follows. There is a type `τ` such that for every large `σ` some `g ∈ PW([-τ,τ])` satisfies
`g(0) = 0` and `g(z) = z e^{-iσz}` on `S` with multiplicities; its `L²` norm tends to zero as
`σ → ∞`. -/
theorem interpolation_main (S : ℂ → ℕ) (hS : InLowerHalfPlane S) (hD : poissonSup S < ⊤) (c : ℝ)
    (hc : 0 < c) (hstrip : OutsideLogStrip S c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ ≤ σ →
      ∃ g : ℂ → ℂ, IsPaleyWiener g (-τ) τ ∧ (∫ x : ℝ, ‖g x‖ ^ 2) ≤ η ∧ g 0 = 0 ∧
        ∀ z : ℂ, (S z : ℕ∞) ≤ analyticOrderAt (fun u => g u - u * cexp (-I * σ * u)) z := by
  obtain ⟨τ, hτ, h⟩ := exists_plane_solution hD hc hstrip hS
  refine ⟨τ, hτ, fun η hη => ?_⟩
  obtain ⟨σ₀, h1⟩ := h (η / (2 * Real.exp (4 * τ))) (by positivity)
  refine ⟨σ₀, fun σ hσ => ?_⟩
  obtain ⟨f, hf, hf0, hord, hint⟩ := h1 σ hσ
  obtain ⟨h2, h3⟩ := shift_isPaleyWiener hf hτ (by positivity) hint
  refine ⟨fun z => f (z - I), h2, h3.trans_eq (by field_simp), by simpa using hf0, fun z => ?_⟩
  have h4 := hord (z - I)
  rw [sub_add_cancel] at h4
  refine h4.trans_eq ?_
  have h5 : (fun u => f (u - I) - u * cexp (-I * σ * u)) =
      (fun w => f w - pSig σ w) ∘ fun u => u - I := by
    ext u; simp [pSig]
  have hd : HasDerivAt (fun u : ℂ => u - I) 1 z := (hasDerivAt_id z).sub_const I
  rw [h5, analyticOrderAt_comp_of_deriv_ne_zero
    (Differentiable.analyticAt (by fun_prop) z) (by rw [hd.deriv]; exact one_ne_zero)]

end HalfLine
