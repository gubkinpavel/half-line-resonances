module

public import HalfLine.HormanderWeight
public import HalfLine.WeightSet

/-!
# The cut-off function of Section 5

`h(x) = ε log(e² + x²)` and `χ(x-is) = η((s-1)/h(x))`, where `η` is a smooth function equal to `0` on
`(-∞,1]` and to `1` on `[2,∞)`. We prove that the derivatives of `χ` are bounded and that on their
support the Blaschke product with zeros `V = (Λ - i) ⊔ {-i}` satisfies (5.3).
-/

@[expose] public section

noncomputable section

open Set Complex Filter Topology
open scoped ContDiff

namespace HalfLine

namespace Hormander

/-- The logarithmic profile `h(x) = ε log(e² + x²)`. -/
def prof (ε x : ℝ) : ℝ := ε * Real.log (Real.exp 2 + x ^ 2)

theorem two_le_log (x : ℝ) : 2 ≤ Real.log (Real.exp 2 + x ^ 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [sq_nonneg x]

theorem two_mul_le_prof {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 2 * ε ≤ prof ε x := by
  rw [prof, mul_comm]; exact mul_le_mul_of_nonneg_left (two_le_log x) hε

theorem prof_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < prof ε x :=
  lt_of_lt_of_le (by linarith) (two_mul_le_prof hε.le x)

theorem hasDerivAt_prof (ε x : ℝ) :
    HasDerivAt (prof ε) (ε * (2 * x / (Real.exp 2 + x ^ 2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp 2 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (Real.exp 2)
  exact (h1.log (by positivity)).const_mul ε

theorem abs_deriv_prof_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (x : ℝ) :
    |ε * (2 * x / (Real.exp 2 + x ^ 2))| ≤ 1 / 4 := by
  have h1 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  have h4 : |2 * x / (Real.exp 2 + x ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.exp 2 + x ^ 2), div_le_iff₀ (by positivity),
      abs_mul, abs_two]
    nlinarith [sq_nonneg (|x| - 2), sq_abs x]
  rw [abs_mul, abs_of_nonneg hε]
  calc ε * _ ≤ 1 / 2 * (1 / 2) := by gcongr
    _ = _ := by norm_num

theorem abs_prof_sub_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (x b : ℝ) :
    |prof ε x - prof ε b| ≤ 1 / 4 * |x - b| := by
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := prof ε)
    (C := 1 / 4) (fun x _ => (hasDerivAt_prof ε x).hasDerivWithinAt)
    (fun x _ => abs_deriv_prof_le hε hε' x) (mem_univ b) (mem_univ x)
  exact this

theorem contDiff_prof (ε : ℝ) : ContDiff ℝ ∞ (prof ε) := by
  unfold prof
  exact contDiff_const.mul (ContDiff.log (by fun_prop) fun x => by positivity)

section Separation

variable {S : ℂ → ℕ} {c ε : ℝ}

/-- `y ≥ 4 h(b)` for the points `b - iy` of `Λ`, if `ε ≤ c/8`. -/
theorem four_prof_le (hc : 0 < c) (hεc : ε ≤ c / 8) (h : OutsideLogStrip S c) {z : ℂ}
    (hz : S z ≠ 0) : 4 * prof ε z.re ≤ -z.im := by
  have h1 := h z hz
  set L := Real.log (Real.exp 1 + ‖z‖) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by
    have := Real.add_one_le_exp (1 : ℝ); linarith [norm_nonneg z])
  have h2 : Real.log (Real.exp 2 + z.re ^ 2) ≤ 2 * L := by
    have h3 : 2 * L = Real.log ((Real.exp 1 + ‖z‖) ^ 2) := by rw [Real.log_pow]; norm_num [hL]
    rw [h3]
    apply Real.log_le_log (by positivity)
    have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have h5 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs z.re]; gcongr; exact abs_re_le_norm z
    rw [h4]
    nlinarith [mul_nonneg (Real.exp_pos 1).le (norm_nonneg z)]
  calc 4 * prof ε z.re ≤ 4 * (c / 8 * (2 * L)) := by
        rw [prof]
        have : 0 ≤ Real.log (Real.exp 2 + z.re ^ 2) := by linarith [two_le_log z.re]
        gcongr
    _ = c * L := by ring
    _ ≤ _ := h1

/-- The constant in the separation condition. -/
def sepK (ε : ℝ) : ℝ := 2 + 2 * (3 + 1 / (2 * ε)) ^ 2

/-- In the transition region `h(x) ≤ s-1 ≤ 2h(x)` the point `x - is` is separated from `V`. -/
theorem separation (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hεc : ε ≤ c / 8)
    (h : OutsideLogStrip S c) {x s : ℝ} (h1 : prof ε x ≤ s - 1) (h2 : s - 1 ≤ 2 * prof ε x)
    {l : ℂ} (hl : shiftSet S l ≠ 0) :
    (x - l.re) ^ 2 + l.im ^ 2 ≤ sepK ε * ((x - l.re) ^ 2 + (s + l.im) ^ 2) := by
  have hp := two_mul_le_prof hε.le x
  set r := 1 / (2 * ε) with hr
  have hr0 : 0 < r := by positivity
  have hrp : 1 ≤ r * prof ε x := by
    rw [hr, one_div, ← div_eq_inv_mul, one_le_div (by positivity)]; exact hp
  have key : |l.im| ≤ |s + l.im| + (3 + r) * |x - l.re| ∨ |l.im| ≤ (3 + r) * |s + l.im| := by
    by_cases hx : prof ε x ≤ |x - l.re|
    · left
      have h3 : s ≤ (3 + r) * |x - l.re| := by nlinarith
      have h4 : |l.im| ≤ |s + l.im| + |s| := by
        have := abs_sub (s + l.im) s
        rwa [add_sub_cancel_left] at this
      rw [abs_of_pos (by linarith : 0 < s)] at h4
      linarith
    · right
      push Not at hx
      rcases shiftSet_cases hc h hl with rfl | ⟨h3, -⟩
      · simp only [neg_im, I_im]
        have : 0 < s + -1 := by linarith
        rw [abs_neg, abs_one, abs_of_pos this]
        nlinarith
      · have h4 := four_prof_le hc hεc h h3
        simp only [add_re, I_re, add_zero, add_im, I_im] at h4
        have h5 := (abs_le.1 (abs_prof_sub_le hε.le hε' x l.re)).2
        have h6 : s + l.im ≤ -prof ε x := by linarith
        have h7 : s + l.im < 0 := by linarith
        have h8 : l.im < 0 := by linarith
        rw [abs_of_neg h7, abs_of_neg h8]
        nlinarith
  have hsq : ∀ a : ℝ, a ^ 2 = |a| ^ 2 := fun a => (sq_abs a).symm
  rw [sepK, hsq (x - l.re), hsq l.im, hsq (s + l.im)]
  have a1 := abs_nonneg (x - l.re)
  have a2 := abs_nonneg (s + l.im)
  have a3 := abs_nonneg l.im
  rcases key with hk | hk
  · have h3 : |l.im| ^ 2 ≤ (|s + l.im| + (3 + r) * |x - l.re|) ^ 2 := by gcongr
    nlinarith [sq_nonneg (|s + l.im| - (3 + r) * |x - l.re|), sq_nonneg ((3 + r) * |s + l.im|),
      sq_nonneg |x - l.re|]
  · have h3 : |l.im| ^ 2 ≤ ((3 + r) * |s + l.im|) ^ 2 := by gcongr
    nlinarith [sq_nonneg ((3 + r) * |s + l.im|), sq_nonneg ((3 + r) * |x - l.re|),
      sq_nonneg |x - l.re|, sq_nonneg |s + l.im|]

end Separation

/-! ### The cut-off function -/

/-- A smooth function equal to `0` on `(-∞,1]` and to `1` on `[2,∞)`. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem step_eq_zero {t : ℝ} (h : t ≤ 1) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_eq_one {t : ℝ} (h : 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_step_eq_zero {t : ℝ} (h : t ∉ Icc (1 : ℝ) 2) : deriv step t = 0 := by
  rcases lt_or_ge t 1 with h1 | h1
  · have : step =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h1] with u hu using step_eq_zero (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  · have h2 : 2 < t := by by_contra! h2; exact h ⟨h1, h2⟩
    have : step =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h2] with u hu using step_eq_one (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]

theorem exists_deriv_step_bound : ∃ E : ℝ, 0 ≤ E ∧ ∀ t, |deriv step t| ≤ E := by
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_step.continuous_deriv (by simp)).continuousOn
  refine ⟨|E|, abs_nonneg _, fun t => ?_⟩
  by_cases h : t ∈ Icc (1 : ℝ) 2
  · exact (hE t h).trans (le_abs_self _)
  · rw [deriv_step_eq_zero h, abs_zero]; exact abs_nonneg _

/-- The argument `(s-1)/h(x)` of the cut-off function. -/
def cutArg (ε : ℝ) (z : ℂ) : ℝ := (-z.im - 1) / prof ε z.re

/-- The cut-off function `χ`. -/
def cut (ε : ℝ) (z : ℂ) : ℝ := step (cutArg ε z)

variable {ε : ℝ}

theorem contDiff_cutArg (hε : 0 < ε) : ContDiff ℝ ∞ (cutArg ε) :=
  ContDiff.div (by exact (imCLM.contDiff.neg).sub contDiff_const)
    ((contDiff_prof ε).comp reCLM.contDiff) fun z => (prof_pos hε z.re).ne'

theorem contDiff_cut (hε : 0 < ε) : ContDiff ℝ ∞ (cut ε) :=
  contDiff_step.comp (contDiff_cutArg hε)

theorem abs_cut_le (z : ℂ) : |cut ε z| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (cutArg ε z - 1), show cut ε z =
    Real.smoothTransition (cutArg ε z - 1) from rfl], Real.smoothTransition.le_one _⟩

theorem cut_eq_zero (hε : 0 < ε) {z : ℂ} (h : -z.im - 1 ≤ prof ε z.re) : cut ε z = 0 :=
  step_eq_zero ((div_le_one (prof_pos hε _)).2 h)

theorem fderiv_cutArg (hε : 0 < ε) (z : ℂ) :
    fderiv ℝ (cutArg ε) z 1 = -(cutArg ε z *
      (ε * (2 * z.re / (Real.exp 2 + z.re ^ 2)) / prof ε z.re)) ∧
    fderiv ℝ (cutArg ε) z I = -(1 / prof ε z.re) := by
  have hd : DifferentiableAt ℝ (cutArg ε) (pt (z.re, z.im)) :=
    (contDiff_cutArg hε).differentiable (by simp) _
  have hp := (prof_pos hε z.re).ne'
  constructor
  · refine (hasDerivAt_slice_fst hd).unique ?_
    refine ((hasDerivAt_const z.re (-z.im - 1)).div (hasDerivAt_prof ε z.re) hp).congr_deriv ?_
    rw [cutArg]; field_simp; ring
  · refine (hasDerivAt_slice_snd hd).unique ?_
    refine ((((hasDerivAt_id z.im).neg).sub_const 1).div_const (prof ε z.re)).congr_deriv ?_
    rw [neg_div]

/-- The derivatives of `χ` are bounded and vanish outside `h(x) ≤ s-1 ≤ 2h(x)`. -/
theorem exists_dbar_cut_bound (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ E : ℝ, 0 ≤ E ∧ ∀ z : ℂ,
    ‖(fderiv ℝ (cut ε) z 1 : ℂ) + I * (fderiv ℝ (cut ε) z I : ℂ)‖ ≤ E ∧
      (¬ (prof ε z.re ≤ -z.im - 1 ∧ -z.im - 1 ≤ 2 * prof ε z.re) →
        (fderiv ℝ (cut ε) z 1 : ℂ) + I * (fderiv ℝ (cut ε) z I : ℂ) = 0) := by
  obtain ⟨E, hE0, hE⟩ := exists_deriv_step_bound
  refine ⟨E * (1 / ε), by positivity, fun z => ?_⟩
  have hp := prof_pos hε z.re
  have hcomp : ∀ v : ℂ, fderiv ℝ (cut ε) z v = deriv step (cutArg ε z) * fderiv ℝ (cutArg ε) z v := by
    intro v
    have h1 : HasDerivAt step (deriv step (cutArg ε z)) (cutArg ε z) :=
      (contDiff_step.differentiable (by simp) _).hasDerivAt
    have h2 := h1.comp_hasFDerivAt z ((contDiff_cutArg hε).differentiable (by simp) z).hasFDerivAt
    have h3 : fderiv ℝ (cut ε) z = _ := h2.fderiv
    rw [h3]; simp
  rw [hcomp, hcomp]
  by_cases hz : cutArg ε z ∈ Icc (1 : ℝ) 2
  · refine ⟨?_, fun h => absurd ⟨(one_le_div hp).1 hz.1, (div_le_iff₀ hp).1 hz.2⟩ h⟩
    obtain ⟨e1, e2⟩ := fderiv_cutArg hε z
    have h2 := two_mul_le_prof hε.le z.re
    have b1 : |fderiv ℝ (cutArg ε) z 1| ≤ 1 / (2 * ε) := by
      rw [e1, abs_neg, abs_mul, abs_div, abs_of_pos hp, abs_of_pos (by linarith [hz.1])]
      calc _ ≤ 2 * (1 / 4 / (2 * ε)) := by
            have h3 := abs_deriv_prof_le hε.le hε' z.re
            have h4 := hz.2
            gcongr
        _ ≤ 1 / (2 * ε) := by rw [← mul_div_assoc]; gcongr; norm_num
    have b2 : |fderiv ℝ (cutArg ε) z I| ≤ 1 / (2 * ε) := by
      rw [e2, abs_neg, abs_of_pos (by positivity)]; gcongr
    have b0 := hE (cutArg ε z)
    calc _ ≤ |deriv step (cutArg ε z)| * |fderiv ℝ (cutArg ε) z 1| +
          |deriv step (cutArg ε z)| * |fderiv ℝ (cutArg ε) z I| := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul]
      _ ≤ E * (1 / (2 * ε)) + E * (1 / (2 * ε)) := by gcongr
      _ = _ := by field_simp; ring
  · rw [deriv_step_eq_zero hz]
    simp only [zero_mul, ofReal_zero, mul_zero, add_zero, norm_zero]
    exact ⟨by positivity, fun _ => trivial⟩

end Hormander

end HalfLine
